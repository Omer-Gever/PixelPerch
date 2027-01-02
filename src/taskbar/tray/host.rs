//! Our `Shell_TrayWnd`: receives the icons apps add and passes every
//! message on to Windows' taskbar.
//!
//! Apps send their icons to the first window of that class. Ours is made
//! topmost so it comes first. It runs on its own thread, so a slow app or a
//! busy Explorer never holds up the bar.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, mpsc};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use windows::Win32::Foundation::{ERROR_CLASS_ALREADY_EXISTS, GetLastError, HWND, LPARAM, LRESULT, WPARAM};
use windows::Win32::System::DataExchange::COPYDATASTRUCT;
use windows::Win32::System::LibraryLoader::GetModuleHandleW;
use windows::Win32::UI::WindowsAndMessaging::{
    CopyIcon, CreateWindowExW, DefWindowProcW, DestroyIcon, DestroyWindow, DispatchMessageW, FindWindowW, GetMessageW,
    GetPropW, GetWindowThreadProcessId, HICON, HWND_BOTTOM, HWND_TOPMOST, InSendMessage, IsWindow, MSG, PostMessageW, PostQuitMessage, RegisterClassExW, RemovePropW,
    SMTO_ABORTIFHUNG, SWP_ASYNCWINDOWPOS, SWP_NOACTIVATE, SWP_NOMOVE, SWP_NOSIZE, SWP_NOZORDER, SendMessageTimeoutW, SetPropW, SetWindowPos, TranslateMessage,
    WINDOW_EX_STYLE, WM_CLOSE, WM_COMMAND, WM_COPYDATA, WM_DESTROY, WM_USER, WNDCLASSEXW, WNDPROC, WS_CHILD, WS_EX_TOOLWINDOW,
    WS_EX_TOPMOST, WS_POPUP,
};
use windows::core::{PCWSTR, w};

use super::parse::{NIF_ICON, NIM_ADD, NIM_DELETE, NIM_MODIFY, NIM_SETVERSION, TrayId, TrayMsg, parse_icon_query, parse_tray};
use super::store::{TrayIcon, TrayStore};
use super::held::{self, Finder, Whose};
use super::wide_handle;
use crate::events::{AppEvent, EventSender};
use crate::layout::RectI;
use crate::log;
use crate::taskbar::explorer;

static NEXT_ICON_ID: AtomicU64 = AtomicU64::new(1);

/// An icon's picture: our own copy, destroyed with the last reference.
#[derive(Debug)]
pub struct OwnedIcon {
    handle: isize,
    id: u64,
}

impl OwnedIcon {
    /// Takes over `h`, which must be ours to destroy.
    pub fn new(h: HICON) -> OwnedIcon {
        OwnedIcon { handle: h.0 as isize, id: NEXT_ICON_ID.fetch_add(1, Ordering::Relaxed) }
    }

    pub fn handle(&self) -> HICON {
        HICON(self.handle as *mut _)
    }

    pub fn id(&self) -> u64 {
        self.id
    }
}

impl Drop for OwnedIcon {
    fn drop(&mut self) {
        unsafe {
            let _ = DestroyIcon(self.handle());
        }
    }
}

/// An icon as the bar sees it.
pub type Icon = TrayIcon<Arc<OwnedIcon>>;

/// What the tray thread and the bar share.
struct Shared {
    store: Mutex<TrayStore<Arc<OwnedIcon>>>,
    /// Where each shown icon is on screen, for apps that ask.
    rects: Mutex<Vec<(TrayId, RectI)>>,
    /// Set by `stop`; any other `WM_CLOSE` is not ours to act on.
    stopping: AtomicBool,
    /// Held while ours is put in front or behind, so that looking at `aside`
    /// and moving are one step. Never while anyone is asked anything.
    zorder: Mutex<()>,
    /// Set while ours stands behind Windows' taskbar on purpose (`aside`):
    /// the other thread leaves it there.
    aside: AtomicBool,
    /// Bumped each time ours steps aside, so a broadcast or ask interrupted
    /// mid-flight knows to replay once ours is back in front.
    aside_epoch: AtomicU64,
    /// What wasn't asked meanwhile, as the answers would have gone to Windows'
    /// taskbar: every message-only window, and the apps of silent icons.
    deferred_broadcast: AtomicBool,
    deferred_ask: AtomicBool,
    /// The programs of icons known by GUID, as Windows' settings last had them:
    /// the tray thread needn't read those while an app waits.
    guid_exes: Mutex<HashMap<u128, String>>,
    tx: EventSender,
}

impl Shared {
    fn new(tx: EventSender) -> Shared {
        Shared {
            store: Mutex::new(TrayStore::default()),
            rects: Mutex::new(Vec::new()),
            stopping: AtomicBool::new(false),
            zorder: Mutex::new(()),
            aside: AtomicBool::new(false),
            aside_epoch: AtomicU64::new(0),
            deferred_broadcast: AtomicBool::new(false),
            deferred_ask: AtomicBool::new(false),
            guid_exes: Mutex::new(HashMap::new()),
            tx,
        }
    }

    fn stops(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
    }

    /// Whether ours may come to the front. Standing aside it may not, and
    /// `deferred` is to be made up for afterwards. Only with `zorder` held: the
    /// end of `aside` would miss it otherwise. Returns the `aside_epoch` so the
    /// caller can detect an `aside` that started mid-dispatch.
    fn may_come_first(&self, deferred: &AtomicBool) -> Option<u64> {
        if self.aside.load(Ordering::SeqCst) {
            deferred.store(true, Ordering::SeqCst);
            return None;
        }
        Some(self.aside_epoch.load(Ordering::SeqCst))
    }

    /// Whether a dispatch started at `epoch` finished without ours stepping
    /// aside; false marks `deferred` so it replays once ours is back in front.
    fn undisturbed(&self, epoch: u64, deferred: &AtomicBool) -> bool {
        let _moving = lock(&self.zorder);
        let ok = !self.aside.load(Ordering::SeqCst) && self.aside_epoch.load(Ordering::SeqCst) == epoch;
        if !ok {
            deferred.store(true, Ordering::SeqCst);
        }
        ok
    }

    /// Whether something is still to be made up for.
    fn has_deferred(&self) -> bool {
        self.deferred_broadcast.load(Ordering::SeqCst) || self.deferred_ask.load(Ordering::SeqCst)
    }
}

/// What the thread that looks for held icons is told.
enum HeldCmd {
    /// Explorer is a new one: from the start again.
    Restart,
    /// Windows' taskbar was in front of ours: icons may have gone there, and
    /// what couldn't be asked then can be now.
    Check,
}

thread_local! {
    /// The tray thread's view of `Shared` (its window procedure has no
    /// other way in).
    static SHARED: RefCell<Option<Arc<Shared>>> = const { RefCell::new(None) };
}

/// Running apps get this long to add their icons again before the rest are
/// taken from Windows' taskbar, and then to answer when asked again. Several
/// times: at sign-in everything starts at once, and slowly.
const ADOPT_AFTER: [Duration; 4] = [Duration::from_secs(3), Duration::from_secs(5), Duration::from_secs(15), Duration::from_secs(40)];
/// How often an app that hasn't said where its clicks go is asked after that.
const ASK_AGAIN: u32 = 3;
/// After that, how often the icons only Windows' taskbar is told about are
/// checked: Explorer adds and removes its own (Bluetooth's) without us.
const FOLLOW_EVERY: Duration = Duration::from_secs(5);
/// Every how many of those looks other apps' icons are looked for too: they
/// tell us themselves, so one only Explorer knows is rare, and slow to find.
const EVERYONE: u32 = 6;
/// The least time between two looks that were asked for: going through windows
/// quickly mustn't keep Explorer busy.
const CHECK_EVERY: Duration = Duration::from_secs(2);
/// How long `Drop` waits for `tray-held` before leaving a hung shell call behind.
const HELD_STOP_WAIT: Duration = Duration::from_millis(500);
/// How long Windows' taskbar gets to answer a passed-on message.
const FORWARD_MS: u32 = 2000;
/// `COPYDATASTRUCT::dwData` of an icon message.
const DATA_ICON: usize = 1;
/// `COPYDATASTRUCT::dwData` of "where is my icon?".
pub(super) const DATA_ICON_RECT: usize = 3;
/// What "where is my icon?" asks: its top-left corner, or its size.
const QUERY_POS: u32 = 1;
pub(super) const QUERY_SIZE: u32 = 2;
/// Registered messages (broadcasts such as TaskbarCreated) start here.
pub(super) const FIRST_REGISTERED: u32 = 0xC000;

/// The running receiver. Dropping it (or `stop`) takes the window down.
pub struct TrayHost {
    hwnd: isize,
    shared: Arc<Shared>,
    thread: Option<JoinHandle<()>>,
    /// The one thread that looks for icons only Windows' taskbar has, the
    /// channel to wake it, and a signal sent right before it returns.
    held: Mutex<Option<(mpsc::Sender<HeldCmd>, mpsc::Receiver<()>, JoinHandle<()>)>>,
}

impl TrayHost {
    /// Starts the tray thread and its window; returns once apps can reach it.
    pub fn start(tx: EventSender) -> Result<TrayHost, String> {
        let shared = Arc::new(Shared::new(tx));
        let (ready_tx, ready_rx) = mpsc::channel::<Result<isize, String>>();
        let theirs = shared.clone();
        let thread = std::thread::Builder::new()
            .name("tray".into())
            .spawn(move || run(theirs, ready_tx))
            .map_err(|e| format!("tray thread: {e}"))?;
        match ready_rx.recv() {
            Ok(Ok(hwnd)) => Ok(TrayHost { hwnd, shared, thread: Some(thread), held: Mutex::new(None) }),
            Ok(Err(e)) => {
                let _ = thread.join();
                Err(e)
            }
            Err(_) => {
                let _ = thread.join();
                Err("tray thread ended before it was ready".into())
            }
        }
    }

    /// Takes the window down and ends the thread.
    pub fn stop(self) {
        drop(self);
    }

    pub fn hwnd(&self) -> HWND {
        HWND(self.hwnd as *mut _)
    }

    /// Once running apps have had time to add their icons again, takes the
    /// ones only Windows' taskbar has (see `held`), and asks their apps where
    /// the clicks go. Called again, when Explorer was restarted, the same thread
    /// starts from the beginning.
    pub fn adopt_missing_later(&self) {
        let mut held = lock(&self.held);
        if held.as_ref().is_some_and(|(wake, ..)| wake.send(HeldCmd::Restart).is_ok()) {
            return;
        }
        let (shared, hwnd) = (self.shared.clone(), self.hwnd);
        let (wake, woken) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        match std::thread::Builder::new().name("tray-held".into()).spawn(move || {
            look_for_held(&shared, HWND(hwnd as *mut _), &woken);
            let _ = done_tx.send(());
        }) {
            Ok(t) => *held = Some((wake, done_rx, t)),
            Err(e) => log::debug(&format!("tray: held icons skipped: {e}")),
        }
    }

    /// Looks soon for icons that went to Windows' taskbar while it was in front.
    pub fn recheck_missing(&self) {
        if let Some((wake, ..)) = lock(&self.held).as_ref() {
            let _ = wake.send(HeldCmd::Check);
        }
    }

    /// Asks the apps of icons that can't be clicked yet once more.
    pub fn ask_silent(&self) {
        ask_silent(&self.shared, self.hwnd());
    }

    /// Whether clicks on this icon have nowhere to go: it was taken from
    /// Windows' taskbar and its app hasn't answered.
    pub fn is_silent(&self, id: TrayId) -> bool {
        lock(&self.shared.store).silent().contains(&id)
    }

    /// Every icon, in the order apps added them.
    pub fn snapshot(&self) -> Vec<Icon> {
        lock(&self.shared.store).icons().to_vec()
    }

    /// Where the icons are on screen now (only those shown).
    pub fn set_rects(&self, rects: Vec<(TrayId, RectI)>) {
        *lock(&self.shared.rects) = rects;
    }

    /// Our window takes the bar's place (apps read it to find the taskbar);
    /// it is never shown.
    pub fn set_frame(&self, r: RectI) {
        unsafe {
            let _ = SetWindowPos(self.hwnd(), None, r.left, r.top, r.width(), r.height(), SWP_NOZORDER | SWP_NOACTIVATE);
        }
    }

    /// Puts ours back in front if Windows' taskbar came above it; whether it
    /// had to.
    pub fn ensure_first(&self) -> bool {
        link_band(self.hwnd());
        come_first(self.hwnd())
    }

    /// Runs `ask` with ours behind Windows' own taskbar, which is then the one
    /// that is asked. A dock's strip has to go there directly: to a window of
    /// the same program Windows sends the question without the place, and its
    /// taskbar then says yes and keeps no room (#410).
    pub fn aside<R>(&self, ask: impl FnOnce() -> R) -> R {
        /// Brings ours back to the front, however `ask` ends.
        struct Back<'a>(&'a TrayHost);
        impl Drop for Back<'_> {
            fn drop(&mut self) {
                let shared = &self.0.shared;
                {
                    let _moving = lock(&shared.zorder);
                    shared.aside.store(false, Ordering::SeqCst);
                    self.0.ensure_first();
                }
                if shared.has_deferred() {
                    self.0.recheck_missing();
                }
            }
        }
        let moving = lock(&self.shared.zorder);
        self.shared.aside_epoch.fetch_add(1, Ordering::SeqCst);
        self.shared.aside.store(true, Ordering::SeqCst);
        unsafe {
            let _ = SetWindowPos(self.hwnd(), Some(HWND_BOTTOM), 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        }
        drop(moving);
        let _back = Back(self);
        ask()
    }

    /// Drops the icons of a window that is gone; whether there were any.
    pub fn remove_window(&self, hwnd: u32) -> bool {
        lock(&self.shared.store).remove_window(hwnd)
    }

    /// Drops the icons of apps that ended without saying so (Windows'
    /// own taskbar waits for the pointer to find them); whether any went.
    pub fn remove_dead(&self) -> bool {
        remove_dead_in(&self.shared.store)
    }
}

fn remove_dead_in(store: &Mutex<TrayStore<Arc<OwnedIcon>>>) -> bool {
    lock(store).remove_dead(|h| h == 0 || unsafe { IsWindow(Some(HWND(wide_handle(h) as *mut _))) }.as_bool())
}

/// Drops tray icons whose owning window is gone and notifies the bar.
fn sweep_dead(shared: &Shared) {
    if remove_dead_in(&shared.store) {
        shared.tx.send(AppEvent::TrayChanged);
    }
}

impl Drop for TrayHost {
    fn drop(&mut self) {
        self.shared.stopping.store(true, Ordering::SeqCst);
        // It may be moving our window just now, so it ends before that does.
        // Without its sender it wakes at once.
        let held = lock(&self.held).take();
        if let Some((wake, done, t)) = held {
            drop(wake);
            // Wait briefly for a clean exit; a hung file read (offline share)
            // must not freeze shutdown indefinitely.
            if done.recv_timeout(HELD_STOP_WAIT).is_ok() {
                crate::window::keyhook::finish(t);
            }
        }
        unsafe {
            let _ = PostMessageW(Some(self.hwnd()), WM_CLOSE, WPARAM(0), LPARAM(0));
        }
        if let Some(t) = self.thread.take() {
            crate::window::keyhook::finish(t);
        }
    }
}

/// A lock that survives a panic elsewhere (the data stays usable).
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn come_first(hwnd: HWND) -> bool {
    let first = unsafe { FindWindowW(w!("Shell_TrayWnd"), PCWSTR::null()) }.ok();
    let behind = first != Some(hwnd);
    if behind {
        bring_to_front(hwnd);
    }
    behind
}

fn bring_to_front(hwnd: HWND) {
    unsafe {
        let _ = SetWindowPos(hwnd, Some(HWND_TOPMOST), 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    }
}

/// Where Windows looks for the part of the taskbar that holds the buttons.
const BAND: PCWSTR = w!("TaskbandHWND");

/// Apps take their windows off the taskbar and put them back through the
/// first `Shell_TrayWnd`. Ours leads them on to Windows' taskbar: without it
/// every such call fails, and a window once taken off never comes back.
fn link_band(hwnd: HWND) {
    let Some(theirs) = explorer::explorer_main_tray() else { return };
    unsafe {
        let band = GetPropW(theirs, BAND);
        if !band.is_invalid()
            && GetPropW(hwnd, BAND) != band
            && let Err(e) = SetPropW(hwnd, BAND, Some(band))
        {
            log::debug(&format!("tray: the taskbar's buttons can't be linked: {e}"));
        }
    }
}

fn bring_to_front_async(hwnd: HWND) {
    unsafe {
        let _ = SetWindowPos(hwnd, Some(HWND_TOPMOST), 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE | SWP_ASYNCWINDOWPOS);
    }
}

fn come_first_async(hwnd: HWND) -> bool {
    let first = unsafe { FindWindowW(w!("Shell_TrayWnd"), PCWSTR::null()) }.ok();
    let behind = first != Some(hwnd);
    if behind {
        bring_to_front_async(hwnd);
    }
    behind
}

/// Ours in front for the answers of apps that are to be asked; `None` when it
/// stands behind on purpose just now. Uses async positioning so the worker
/// never blocks on the tray window's thread.
fn come_first_if_not_aside(shared: &Shared, hwnd: HWND, deferred: &AtomicBool) -> Option<u64> {
    let _moving = lock(&shared.zorder);
    let epoch = shared.may_come_first(deferred)?;
    come_first_async(hwnd);
    Some(epoch)
}

/// The thread behind `adopt_missing_later`, until the sender is dropped.
fn look_for_held(shared: &Shared, hwnd: HWND, woken: &mpsc::Receiver<HeldCmd>) {
    let begin = || {
        if let Some(epoch) = come_first_if_not_aside(shared, hwnd, &shared.deferred_broadcast) {
            held::broadcast_message_windows(&|| shared.stops());
            let _ = shared.undisturbed(epoch, &shared.deferred_broadcast);
        }
    };
    let mut finder = Finder::default();
    let mut asked = Vec::new();
    let mut plan = Schedule::new(Instant::now());
    begin();
    loop {
        let told = woken.recv_timeout(plan.until().saturating_duration_since(Instant::now()));
        if shared.stops() {
            return;
        }
        match told {
            Ok(HeldCmd::Restart) => {
                begin();
                asked.clear();
                plan = Schedule::new(Instant::now());
            }
            Ok(HeldCmd::Check) => {
                if shared.deferred_broadcast.swap(false, Ordering::SeqCst) {
                    begin();
                }
                if shared.deferred_ask.swap(false, Ordering::SeqCst) {
                    let _ = ask_silent(shared, hwnd);
                }
                plan.check(Instant::now());
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => return,
            Err(mpsc::RecvTimeoutError::Timeout) => {
                if shared.deferred_broadcast.swap(false, Ordering::SeqCst) {
                    begin();
                }
                let Some(due) = plan.due(Instant::now()) else { continue };
                match due.look {
                    Look::First => {
                        refresh_adopted(shared, &mut finder);
                        let _ = adopt_missing(shared, &mut finder);
                        shared.deferred_ask.store(false, Ordering::SeqCst);
                        let _ = ask_silent(shared, hwnd);
                    }
                    Look::Follow(whose) => {
                        let replay_ask = shared.deferred_ask.swap(false, Ordering::SeqCst);
                        follow_and_ask(shared, hwnd, &mut finder, whose, &mut asked, replay_ask);
                    }
                }
                plan.done(due, Instant::now());
            }
        }
    }
}

/// What a look for held icons does.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Look {
    /// One of the first few: everyone's icons are taken, and every silent app asked.
    First,
    Follow(Whose),
}

/// A look that is to be made now.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Due {
    look: Look,
    /// Whether it is the next of the regular ones, or was only asked for.
    regular: bool,
}

/// When `look_for_held` looks next. Kept as times, so that being woken doesn't
/// put a look off.
struct Schedule {
    /// Regular looks made since the start, and when the next one is.
    looks: u32,
    next: Instant,
    /// When everyone's icons were last looked for, and when a look that was
    /// asked for is.
    last_check: Option<Instant>,
    pending_check: Option<Instant>,
}

impl Schedule {
    /// From the start, with nothing asked for.
    fn new(now: Instant) -> Schedule {
        Schedule { looks: 0, next: now + wait_before(0), last_check: None, pending_check: None }
    }

    fn until(&self) -> Instant {
        self.pending_check.map_or(self.next, |c| c.min(self.next))
    }

    /// A look is asked for.
    fn check(&mut self, now: Instant) {
        self.pending_check = self.pending_check.or_else(|| Some(check_at(now, self.last_check)));
    }

    /// The one look to make now: with both due, one for everyone does for both.
    fn due(&self, now: Instant) -> Option<Due> {
        let check = self.pending_check.is_some_and(|c| c <= now);
        let regular = self.next <= now;
        let after_first = self.looks.saturating_add(1).saturating_sub(ADOPT_AFTER.len() as u32);
        let look = match (regular, check) {
            (false, false) => return None,
            (true, _) if after_first == 0 => Look::First,
            (_, true) => Look::Follow(Whose::Everyone),
            (true, false) => Look::Follow(whose_turn(after_first)),
        };
        Some(Due { look, regular })
    }

    /// `due` was made, and ended `now`: Explorer may have been slow.
    fn done(&mut self, due: Due, now: Instant) {
        if due.look != Look::Follow(Whose::Explorer) {
            (self.last_check, self.pending_check) = (Some(now), None);
        }
        if due.regular {
            self.looks = self.looks.saturating_add(1);
            self.next = now + wait_before(self.looks);
        }
    }
}

/// How long to wait for the next look after `looks` of them.
fn wait_before(looks: u32) -> Duration {
    ADOPT_AFTER.get(looks as usize).copied().unwrap_or(FOLLOW_EVERY)
}

/// When a look asked for `now` is made: at once, or a while after the last one.
fn check_at(now: Instant, last: Option<Instant>) -> Instant {
    last.map_or(now, |l| now.max(l + CHECK_EVERY))
}

fn follow_and_ask(shared: &Shared, hwnd: HWND, finder: &mut Finder, whose: Whose, asked: &mut Vec<(TrayId, u32)>, replay_ask: bool) {
    sweep_dead(shared);
    let backfilled = follow_explorer(shared, finder, whose);
    if shared.stops() {
        return;
    }
    if !backfilled.is_empty() {
        // An icon that just learned its program gets its full share of asks.
        asked.retain(|(id, _)| !backfilled.contains(id));
    }
    let silent = lock(&shared.store).silent();
    let due = has_due(&silent, asked);
    if (due || replay_ask) && ask_silent(shared, hwnd) && due {
        record_asked(asked);
    }
}

/// The answers go to the first `Shell_TrayWnd`, so ours is put there first.
/// Returns true only when the requests ran while ours stayed in front.
fn ask_silent(shared: &Shared, hwnd: HWND) -> bool {
    let owners: Vec<(u32, String)> = {
        let store = lock(&shared.store);
        let silent = store.silent();
        store.icons().iter().filter(|i| silent.contains(&i.id)).map(|i| (i.hwnd, i.exe.clone())).collect()
    };
    if owners.is_empty() || shared.stops() {
        return false;
    }
    let Some(epoch) = come_first_if_not_aside(shared, hwnd, &shared.deferred_ask) else {
        return false;
    };
    log::debug(&format!("tray: asking about {} icon(s) that can't be clicked", owners.len()));
    held::ask_again(&owners, &|| shared.stops());
    shared.undisturbed(epoch, &shared.deferred_ask)
}

/// Keeps `asked` in step with `silent` and reports whether at least one still
/// has retries left (without advancing counts until the ask succeeds).
fn has_due(silent: &[TrayId], asked: &mut Vec<(TrayId, u32)>) -> bool {
    asked.retain(|(id, _)| silent.contains(id));
    for id in silent {
        if !asked.iter().any(|(a, _)| a == id) {
            asked.push((*id, 0));
        }
    }
    asked.iter().any(|(_, n)| *n < ASK_AGAIN)
}

fn record_asked(asked: &mut [(TrayId, u32)]) {
    asked.iter_mut().for_each(|(_, n)| *n += 1);
}

#[cfg(test)]
fn still_to_ask(silent: &[TrayId], asked: &mut Vec<(TrayId, u32)>) -> bool {
    let due = has_due(silent, asked);
    if due {
        record_asked(asked);
    }
    due
}

/// Drops the taken icons Explorer let go of and takes any new ones; returns
/// GUID icons whose missing program path was just learned.
fn follow_explorer(shared: &Shared, finder: &mut Finder, whose: Whose) -> Vec<TrayId> {
    if shared.stops() {
        return Vec::new();
    }
    let Some(explorer) = explorer::explorer_main_tray() else { return Vec::new() };
    // Asked outside the lock: Explorer may be slow.
    let adopted = lock(&shared.store).adopted();
    let gone: Vec<TrayId> = adopted
        .into_iter()
        .filter(|&(id, hwnd, uid)| match id {
            _ if shared.stops() => false,
            TrayId::Guid(g) => held::still_holds_guid(explorer, g) == Some(false),
            TrayId::Window(..) => held::still_holds(explorer, hwnd, uid) == Some(false),
        })
        .map(|(id, ..)| id)
        .collect();
    if shared.stops() {
        return Vec::new();
    }
    if !gone.is_empty() && lock(&shared.store).drop_adopted(&gone) {
        log::debug(&format!("tray: {} icon(s) Windows' taskbar let go of", gone.len()));
        shared.tx.send(AppEvent::TrayChanged);
    }
    refresh_adopted(shared, finder);
    adopt_from(shared, explorer, finder, whose).1
}

/// Re-reads saved `IconSnapshot` / `InitialTooltip` values for icons that have
/// not received a live `NIM_ICON` yet.
fn refresh_adopted(shared: &Shared, finder: &mut Finder) {
    let waiting: Vec<(TrayId, String)> = {
        let store = lock(&shared.store);
        let ids = store.snapshot_backed();
        store.icons().iter().filter(|i| ids.contains(&i.id)).map(|i| (i.id, i.exe.clone())).collect()
    };
    let updates = finder.refresh(&waiting, &|| shared.stops());
    if updates.is_empty() || shared.stops() {
        return;
    }
    let refreshed = {
        let mut store = lock(&shared.store);
        updates.into_iter().filter(|(id, icon, tip)| store.refresh_adopted(*id, icon.clone(), tip.clone())).count()
    };
    if refreshed > 0 {
        log::debug(&format!("tray: {refreshed} adopted icon(s) refreshed from Windows' taskbar"));
        shared.tx.send(AppEvent::TrayChanged);
    }
}

/// Whose icons a look for new ones is about.
fn whose_turn(look: u32) -> Whose {
    if look.is_multiple_of(EVERYONE) { Whose::Everyone } else { Whose::Explorer }
}

fn adopt_missing(shared: &Shared, finder: &mut Finder) -> Vec<TrayId> {
    match explorer::explorer_main_tray() {
        Some(tray) => adopt_from(shared, tray, finder, Whose::Everyone).1,
        None => Vec::new(),
    }
}

/// Takes the icons only Explorer holds; (how many added, GUID icons whose
/// missing program path was just learned).
fn adopt_from(shared: &Shared, explorer: HWND, finder: &mut Finder, whose: Whose) -> (usize, Vec<TrayId>) {
    if shared.stops() {
        return (0, Vec::new());
    }
    // Not under the lock: Explorer may be slow, and apps may be adding.
    let known: Vec<TrayId> = lock(&shared.store).icons().iter().map(|i| i.id).collect();
    let found = finder.missing(explorer, &known, whose, &|| shared.stops());
    if shared.stops() {
        return (0, Vec::new());
    }
    let mut backfilled = Vec::new();
    if let Some(exes) = finder.guid_exes() {
        {
            let mut store = lock(&shared.store);
            for (&g, exe) in &exes {
                let id = TrayId::Guid(g);
                if store.fill_exe(id, exe) {
                    backfilled.push(id);
                }
            }
        }
        *lock(&shared.guid_exes) = exes;
    }
    let added = found.into_iter().filter(|i| lock(&shared.store).adopt(i.clone())).count();
    if added > 0 || !backfilled.is_empty() {
        if added > 0 {
            log::debug(&format!("tray: {added} icon(s) taken from Windows' taskbar"));
        }
        shared.tx.send(AppEvent::TrayChanged);
    }
    if whose == Whose::Everyone {
        fill_blank(shared, finder);
    }
    (added, backfilled)
}

/// Icons that came without a picture get the one Windows keeps of them: at
/// sign-in it may not have been saved yet when an icon was taken, and an app
/// seldom sends its picture twice (WhatsApp's slot stayed empty). Until there
/// is one, their program's stands in.
fn fill_blank(shared: &Shared, finder: &mut Finder) {
    let blank = lock(&shared.store).blank();
    let mut filled = 0;
    for (id, picture, stands_in) in finder.pictures(&blank, &|| shared.stops()) {
        if shared.stops() {
            return;
        }
        let mut store = lock(&shared.store);
        if store.fill(id, picture) {
            filled += 1;
            if stands_in {
                store.expect_saved(id);
            }
        }
    }
    if filled > 0 {
        log::debug(&format!("tray: {filled} empty icon(s) given a picture"));
        shared.tx.send(AppEvent::TrayChanged);
    }
}

/// The tray thread: our windows, then their messages until `stop`.
fn run(shared: Arc<Shared>, ready: mpsc::Sender<Result<isize, String>>) {
    SHARED.with_borrow_mut(|s| *s = Some(shared));
    let hwnd = match create_windows() {
        Ok(h) => h,
        Err(e) => {
            let _ = ready.send(Err(e));
            return;
        }
    };
    link_band(hwnd);
    bring_to_front(hwnd);
    let _ = ready.send(Ok(hwnd.0 as isize));
    let mut msg = MSG::default();
    unsafe {
        while GetMessageW(&mut msg, None, 0, 0).0 > 0 {
            let _ = TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
    SHARED.with_borrow_mut(|s| *s = None);
}

fn register(class: PCWSTR, proc: WNDPROC) -> Result<(), String> {
    let instance = unsafe { GetModuleHandleW(None) }.map_err(|e| e.to_string())?;
    let wc = WNDCLASSEXW {
        cbSize: size_of::<WNDCLASSEXW>() as u32,
        lpfnWndProc: proc,
        hInstance: instance.into(),
        lpszClassName: class,
        ..Default::default()
    };
    // A second start in the same run finds the class already there.
    if unsafe { RegisterClassExW(&wc) } == 0 {
        let e = unsafe { GetLastError() };
        if e != ERROR_CLASS_ALREADY_EXISTS {
            return Err(format!("tray class: {e:?}"));
        }
    }
    Ok(())
}

/// `Shell_TrayWnd` (a never-shown topmost tool window) and the
/// `TrayNotifyWnd` child some apps look for inside it.
fn create_windows() -> Result<HWND, String> {
    register(w!("Shell_TrayWnd"), Some(tray_proc))?;
    register(w!("TrayNotifyWnd"), Some(plain_proc))?;
    let instance = unsafe { GetModuleHandleW(None) }.map_err(|e| e.to_string())?;
    let ex = WS_EX_TOOLWINDOW | WS_EX_TOPMOST;
    let hwnd = unsafe { CreateWindowExW(ex, w!("Shell_TrayWnd"), w!(""), WS_POPUP, 0, 0, 0, 0, None, None, Some(instance.into()), None) }
        .map_err(|e| format!("tray window: {e}"))?;
    let child = unsafe {
        CreateWindowExW(WINDOW_EX_STYLE(0), w!("TrayNotifyWnd"), w!(""), WS_CHILD, 0, 0, 0, 0, Some(hwnd), None, Some(instance.into()), None)
    };
    if let Err(e) = child {
        log::debug(&format!("tray: TrayNotifyWnd failed: {e}"));
    }
    Ok(hwnd)
}

unsafe extern "system" fn plain_proc(hwnd: HWND, msg: u32, wp: WPARAM, lp: LPARAM) -> LRESULT {
    unsafe { DefWindowProcW(hwnd, msg, wp, lp) }
}

unsafe extern "system" fn tray_proc(hwnd: HWND, msg: u32, wp: WPARAM, lp: LPARAM) -> LRESULT {
    match msg {
        WM_COPYDATA => on_copydata(wp, lp),
        WM_CLOSE => {
            if SHARED.with_borrow(|s| s.as_ref().is_some_and(|s| s.stopping.load(Ordering::SeqCst))) {
                unsafe {
                    let _ = DestroyWindow(hwnd);
                }
            }
            LRESULT(0)
        }
        WM_DESTROY => {
            unsafe {
                let _ = RemovePropW(hwnd, BAND);
                PostQuitMessage(0);
            }
            LRESULT(0)
        }
        // Explorer's own messages. Registered ones are broadcasts, which
        // reach Explorer by themselves.
        m if m == WM_COMMAND || (WM_USER..FIRST_REGISTERED).contains(&m) => {
            if unsafe { InSendMessage() }.as_bool() {
                forward(m, wp, lp)
            } else {
                post_on(m, wp, lp);
                LRESULT(0)
            }
        }
        _ => unsafe { DefWindowProcW(hwnd, msg, wp, lp) },
    }
}

fn on_copydata(wp: WPARAM, lp: LPARAM) -> LRESULT {
    if lp.0 == 0 {
        return LRESULT(0);
    }
    // SAFETY: WM_COPYDATA's lParam is a COPYDATASTRUCT for the whole call.
    let cds = unsafe { &*(lp.0 as *const COPYDATASTRUCT) };
    let bytes: &[u8] = if cds.lpData.is_null() || cds.cbData == 0 {
        &[]
    } else {
        // SAFETY: lpData holds cbData bytes for the whole call.
        unsafe { std::slice::from_raw_parts(cds.lpData as *const u8, cds.cbData as usize) }
    };
    match cds.dwData {
        DATA_ICON => match parse_tray(bytes) {
            Some(m) => on_icon(&m, wp, lp),
            None => forward(WM_COPYDATA, wp, lp),
        },
        DATA_ICON_RECT => {
            let Some((what, id)) = parse_icon_query(bytes) else { return LRESULT(0) };
            let rect = SHARED.with_borrow(|s| s.as_ref().and_then(|s| lock(&s.rects).iter().find(|(i, _)| *i == id).map(|(_, r)| *r)));
            LRESULT(rect_answer(what, rect))
        }
        // App bars and anything else are Windows' taskbar's business.
        _ => forward(WM_COPYDATA, wp, lp),
    }
}

/// One `Shell_NotifyIcon` call: kept for our bar, then passed on so
/// Windows' taskbar keeps the same icons.
fn on_icon(m: &TrayMsg, wp: WPARAM, lp: LPARAM) -> LRESULT {
    let icon = if m.flags & NIF_ICON != 0 && m.icon != 0 { copy_icon(m.icon) } else { None };
    let sent = m.flags;
    let m = &with_usable_picture(m, icon.is_some());
    // It did send a picture, so the one it had isn't taken away.
    let keep_icon = m.flags != sent;
    let mut exe = if m.op == NIM_ADD { exe_of_icon(m) } else { String::new() };
    let applied = SHARED.with_borrow(|s| {
        s.as_ref().map(|s| {
            let mut store = lock(&s.store);
            let (accepted, changed) = store.apply(m, icon.clone(), &exe);
            (accepted, changed, store.rev())
        })
    });
    let Some((mut accepted, mut changed, before_rev)) = applied else {
        return forward(WM_COPYDATA, wp, lp);
    };
    // Other messages are handled in here while Windows' taskbar takes its time.
    let answer = forward(WM_COPYDATA, wp, lp);
    // What Windows' taskbar took, its app must hear was taken.
    if !accepted && answer.0 != 0 {
        accepted = matches!(m.op, NIM_ADD | NIM_MODIFY | NIM_SETVERSION | NIM_DELETE);
        if m.op == NIM_MODIFY {
            exe = exe_of_icon(m);
        }
        changed = SHARED.with_borrow(|s| s.as_ref().is_some_and(|s| lock(&s.store).apply_forwarded(m, icon, &exe, keep_icon, before_rev)));
    }
    if changed {
        SHARED.with_borrow(|s| s.iter().for_each(|s| s.tx.send(AppEvent::TrayChanged)));
    }
    LRESULT(accepted as isize)
}

/// `m` without its new picture when that couldn't be copied: the icon then
/// keeps the one it has, rather than going blank.
fn with_usable_picture(m: &TrayMsg, copied: bool) -> TrayMsg {
    let failed = m.flags & NIF_ICON != 0 && m.icon != 0 && !copied;
    TrayMsg { flags: if failed { m.flags & !NIF_ICON } else { m.flags }, ..m.clone() }
}

fn copy_icon(v: u32) -> Option<Arc<OwnedIcon>> {
    match unsafe { CopyIcon(HICON(wide_handle(v) as *mut _)) } {
        Ok(copy) => Some(Arc::new(OwnedIcon::new(copy))),
        Err(e) => {
            log::debug(&format!("tray: CopyIcon failed for handle {v:#x}: {e}"));
            None
        }
    }
}

/// The program of the icon `m` is about. A message may name its GUID alone
/// (WhatsApp's changes do): read from the worker's cache only so the tray
/// window never blocks on the registry; misses are backfilled by the worker.
fn exe_of_icon(m: &TrayMsg) -> String {
    let exe = exe_of(m.hwnd);
    let Some(g) = m.guid.filter(|_| exe.is_empty()) else { return exe };
    SHARED.with_borrow(|s| s.as_ref().and_then(|s| lock(&s.guid_exes).get(&g).cloned())).unwrap_or_default()
}

/// The program of the window an icon belongs to.
fn exe_of(hwnd: u32) -> String {
    let mut pid = 0u32;
    unsafe { GetWindowThreadProcessId(HWND(wide_handle(hwnd) as *mut _), Some(&mut pid)) };
    if pid == 0 {
        return String::new();
    }
    crate::taskmgr::sys::exe_path(pid).unwrap_or_default()
}

/// Sends a message on to Windows' taskbar and returns its answer (0 when
/// Explorer isn't there or doesn't answer in time).
fn forward(msg: u32, wp: WPARAM, lp: LPARAM) -> LRESULT {
    let Some(tray) = explorer::explorer_main_tray() else { return LRESULT(0) };
    let mut result = 0usize;
    let ok = unsafe { SendMessageTimeoutW(tray, msg, wp, lp, SMTO_ABORTIFHUNG, FORWARD_MS, Some(&mut result)) };
    if ok.0 == 0 { LRESULT(0) } else { LRESULT(result as isize) }
}

/// Posts a message on to Windows' taskbar (it was posted to us).
fn post_on(msg: u32, wp: WPARAM, lp: LPARAM) {
    if let Some(tray) = explorer::explorer_main_tray() {
        unsafe {
            let _ = PostMessageW(Some(tray), msg, wp, lp);
        }
    }
}

/// The answer to "where is my icon?": its corner or its size packed as two
/// 16-bit halves, 0 when we don't show it.
pub fn rect_answer(what: u32, rect: Option<RectI>) -> isize {
    let pack = |lo: i32, hi: i32| ((lo as u16 as u32) | ((hi as u16 as u32) << 16)) as isize;
    match (what, rect) {
        (QUERY_POS, Some(r)) => pack(r.left, r.top),
        (QUERY_SIZE, Some(r)) => pack(r.width(), r.height()),
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explorers_own_icons_are_looked_for_each_time_the_rest_twice_a_minute() {
        let turns: Vec<Whose> = (1..=12).map(whose_turn).collect();
        assert_eq!(turns.iter().filter(|t| **t == Whose::Everyone).count(), 2);
        assert_eq!((turns[0], turns[5], turns[11]), (Whose::Explorer, Whose::Everyone, Whose::Everyone));
        assert_eq!(FOLLOW_EVERY * EVERYONE, Duration::from_secs(30));
    }

    #[test]
    fn looks_follow_the_start_schedule_and_then_a_steady_pace() {
        let waits: Vec<Duration> = (0..6).map(wait_before).collect();
        assert_eq!(waits[..4], ADOPT_AFTER);
        assert_eq!(waits[4..], [FOLLOW_EVERY; 2]);
    }

    #[test]
    fn a_look_asked_for_comes_at_once_but_not_twice_in_a_row() {
        let t = Instant::now();
        assert_eq!(check_at(t, None), t);
        let soon = t + Duration::from_millis(300);
        assert_eq!(check_at(soon, Some(t)), t + CHECK_EVERY, "put off, not left out");
        let later = t + CHECK_EVERY * 2;
        assert_eq!(check_at(later, Some(t)), later);
    }

    #[test]
    fn explorer_starting_again_forgets_the_look_that_was_asked_for() {
        let t = Instant::now();
        let mut plan = Schedule::new(t);
        plan.done(Due { look: Look::Follow(Whose::Everyone), regular: false }, t);
        plan.check(t);
        assert_eq!(plan.until(), t + CHECK_EVERY);
        let t = t + Duration::from_secs(1);
        plan = Schedule::new(t);
        assert_eq!(plan.until(), t + ADOPT_AFTER[0]);
        assert_eq!(plan.due(t + CHECK_EVERY), None, "apps first get their time to add their icons");
        plan.check(t);
        assert_eq!(plan.until(), t, "nor is the next one put off for it");
    }

    #[test]
    fn two_looks_due_at_once_are_one_for_everyone() {
        let t = Instant::now();
        let mut plan = Schedule { looks: ADOPT_AFTER.len() as u32, next: t, last_check: None, pending_check: None };
        assert_eq!(plan.due(t), Some(Due { look: Look::Follow(Whose::Explorer), regular: true }));
        plan.check(t);
        let both = plan.due(t).unwrap();
        assert_eq!(both, Due { look: Look::Follow(Whose::Everyone), regular: true });
        plan.done(both, t);
        assert_eq!((plan.due(t), plan.until()), (None, t + FOLLOW_EVERY), "nothing is left of either");
        // One that was only asked for doesn't put the regular ones off.
        let later = t + CHECK_EVERY;
        plan.check(later);
        let asked = plan.due(later).unwrap();
        assert_eq!(asked, Due { look: Look::Follow(Whose::Everyone), regular: false });
        plan.done(asked, later);
        assert_eq!(plan.until(), t + FOLLOW_EVERY);
        // Explorer's own alone don't answer it.
        plan.check(later);
        plan.done(Due { look: Look::Follow(Whose::Explorer), regular: true }, later);
        assert_eq!(plan.until(), later + CHECK_EVERY);
    }

    #[test]
    fn the_first_looks_are_for_everyone_and_come_in_order() {
        let mut t = Instant::now();
        let mut plan = Schedule::new(t);
        let looks: Vec<Look> = (0..5)
            .map(|_| {
                t = plan.until();
                plan.check(t);
                let due = plan.due(t).unwrap();
                plan.done(due, t);
                due.look
            })
            .collect();
        assert_eq!(looks, [Look::First, Look::First, Look::First, Look::First, Look::Follow(Whose::Everyone)]);
    }

    #[test]
    fn what_cannot_be_asked_while_ours_stands_aside_is_made_up_for() {
        let (tx, _rx) = EventSender::new(HWND::default());
        let shared = Shared::new(tx);
        let e0 = shared.may_come_first(&shared.deferred_ask).expect("not aside");
        assert!(shared.undisturbed(e0, &shared.deferred_ask) && !shared.has_deferred());
        // If aside starts mid-dispatch, undisturbed catches the epoch bump and defers.
        let e1 = shared.may_come_first(&shared.deferred_ask).expect("not aside");
        shared.aside_epoch.fetch_add(1, Ordering::SeqCst);
        assert!(!shared.undisturbed(e1, &shared.deferred_ask) && shared.has_deferred());
        assert!(shared.deferred_ask.swap(false, Ordering::SeqCst) && !shared.has_deferred());
        shared.aside.store(true, Ordering::SeqCst);
        assert!(shared.may_come_first(&shared.deferred_ask).is_none() && shared.has_deferred());
        assert!(!shared.deferred_broadcast.load(Ordering::SeqCst), "only what was wanted");
        assert!(shared.may_come_first(&shared.deferred_broadcast).is_none());
        shared.aside.store(false, Ordering::SeqCst);
        assert!(shared.deferred_ask.swap(false, Ordering::SeqCst) && shared.has_deferred());
        assert!(shared.deferred_broadcast.swap(false, Ordering::SeqCst) && !shared.has_deferred());
        assert!(shared.may_come_first(&shared.deferred_ask).is_some() && !shared.has_deferred());
    }

    #[test]
    fn an_app_that_never_answers_is_asked_only_a_few_times() {
        let (a, b) = (TrayId::Window(1, 1), TrayId::Guid(2));
        let mut asked = Vec::new();
        assert!(!still_to_ask(&[], &mut asked));
        let times = (0..10).filter(|_| still_to_ask(&[a], &mut asked)).count();
        assert_eq!(times, ASK_AGAIN as usize);
        assert!(still_to_ask(&[a, b], &mut asked), "a new one is asked about");
        // It answered, and later went silent again.
        assert!(!still_to_ask(&[], &mut asked) && still_to_ask(&[a], &mut asked));
    }

    #[test]
    fn a_picture_that_cannot_be_copied_leaves_the_old_one() {
        let m = TrayMsg { flags: NIF_ICON | 4, icon: 9, ..TrayMsg::default() };
        assert_eq!(with_usable_picture(&m, true), m);
        assert_eq!(with_usable_picture(&m, false).flags, 4);
        // An app may take its picture away on purpose.
        let none = TrayMsg { icon: 0, ..m };
        assert_eq!(with_usable_picture(&none, false), none);
    }

    #[test]
    fn an_icon_rect_is_answered_as_corner_then_size() {
        let r = RectI { left: -40, top: 1000, right: -10, bottom: 1032 };
        assert_eq!(rect_answer(QUERY_POS, Some(r)), ((-40i32 as u16 as u32) | (1000 << 16)) as isize);
        assert_eq!(rect_answer(QUERY_SIZE, Some(r)), (30 | (32 << 16)) as isize);
        assert_eq!(rect_answer(QUERY_POS, None), 0);
        assert_eq!(rect_answer(7, Some(r)), 0);
    }

    /// Live check (run with --ignored): running apps re-add their icons to
    /// us when asked, as when Explorer restarts. Counts only.
    #[test]
    #[ignore]
    fn live_running_apps_add_their_icons() {
        use windows::Win32::UI::WindowsAndMessaging::{HWND_BROADCAST, RegisterWindowMessageW};
        let (tx, _rx) = EventSender::new(HWND::default());
        let host = TrayHost::start(tx).expect("tray host");
        host.ensure_first();
        unsafe {
            let created = RegisterWindowMessageW(w!("TaskbarCreated"));
            let _ = PostMessageW(Some(HWND_BROADCAST), created, WPARAM(0), LPARAM(0));
        }
        std::thread::sleep(std::time::Duration::from_secs(3));
        let icons = host.snapshot();
        host.stop();
        let settings = super::super::settings::read_settings();
        let count = |f: &dyn Fn(&Icon) -> bool| icons.iter().filter(|i| f(i)).count();
        println!(
            "icons {}, with picture {}, with tip {}, with program {}, with callback {}, hidden {}, guid {}, promoted {}",
            icons.len(),
            count(&|i| i.icon.is_some()),
            count(&|i| !i.tip.is_empty()),
            count(&|i| !i.exe.is_empty()),
            count(&|i| i.callback != 0),
            count(&|i| i.hidden),
            count(&|i| matches!(i.id, TrayId::Guid(_))),
            count(&|i| super::super::settings::is_promoted(settings.as_deref(), match i.id { TrayId::Guid(g) => Some(g), _ => None }, i.uid, &i.exe)),
        );
        assert!(!icons.is_empty());
    }

    /// Live check (run with --ignored): at sign-in apps may add their icons
    /// while Windows' taskbar is in front, so we only take them over, with no
    /// way to click them. Asked again, their apps tell us. Counts only.
    #[test]
    #[ignore]
    fn live_icons_we_only_took_over_can_be_clicked_after_asking() {
        use windows::Win32::UI::WindowsAndMessaging::{FindWindowExW, GetShellWindow};
        let (tx, _rx) = EventSender::new(HWND::default());
        let host = TrayHost::start(tx).expect("tray host");
        // Explorer's own, also while the app runs with its dock.
        let pid_of = |h: HWND| {
            let mut pid = 0u32;
            unsafe { GetWindowThreadProcessId(h, Some(&mut pid)) };
            pid
        };
        let shell = pid_of(unsafe { GetShellWindow() });
        let mut tray = None;
        while let Ok(h) = unsafe { FindWindowExW(None, tray, w!("Shell_TrayWnd"), None) } {
            tray = Some(h);
            if pid_of(h) == shell {
                break;
            }
        }
        adopt_from(&host.shared, tray.expect("Windows' taskbar"), &mut Finder::default(), Whose::Everyone);
        let (all, before) = (host.snapshot().len(), lock(&host.shared.store).silent().len());
        host.ask_silent();
        std::thread::sleep(Duration::from_secs(3));
        let after = lock(&host.shared.store).silent().len();
        host.stop();
        println!("icons {all}, not clickable: {before} before asking, {after} after");
        assert!(before > 0 && after < before);
    }

    /// Live check (run with --ignored): an app asking where its icon is
    /// (Shell_NotifyIconGetRect) reaches our window and gets our rect back.
    /// Everything else in that moment is passed on to Windows' taskbar.
    #[test]
    #[ignore]
    fn live_icon_rect_query_reaches_us() {
        use windows::Win32::Foundation::RECT;
        use windows::Win32::UI::Shell::{NOTIFYICONIDENTIFIER, Shell_NotifyIconGetRect};
        let (tx, _rx) = EventSender::new(HWND::default());
        let host = TrayHost::start(tx).expect("tray host");
        let me = host.hwnd();
        let r = RectI { left: 11, top: 22, right: 43, bottom: 54 };
        host.set_rects(vec![(TrayId::Window(me.0 as isize as u32, 7), r)]);
        host.ensure_first();
        let nii = NOTIFYICONIDENTIFIER { cbSize: size_of::<NOTIFYICONIDENTIFIER>() as u32, hWnd: me, uID: 7, ..Default::default() };
        let got = unsafe { Shell_NotifyIconGetRect(&nii) };
        host.stop();
        assert_eq!(got.ok(), Some(RECT { left: 11, top: 22, right: 43, bottom: 54 }));
    }
}
