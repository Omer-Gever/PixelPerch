//! Icons Windows' taskbar already holds that their apps never sent us.
//!
//! When our bar starts it asks running apps to add their icons again, but
//! Windows keeps that request from apps running as administrator, a few apps
//! ignore it, and at sign-in others answer while Windows' taskbar is in front
//! of ours. Explorer still has their icons, and Windows' settings keep each
//! one's picture and tip, so we take them from there. Windows 10 keeps no
//! picture: the program's own stands in. Where their clicks go isn't kept
//! anywhere: `ask_again` has their apps say it.

use std::collections::HashMap;
use std::sync::Arc;

use windows::Win32::Foundation::{E_INVALIDARG, HWND, LPARAM, WPARAM};
use windows::Win32::Graphics::Imaging::{
    CLSID_WICImagingFactory, GUID_WICPixelFormat32bppBGRA, IWICImagingFactory, WICBitmapDitherTypeNone, WICBitmapPaletteTypeMedianCut,
    WICDecodeMetadataCacheOnDemand,
};
use windows::Win32::System::Com::{CLSCTX_INPROC_SERVER, COINIT_MULTITHREADED, CoCreateInstance, CoInitializeEx, CoUninitialize};
use windows::Win32::System::DataExchange::COPYDATASTRUCT;
use windows::Win32::UI::Shell::ExtractIconExW;
use windows::Win32::UI::WindowsAndMessaging::{
    CopyIcon, CreateIconFromResourceEx, EnumWindows, FindWindowExW, GetShellWindow, GetWindowThreadProcessId, HICON, HWND_MESSAGE, IDI_APPLICATION,
    IDI_SHIELD, LR_DEFAULTCOLOR, LoadIconW, PostMessageW, RegisterWindowMessageW, SMTO_ABORTIFHUNG, SendMessageTimeoutW, WM_COPYDATA, WM_MOUSEMOVE, WM_USER,
};

use super::click::VERSION_3;
use super::host::{DATA_ICON_RECT, FIRST_REGISTERED, Icon, OwnedIcon, QUERY_SIZE};
use super::parse::{TrayId, icon_query, icon_query_guid};
use super::settings::{self, IconSetting, read_look};
use super::{wide_handle, windows_sign};
use crate::events::WM_APP_TRAY;
use crate::log;
use crate::taskmgr::sys;
use windows::core::{BOOL, HSTRING, PCWSTR, Result, w};

/// How long Explorer gets to answer each question.
const ASK_MS: u32 = 500;
/// The icon format CreateIconFromResourceEx reads (also for PNG data).
const ICON_FORMAT: u32 = 0x0003_0000;
/// The largest saved picture worth reading (px; Windows keeps up to 256).
const MAX_PICTURE: u32 = 512;
/// How far apart a grey's channels may be.
const GREY_SPREAD: u8 = 4;

/// A window and the file name of its program.
#[derive(Clone, Debug, PartialEq)]
pub struct Owner {
    pub hwnd: u32,
    pub pid: u32,
    pub image: String,
}

/// The windows that may own the icon of `s`: those of its program. Icons
/// known by GUID only can't be asked about this way.
pub fn candidates<'a>(s: &IconSetting, windows: &'a [Owner]) -> Vec<&'a Owner> {
    let file = s.exe.rsplit(['\\', '/']).next().unwrap_or_default();
    if s.uid.is_none() || file.is_empty() {
        return Vec::new();
    }
    windows.iter().filter(|w| w.image.eq_ignore_ascii_case(file)).collect()
}

/// What Explorer is asked about an icon by.
#[derive(Clone, Copy, Debug, PartialEq)]
enum AskBy {
    Guid(u128),
    /// Its number, with each window of its program.
    Number(u32),
}

/// The GUID goes first: Explorer knows an icon that has one by nothing else,
/// whatever number Windows' settings keep along with it.
fn ask_by(s: &IconSetting) -> Option<AskBy> {
    s.guid.map(AskBy::Guid).or(s.uid.map(AskBy::Number))
}

/// What Windows remembers of the icon `id` of program `exe`.
fn setting_of<'a>(settings: &'a [IconSetting], id: TrayId, exe: &str) -> Option<&'a IconSetting> {
    settings.iter().find(|s| match id {
        TrayId::Guid(g) => s.guid == Some(g),
        TrayId::Window(_, uid) => s.uid == Some(uid) && s.exe.eq_ignore_ascii_case(exe),
    })
}

/// Where the picture of an icon that only has a stand-in is saved by now.
/// Windows 10 saves none, and Windows Security's may be out of date.
fn saved_since<'a>(settings: &'a [IconSetting], id: TrayId, exe: &str) -> Option<&'a IconSetting> {
    setting_of(settings, id, exe).filter(|s| !s.key.is_empty() && !is_windows_security(&s.exe))
}

/// The message an icon's app takes its clicks as, given which messages
/// Windows lets through to it: the icon's own is the only one opened.
pub fn click_message(lets_in: &mut dyn FnMut(u32) -> bool) -> Option<u32> {
    let mut open = (WM_USER..FIRST_REGISTERED).filter(|&m| lets_in(m));
    let first = open.next()?;
    open.next().is_none().then_some(first)
}

/// Whose icons are looked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Whose {
    Everyone,
    /// Only Explorer's own (Bluetooth's), which it never tells us about.
    Explorer,
}

/// Maximum decode retries for the same failing saved PNG bytes.
const MAX_PNG_RETRIES: u8 = 3;

/// The last saved registry look seen for an adopted icon.
struct AdoptedLook {
    key: String,
    png: Option<(usize, u64)>,
    failed_png: Option<((usize, u64), u8)>,
    tip: String,
}

/// Length and 64-bit FNV-1a hash of saved PNG bytes.
fn png_stamp(png: Option<&[u8]>) -> Option<(usize, u64)> {
    let bytes = png?;
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    Some((bytes.len(), hash))
}

/// Whether `next_png` should be decoded given the last decoded and failed stamps.
fn should_decode_png(prev_png: Option<(usize, u64)>, failed_png: Option<((usize, u64), u8)>, next_png: Option<(usize, u64)>) -> bool {
    let Some(stamp) = next_png else { return false };
    if prev_png == Some(stamp) {
        return false;
    }
    !matches!(failed_png, Some((failed_stamp, tries)) if failed_stamp == stamp && tries >= MAX_PNG_RETRIES)
}

/// Whether the saved picture or tip changed; a missing/unreadable picture or
/// tooltip (`None`) never replaces a known one.
fn look_changed(
    prev_png: Option<(usize, u64)>,
    failed_png: Option<((usize, u64), u8)>,
    prev_tip: &str,
    next_png: Option<(usize, u64)>,
    next_tip: Option<&str>,
) -> (bool, bool) {
    let png_changed = should_decode_png(prev_png, failed_png, next_png);
    let tip_changed = matches!(next_tip, Some(t) if t != prev_tip);
    (png_changed, tip_changed)
}

/// Records the outcome of decoding saved PNG bytes for `stamp`.
fn record_png_outcome(look: &mut AdoptedLook, stamp: (usize, u64), decoded: bool) {
    if decoded {
        look.png = Some(stamp);
        look.failed_png = None;
    } else {
        let tries = match look.failed_png {
            Some((prev, n)) if prev == stamp => n.saturating_add(1).min(MAX_PNG_RETRIES),
            _ => 1,
        };
        look.failed_png = Some((stamp, tries));
    }
}

/// Looks for icons only Explorer holds, again and again: what is slow to
/// read and seldom changes is kept from one look to the next.
#[derive(Default)]
pub struct Finder {
    settings: Vec<IconSetting>,
    /// They were read since `guid_exes` was last asked.
    settings_new: bool,
    /// What `settings::known_stamp` said when they were read.
    stamp: Option<(u32, u64)>,
    /// The programs of the processes that have windows.
    names: HashMap<u32, String>,
    /// Registry looks of adopted icons, to pick up updated `IconSnapshot`s.
    adopted_looks: HashMap<TrayId, AdoptedLook>,
}

impl Finder {
    /// Every icon Explorer holds that isn't among `known`. Runs on a thread
    /// of its own (it waits for Explorer, and sets up COM for the pictures).
    /// Once `stop` says so it gives up: the app waits for it to end.
    pub fn missing(&mut self, explorer: HWND, known: &[TrayId], whose: Whose, stop: &dyn Fn() -> bool) -> Vec<Icon> {
        self.read_settings(whose);
        let shell = pid_of(explorer);
        // Programs may have ended since, and their numbers gone to others.
        let mut windows = self.windows(whose == Whose::Everyone);
        if whose == Whose::Explorer {
            windows.retain(|w| w.pid == shell);
        }
        let mut found: Vec<(&IconSetting, &Owner, u32)> = Vec::new();
        let mut found_guid: Vec<(&IconSetting, u128)> = Vec::new();
        for s in &self.settings {
            if stop() {
                return Vec::new();
            }
            match ask_by(s) {
                Some(AskBy::Guid(guid)) => {
                    let id = TrayId::Guid(guid);
                    if (whose == Whose::Everyone || is_explorer_exe(&s.exe))
                        && windows_sign(id).is_none()
                        && !known.contains(&id)
                        && !found_guid.iter().any(|(_, g)| *g == guid)
                        && still_holds_guid(explorer, guid) == Some(true)
                    {
                        found_guid.push((s, guid));
                    }
                }
                Some(AskBy::Number(uid)) => {
                    for w in candidates(s, &windows) {
                        let seen = known.contains(&TrayId::Window(w.hwnd, uid)) || found.iter().any(|(_, o, u)| (o.hwnd, *u) == (w.hwnd, uid));
                        if !seen && !stop() && holds(explorer, w.hwnd, uid) {
                            found.push((s, w, uid));
                        }
                    }
                }
                None => {}
            }
        }
        if stop() || (found.is_empty() && found_guid.is_empty()) {
            return Vec::new();
        }
        let com = unsafe { CoInitializeEx(None, COINIT_MULTITHREADED) };
        let mut icons: Vec<Icon> = Vec::with_capacity(found.len() + found_guid.len());
        for (s, w, uid) in found {
            if stop() {
                break;
            }
            let (icon, look) = held_icon(s, w, uid, stop);
            self.adopted_looks.extend(look.map(|l| (icon.id, l)));
            icons.push(icon);
        }
        for (s, guid) in found_guid {
            if stop() {
                break;
            }
            let (icon, look) = held_guid_icon(s, guid, stop);
            self.adopted_looks.extend(look.map(|l| (icon.id, l)));
            icons.push(icon);
        }
        if com.is_ok() {
            unsafe { CoUninitialize() };
        }
        icons
    }

    /// Re-reads saved `IconSnapshot` and `InitialTooltip` values for the icons
    /// (and their programs) that have not received a live `NIM_ICON` yet. One
    /// Windows had nothing of before is looked up again each time.
    pub fn refresh(&mut self, waiting: &[(TrayId, String)], stop: &dyn Fn() -> bool) -> Vec<(TrayId, Option<Arc<OwnedIcon>>, Option<String>)> {
        self.refresh_from(waiting, stop, settings::read_look)
    }

    fn refresh_from(
        &mut self,
        waiting: &[(TrayId, String)],
        stop: &dyn Fn() -> bool,
        read: impl Fn(&str) -> (Option<String>, Option<Vec<u8>>),
    ) -> Vec<(TrayId, Option<Arc<OwnedIcon>>, Option<String>)> {
        self.adopted_looks.retain(|id, _| waiting.iter().any(|(w, _)| w == id));
        for (id, exe) in waiting {
            if let Some(s) = saved_since(&self.settings, *id, exe) {
                match self.adopted_looks.get_mut(id) {
                    Some(look) if look.key != s.key => {
                        // Windows recreated this icon under another settings key.
                        look.key = s.key.clone();
                        look.png = None;
                        look.failed_png = None;
                    }
                    None => {
                        self.adopted_looks.insert(*id, AdoptedLook { key: s.key.clone(), png: None, failed_png: None, tip: String::new() });
                    }
                    Some(_) => {}
                }
            }
        }
        if self.adopted_looks.is_empty() {
            return Vec::new();
        }
        struct PendingRefresh {
            id: TrayId,
            png: Option<Vec<u8>>,
            stamp: Option<(usize, u64)>,
            tip: Option<String>,
        }
        let mut pending: Vec<PendingRefresh> = Vec::new();
        let mut needs_com = false;
        for (&id, look) in &self.adopted_looks {
            if stop() {
                return Vec::new();
            }
            let (tip, png) = read(&look.key);
            let next_stamp = png_stamp(png.as_deref());
            let (png_changed, tip_changed) = look_changed(look.png, look.failed_png, &look.tip, next_stamp, tip.as_deref());
            if !png_changed && !tip_changed {
                continue;
            }
            if png_changed {
                needs_com = true;
            }
            pending.push(PendingRefresh {
                id,
                png: png_changed.then_some(png).flatten(),
                stamp: png_changed.then_some(next_stamp).flatten(),
                tip: tip_changed.then_some(tip).flatten(),
            });
        }
        if pending.is_empty() {
            return Vec::new();
        }
        let com = needs_com.then(|| unsafe { CoInitializeEx(None, COINIT_MULTITHREADED) });
        let mut updates = Vec::new();
        for p in pending {
            if stop() {
                break;
            }
            let icon = p.png.as_deref().and_then(icon_from_png);
            if let Some(look) = self.adopted_looks.get_mut(&p.id) {
                if let Some(stamp) = p.stamp {
                    record_png_outcome(look, stamp, icon.is_some());
                }
                if let Some(ref tip) = p.tip {
                    look.tip.clone_from(tip);
                }
            }
            if icon.is_some() || p.tip.is_some() {
                updates.push((p.id, icon, p.tip));
            }
        }
        if matches!(com, Some(hr) if hr.is_ok()) {
            unsafe { CoUninitialize() };
        }
        updates
    }

    /// Pictures for `blank` icons: the one Windows keeps, from the settings the
    /// last look read, or else their program's. Whether it is only the latter:
    /// Windows may still save one, which `refresh` then finds, even for an icon
    /// its settings don't have yet.
    pub fn pictures(&mut self, blank: &[Icon], stop: &dyn Fn() -> bool) -> Vec<(TrayId, Arc<OwnedIcon>, bool)> {
        if blank.is_empty() {
            return Vec::new();
        }
        let com = unsafe { CoInitializeEx(None, COINIT_MULTITHREADED) };
        let mut found = Vec::with_capacity(blank.len());
        for i in blank {
            if stop() {
                break;
            }
            let (pic, look) = match setting_of(&self.settings, i.id, &i.exe) {
                Some(s) => {
                    let (_, pic, look) = saved_look(s, stop);
                    (pic, look)
                }
                None => (fallback_icon(&i.exe, stop), None),
            };
            let Some(pic) = pic else { continue };
            let stands_in = look.as_ref().is_none_or(|l| l.png.is_none());
            found.push((i.id, pic, stands_in));
            self.adopted_looks.extend(look.filter(|_| stands_in).map(|l| (i.id, l)));
        }
        if com.is_ok() {
            unsafe { CoUninitialize() };
        }
        found
    }

    /// Windows' settings, when an icon was added to them. A look for
    /// everyone reads them anyway: a new one may not have been whole yet.
    fn read_settings(&mut self, whose: Whose) {
        let stamp = settings::known_stamp();
        if whose == Whose::Everyone || stamp.is_none() || stamp != self.stamp {
            self.settings = settings::known_icons();
            self.settings_new = true;
            self.stamp = stamp;
        }
    }

    /// The programs of the icons known by GUID, once after each time Windows'
    /// settings were read. Of several with one GUID the first counts, as in
    /// `setting_of`.
    pub fn guid_exes(&mut self) -> Option<HashMap<u128, String>> {
        std::mem::take(&mut self.settings_new).then(|| self.settings.iter().rev().filter_map(|s| Some((s.guid?, s.exe.clone()))).collect())
    }

    /// Every top-level and message-only window, with its program's file name
    /// (admin apps' paths can't be read, their names can). Without
    /// `refresh_names` a process number given to another program since the last
    /// look still has the old name.
    fn windows(&mut self, refresh_names: bool) -> Vec<Owner> {
        let found = window_pids();
        if refresh_names || found.iter().any(|(_, pid)| !self.names.contains_key(pid)) {
            self.names = sys::ProcReader::default().read().into_iter().map(|p| (p.id.pid, p.image)).collect();
        }
        // A process that has gone gives its number back: forgotten here.
        self.names.retain(|pid, _| found.iter().any(|(_, p)| p == pid));
        found.into_iter().filter_map(|(hwnd, pid)| Some(Owner { hwnd, pid, image: self.names.get(&pid)?.clone() })).collect()
    }
}

/// The processes of these icons' apps, each known by its window, or else (one
/// taken by its GUID has none yet) by its program's file name.
fn processes_of(owners: &[(u32, String)], pid_of: impl Fn(u32) -> u32, running: &[(u32, String)]) -> Vec<u32> {
    let file = |p: &str| p.rsplit(['\\', '/']).next().unwrap_or_default().to_ascii_lowercase();
    let named = |exe: &str| {
        let name = file(exe);
        running.iter().filter(move |(_, image)| !name.is_empty() && file(image) == name).map(|(pid, _)| *pid).collect::<Vec<u32>>()
    };
    owners.iter().flat_map(|(h, exe)| if *h != 0 { vec![pid_of(*h)] } else { named(exe) }).collect()
}

/// Asks the apps of these icons (window, program) to add them again, as Windows
/// does after Explorer restarts. The window that listens is often another one of
/// the same app, so all its windows are asked, the message-only ones too:
/// Windows' own broadcast never reaches those (#332).
pub fn ask_again(owners: &[(u32, String)], stop: &dyn Fn() -> bool) {
    // Explorer is what would have restarted: it isn't asked.
    let shell = pid_of(unsafe { GetShellWindow() });
    let running: Vec<(u32, String)> = if owners.iter().any(|(h, _)| *h == 0) {
        sys::ProcReader::default().read().into_iter().map(|p| (p.id.pid, p.image)).collect()
    } else {
        Vec::new()
    };
    let mut pids = processes_of(owners, |h| pid_of(HWND(wide_handle(h) as *mut _)), &running);
    pids.retain(|&p| p != 0 && p != shell);
    if pids.is_empty() {
        return;
    }
    say_created(window_pids().into_iter().filter(|(_, pid)| pids.contains(pid)), stop);
}

/// Tells every message-only window that there is a new taskbar: an app that
/// listens with one only never hears Windows' own broadcast (#529, #540).
pub fn broadcast_message_windows(stop: &dyn Fn() -> bool) {
    if stop() {
        return;
    }
    let (me, shell) = (std::process::id(), pid_of(unsafe { GetShellWindow() }));
    say_created(with_pids(message_windows()).into_iter().filter(|&(_, pid)| pid != me && pid != shell), stop);
}

/// Posts "TaskbarCreated" to these windows, until `stop` says so.
fn say_created(windows: impl Iterator<Item = (u32, u32)>, stop: &dyn Fn() -> bool) {
    let created = unsafe { RegisterWindowMessageW(w!("TaskbarCreated")) };
    for (h, _) in windows.take_while(|_| !stop()) {
        // Refused by most administrator apps.
        let _ = unsafe { PostMessageW(Some(HWND(wide_handle(h) as *mut _)), created, WPARAM(0), LPARAM(0)) };
    }
}

/// Whether the program is Explorer, whose icons are Windows' own.
fn is_explorer_exe(exe: &str) -> bool {
    exe.rsplit(['\\', '/']).next().is_some_and(|f| f.eq_ignore_ascii_case("explorer.exe"))
}

/// Whether the program is Windows Security's, whose icon is a status.
fn is_windows_security(exe: &str) -> bool {
    exe.rsplit(['\\', '/']).next().is_some_and(|f| f.eq_ignore_ascii_case("SecurityHealthSystray.exe"))
}

/// The tip and picture Windows saved of an icon, and what to compare later ones
/// with. They can be old: for Windows Security that would be a false warning, or
/// a false all-clear, so it gets a plain shield until it says how things are.
/// Without a saved picture the program's own is better than an empty slot. Once
/// `stop` says so no picture is made any more: the icon isn't used then.
fn saved_look(s: &IconSetting, stop: &dyn Fn() -> bool) -> (String, Option<Arc<OwnedIcon>>, Option<AdoptedLook>) {
    if is_windows_security(&s.exe) {
        return (String::new(), plain_shield(), None);
    }
    if s.key.is_empty() {
        // From `IconStreams`: there is nothing to read again later.
        return (s.tip.clone(), fallback_icon(&s.exe, stop), None);
    }
    let (tip, png) = read_look(&s.key);
    let tip = tip.unwrap_or_default();
    let stamp = png_stamp(png.as_deref());
    let pic = png.filter(|_| !stop()).and_then(|b| icon_from_png(&b));
    let mut look = AdoptedLook { key: s.key.clone(), png: None, failed_png: None, tip: tip.clone() };
    if let Some(st) = stamp {
        record_png_outcome(&mut look, st, pic.is_some());
    }
    (tip, pic.or_else(|| fallback_icon(&s.exe, stop)), Some(look))
}

/// A picture for an icon of program `exe` that Windows has none of. Explorer's
/// own icons (Bluetooth's) aren't folders, so they don't get its picture.
fn fallback_icon(exe: &str, stop: &dyn Fn() -> bool) -> Option<Arc<OwnedIcon>> {
    if stop() {
        return None;
    }
    if is_windows_security(exe) {
        return plain_shield();
    }
    let own = if exe.is_empty() || is_explorer_exe(exe) { None } else { program_icon(exe) };
    own.or_else(|| stock_icon(IDI_APPLICATION))
}

/// The program's first icon, read from its file: the shell would keep each one
/// it is asked for in this process.
fn program_icon(exe: &str) -> Option<Arc<OwnedIcon>> {
    let (mut large, mut small) = (HICON::default(), HICON::default());
    unsafe { ExtractIconExW(&HSTRING::from(exe), 0, Some(&mut large), Some(&mut small), 1) };
    // Both are owned at once, so the one that isn't used is destroyed too.
    let [small, large] = [small, large].map(|h| (!h.is_invalid()).then(|| OwnedIcon::new(h)));
    small.or(large).map(Arc::new)
}

fn plain_shield() -> Option<Arc<OwnedIcon>> {
    stock_icon(IDI_SHIELD)
}

/// One of Windows' own pictures. Loaded straight from User32 rather than the
/// shell: needs no COM and never caches 256 px copies in this process.
fn stock_icon(which: PCWSTR) -> Option<Arc<OwnedIcon>> {
    // The loaded one is shared and not ours to destroy, so a copy is taken.
    let copy = unsafe { LoadIconW(None, which).and_then(|shared| CopyIcon(shared)) };
    copy.map_err(|e| log::debug(&format!("tray: Windows' own picture failed: {e}"))).ok().filter(|h| !h.is_invalid()).map(|h| Arc::new(OwnedIcon::new(h)))
}

fn held_icon(s: &IconSetting, w: &Owner, uid: u32, stop: &dyn Fn() -> bool) -> (Icon, Option<AdoptedLook>) {
    let (tip, pic, look) = saved_look(s, stop);
    let hwnd = HWND(wide_handle(w.hwnd) as *mut _);
    // Any message reaches an ordinary app, so only an admin app's can be told.
    let callback = if w.pid == std::process::id() {
        Some(WM_APP_TRAY)
    } else if sys::needs_admin(w.pid) {
        // A pointer passing over the icon: what Windows itself sends.
        click_message(&mut |m| unsafe { PostMessageW(Some(hwnd), m, WPARAM(uid as usize), LPARAM(WM_MOUSEMOVE as isize)) }.is_ok())
    } else {
        None
    };
    let icon = Icon {
        id: TrayId::Window(w.hwnd, uid),
        hwnd: w.hwnd,
        uid,
        callback: callback.unwrap_or(0),
        icon: pic,
        tip,
        hidden: false,
        // Not kept either: with this one the app gets every message it may be
        // waiting for.
        version: VERSION_3,
        exe: s.exe.clone(),
    };
    (icon, look)
}

fn icon_from_png(png: &[u8]) -> Option<Arc<OwnedIcon>> {
    let (w, h, px) = decode(png).map_err(|e| log::debug(&format!("tray: saved picture failed: {e}"))).ok()?;
    let data = icon_resource(w, h, &without_backing(w as usize, h as usize, px));
    let icon = unsafe { CreateIconFromResourceEx(&data, true, ICON_FORMAT, w as i32, h as i32, LR_DEFAULTCOLOR) }.ok()?;
    Some(Arc::new(OwnedIcon::new(icon)))
}

/// A PNG as (width, height, BGRA).
fn decode(png: &[u8]) -> Result<(u32, u32, Vec<u8>)> {
    unsafe {
        let wic: IWICImagingFactory = CoCreateInstance(&CLSID_WICImagingFactory, None, CLSCTX_INPROC_SERVER)?;
        let stream = wic.CreateStream()?;
        stream.InitializeFromMemory(png)?;
        let frame = wic.CreateDecoderFromStream(&stream, std::ptr::null(), WICDecodeMetadataCacheOnDemand)?.GetFrame(0)?;
        let conv = wic.CreateFormatConverter()?;
        conv.Initialize(&frame, &GUID_WICPixelFormat32bppBGRA, WICBitmapDitherTypeNone, None, 0.0, WICBitmapPaletteTypeMedianCut)?;
        let (mut w, mut h) = (0u32, 0u32);
        conv.GetSize(&mut w, &mut h)?;
        if w.max(h) > MAX_PICTURE {
            return Err(E_INVALIDARG.into());
        }
        let mut px = vec![0u8; (w * h * 4) as usize];
        conv.CopyPixels(std::ptr::null(), w * 4, &mut px)?;
        Ok((w, h, px))
    }
}

/// BGRA pixels in the form an icon is stored in a program: a bitmap header
/// (twice the height), the rows bottom-up, and an empty mask.
fn icon_resource(w: u32, h: u32, px: &[u8]) -> Vec<u8> {
    let header: [u32; 10] = [40, w, h * 2, 1 | (32 << 16), 0, 0, 0, 0, 0, 0];
    let mask = (w.div_ceil(32) * 4 * h) as usize;
    let mut out: Vec<u8> = header.iter().flat_map(|v| v.to_le_bytes()).collect();
    px.chunks_exact((w * 4) as usize).rev().for_each(|row| out.extend_from_slice(row));
    out.resize(out.len() + mask, 0);
    out
}

/// `px` (BGRA) without the plain grey backing Windows bakes into some saved
/// pictures: what differs from the backing stays, as strongly as it does.
/// Anything else comes back as it is.
fn without_backing(w: usize, h: usize, px: Vec<u8>) -> Vec<u8> {
    let at = |x: usize, y: usize| px.get((y * w + x) * 4..(y * w + x) * 4 + 4);
    if w == 0 || h == 0 || px.len() != w * h * 4 {
        return px;
    }
    let Some(&[b, g, r, a]) = at(0, 0) else { return px };
    let corners = [at(w - 1, 0), at(0, h - 1), at(w - 1, h - 1)];
    let grey = b.max(g).max(r) - b.min(g).min(r) <= GREY_SPREAD;
    if a != 255 || !grey || corners.iter().any(|c| *c != at(0, 0)) {
        return px;
    }
    let back = [b, g, r].map(|v| v as f32);
    px.chunks_exact(4).flat_map(|p| lifted(p, back)).collect()
}

/// One pixel lifted off `back`: the least alpha that still gives its colour.
fn lifted(p: &[u8], back: [f32; 3]) -> [u8; 4] {
    let part = |i: usize| {
        let d = p[i] as f32 - back[i];
        d.abs() / (if d > 0.0 { 255.0 - back[i] } else { back[i] }).max(1.0)
    };
    let alpha = part(0).max(part(1)).max(part(2)).min(1.0);
    if alpha == 0.0 {
        return [0; 4];
    }
    let c = |i: usize| (back[i] + (p[i] as f32 - back[i]) / alpha).round().clamp(0.0, 255.0) as u8;
    [c(0), c(1), c(2), (alpha * 255.0).round() as u8]
}

/// Whether Explorer has an icon `uid` of window `hwnd`.
fn holds(explorer: HWND, hwnd: u32, uid: u32) -> bool {
    still_holds(explorer, hwnd, uid) == Some(true)
}

fn held_guid_icon(s: &IconSetting, guid: u128, stop: &dyn Fn() -> bool) -> (Icon, Option<AdoptedLook>) {
    let (tip, pic, look) = saved_look(s, stop);
    let icon = Icon {
        id: TrayId::Guid(guid),
        hwnd: 0,
        uid: 0,
        callback: 0,
        icon: pic,
        tip,
        hidden: false,
        version: VERSION_3,
        exe: s.exe.clone(),
    };
    (icon, look)
}

/// The same; None when Explorer didn't answer.
pub fn still_holds(explorer: HWND, hwnd: u32, uid: u32) -> Option<bool> {
    let q = icon_query(QUERY_SIZE, hwnd, uid);
    let cds = COPYDATASTRUCT { dwData: DATA_ICON_RECT, cbData: q.len() as u32, lpData: q.as_ptr() as *mut _ };
    let mut answer = 0usize;
    let (wp, lp) = (WPARAM(wide_handle(hwnd) as usize), LPARAM(&cds as *const COPYDATASTRUCT as isize));
    let sent = unsafe { SendMessageTimeoutW(explorer, WM_COPYDATA, wp, lp, SMTO_ABORTIFHUNG, ASK_MS, Some(&mut answer)) };
    (sent.0 != 0).then_some(answer != 0)
}

/// Whether Explorer still holds a GUID-identified icon; None when it didn't answer.
pub fn still_holds_guid(explorer: HWND, guid: u128) -> Option<bool> {
    let q = icon_query_guid(QUERY_SIZE, guid);
    let cds = COPYDATASTRUCT { dwData: DATA_ICON_RECT, cbData: q.len() as u32, lpData: q.as_ptr() as *mut _ };
    let mut answer = 0usize;
    let (wp, lp) = (WPARAM(0), LPARAM(&cds as *const COPYDATASTRUCT as isize));
    let sent = unsafe { SendMessageTimeoutW(explorer, WM_COPYDATA, wp, lp, SMTO_ABORTIFHUNG, ASK_MS, Some(&mut answer)) };
    (sent.0 != 0).then_some(answer != 0)
}

/// The process of a window, 0 when it is gone.
fn pid_of(h: HWND) -> u32 {
    let mut pid = 0u32;
    unsafe { GetWindowThreadProcessId(h, Some(&mut pid)) };
    pid
}

/// Every top-level and message-only window, and its process.
fn window_pids() -> Vec<(u32, u32)> {
    unsafe extern "system" fn each(hwnd: HWND, lp: LPARAM) -> BOOL {
        // SAFETY: lp is the &mut Vec passed below, alive for the call.
        let out = unsafe { &mut *(lp.0 as *mut Vec<HWND>) };
        out.push(hwnd);
        BOOL(1)
    }
    // Windows makes the list first: going from one window to the next ends
    // early when the one it stands at closes or moves.
    let mut all: Vec<HWND> = Vec::new();
    unsafe {
        let _ = EnumWindows(Some(each), LPARAM(&mut all as *mut Vec<HWND> as isize));
    }
    all.append(&mut message_windows());
    with_pids(all)
}

/// Every message-only window; `EnumWindows` leaves them out.
fn message_windows() -> Vec<HWND> {
    let (mut out, mut after) = (Vec::new(), None);
    while let Ok(h) = unsafe { FindWindowExW(Some(HWND_MESSAGE), after, None, None) } {
        out.push(h);
        after = Some(h);
    }
    out
}

/// These windows with their processes, without those gone meanwhile.
fn with_pids(windows: Vec<HWND>) -> Vec<(u32, u32)> {
    windows.into_iter().map(|h| (h.0 as isize as u32, pid_of(h))).filter(|(_, pid)| *pid != 0).collect()
}

#[cfg(test)]
mod tests {
    use super::super::parse::{NIF_TIP, NIM_MODIFY, TrayMsg};
    use super::super::store::TrayStore;
    use super::*;

    fn owner(hwnd: u32, image: &str) -> Owner {
        Owner { hwnd, pid: 1, image: image.into() }
    }

    fn setting(uid: Option<u32>, exe: &str) -> IconSetting {
        IconSetting { key: String::new(), guid: None, uid, exe: exe.into(), promoted: false, tip: String::new() }
    }

    #[test]
    fn explorer_is_asked_about_an_icon_by_its_guid_before_its_number() {
        let both = IconSetting { guid: Some(7), ..setting(Some(1), r"C:\Apps\chat.exe") };
        assert_eq!(ask_by(&both), Some(AskBy::Guid(7)));
        assert_eq!(ask_by(&setting(Some(1), r"C:\Tools\fan.exe")), Some(AskBy::Number(1)));
        assert_eq!(ask_by(&setting(None, r"C:\Tools\fan.exe")), None);
    }

    #[test]
    fn an_icon_known_from_windows_10_has_its_tip_and_a_stand_in_picture() {
        let s = IconSetting { tip: "Fan: 40%".into(), ..setting(Some(1), r"C:\No such folder\fan.exe") };
        let (tip, icon, look) = saved_look(&s, &|| false);
        assert_eq!(tip, "Fan: 40%");
        assert!(icon.is_some(), "Windows' plain one, as the program has none");
        assert!(look.is_none(), "nothing is saved that could be read again");
    }

    #[test]
    fn only_explorer_itself_counts_as_explorer() {
        assert!(is_explorer_exe(r"C:\Windows\Explorer.EXE") && is_explorer_exe("explorer.exe"));
        assert!(!is_explorer_exe(r"C:\Apps\my-explorer.exe") && !is_explorer_exe(r"C:\explorer.exe\a.exe") && !is_explorer_exe(""));
    }

    fn blank_icon(exe: &str) -> Icon {
        Icon { id: TrayId::Window(1, 1), hwnd: 1, uid: 1, callback: 0, icon: None, tip: String::new(), hidden: false, version: 0, exe: exe.into() }
    }

    #[test]
    fn a_blank_icon_windows_knows_nothing_of_gets_a_picture_until_it_saves_one() {
        let exe = r"C:\No such folder\chat.exe";
        let mut store: TrayStore<Arc<OwnedIcon>> = TrayStore::default();
        // An app we only know from a change, which brought its tip alone.
        let change = TrayMsg { op: NIM_MODIFY, flags: NIF_TIP, hwnd: 1, uid: 1, tip: "live".into(), ..TrayMsg::default() };
        assert!(store.take_missed(&change, None, exe));
        let id = TrayId::Window(1, 1);
        let mut finder = Finder::default();
        let found = finder.pictures(&store.blank(), &|| false);
        assert_eq!(found.iter().map(|(i, _, stands_in)| (*i, *stands_in)).collect::<Vec<_>>(), [(id, true)]);
        for (id, pic, _) in found {
            assert!(store.fill(id, pic));
            store.expect_saved(id);
        }
        let stand_in = store.icons()[0].icon.as_ref().map(|i| i.id());
        let waiting = [(id, exe.to_string())];
        assert_eq!(store.snapshot_backed(), [id]);
        assert!(store.blank().is_empty(), "its program is not read again");
        let png = include_bytes!("../../../package/content/Assets/logo44.png");
        let saved = |_: &str| (Some("saved".to_string()), Some(png.to_vec()));
        assert!(finder.refresh_from(&waiting, &|| false, saved).is_empty(), "nothing is saved yet");
        // Windows adds it to its settings, and only later its picture.
        finder.settings = vec![IconSetting { key: "1".into(), ..setting(Some(1), exe) }];
        assert!(finder.refresh_from(&waiting, &|| false, |_| (None, None)).is_empty());
        let updates = finder.refresh_from(&waiting, &|| false, saved);
        assert_eq!(updates.len(), 1);
        for (id, icon, tip) in updates {
            assert!(icon.is_some() && store.refresh_adopted(id, icon, tip));
        }
        assert_ne!(store.icons()[0].icon.as_ref().map(|i| i.id()), stand_in);
        assert_eq!(store.icons()[0].tip, "live", "its tip came from its app");
        assert!(finder.refresh_from(&waiting, &|| false, saved).is_empty(), "the same again is not drawn again");
    }

    #[test]
    fn nothing_more_is_read_once_told_to_stop() {
        let mut finder = Finder { settings: vec![IconSetting { key: "1".into(), ..setting(Some(1), "a.exe") }], ..Finder::default() };
        assert!(finder.pictures(&[blank_icon("b.exe")], &|| true).is_empty());
        let waiting = [(TrayId::Window(1, 1), "a.exe".to_string())];
        assert!(finder.refresh_from(&waiting, &|| true, |_| panic!("read after the stop")).is_empty());
        assert!(fallback_icon("", &|| true).is_none());
    }

    #[test]
    fn the_programs_of_guid_icons_are_told_once_after_each_reading() {
        let chat = |exe| IconSetting { guid: Some(7), ..setting(None, exe) };
        let mut finder = Finder { settings: vec![chat("new.exe"), chat("old.exe"), setting(Some(1), "fan.exe")], settings_new: true, ..Finder::default() };
        assert_eq!(finder.guid_exes(), Some(HashMap::from([(7, "new.exe".to_string())])));
        assert_eq!(finder.guid_exes(), None);
    }

    #[test]
    fn an_icon_belongs_to_a_window_of_its_program() {
        let wins = [owner(1, "Fan.EXE"), owner(2, "otherfan.exe"), owner(3, "fan.exe"), owner(4, "")];
        let hwnds = |s: &IconSetting| candidates(s, &wins).iter().map(|w| w.hwnd).collect::<Vec<_>>();
        assert_eq!(hwnds(&setting(Some(1), r"C:\Tools\fan.exe")), vec![1, 3]);
        assert!(hwnds(&setting(None, r"C:\Tools\fan.exe")).is_empty());
        assert!(hwnds(&setting(Some(1), "")).is_empty());
    }

    #[test]
    fn a_blank_icons_picture_is_looked_up_by_its_guid_or_its_program_and_number() {
        let chat = IconSetting { guid: Some(7), ..setting(None, r"C:\Apps\chat.exe") };
        let all = [setting(Some(1), r"C:\Tools\fan.exe"), setting(Some(2), r"C:\Tools\fan.exe"), chat];
        let at = |id, exe| setting_of(&all, id, exe).and_then(|s| all.iter().position(|a| a == s));
        assert_eq!(at(TrayId::Guid(7), ""), Some(2));
        assert_eq!(at(TrayId::Window(99, 2), r"c:\tools\FAN.exe"), Some(1));
        assert_eq!(at(TrayId::Window(99, 3), r"C:\Tools\fan.exe"), None, "not another icon's");
        assert_eq!(at(TrayId::Guid(8), r"C:\Apps\chat.exe"), None);
    }

    #[test]
    fn an_icon_without_a_window_is_asked_about_by_its_program() {
        let running = [(5, "Chat.exe".to_string()), (6, "other.exe".into()), (7, "chat.exe".into())];
        let owners = [(1, r"C:\Tools\fan.exe".to_string()), (0, r"C:\Apps\chat.exe".into()), (0, String::new())];
        assert_eq!(processes_of(&owners, |h| h + 100, &running), [101, 5, 7]);
    }

    #[test]
    fn windows_security_never_shows_a_saved_status() {
        let s = setting(None, r"C:\Windows\System32\SecurityHealthSystray.exe");
        let (tip, icon, look) = saved_look(&s, &|| false);
        assert!(tip.is_empty() && icon.is_some(), "a plain shield, though nothing was saved");
        assert!(look.is_none(), "nor does a later look at what is saved bring one");
        let saved = [IconSetting { key: "1".into(), guid: Some(7), ..s }];
        assert!(saved_since(&saved, TrayId::Guid(7), "").is_none());
        assert!(!is_windows_security(r"C:\Apps\chat.exe"));
    }

    #[test]
    fn a_picture_is_stored_bottom_up_with_a_mask() {
        let r = icon_resource(1, 2, &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!((r.len(), r[0], r[4], r[8], r[12], r[14]), (40 + 8 + 8, 40, 1, 4, 1, 32));
        assert_eq!(r[40..48], [5, 6, 7, 8, 1, 2, 3, 4]);
    }

    #[test]
    fn a_saved_pictures_grey_backing_is_removed() {
        let grey = [30u8, 30, 29, 255];
        let mut px = grey.repeat(9);
        px[16..20].copy_from_slice(&[0, 255, 0, 255]);
        let out = without_backing(3, 3, px);
        assert_eq!(out[0..4], [0, 0, 0, 0]);
        assert_eq!(out[16..20], [0, 255, 0, 255]);
        // Clear corners, or a coloured tile: the picture is its own.
        let mut clear = grey.repeat(9);
        clear[3] = 0;
        assert_eq!(without_backing(3, 3, clear.clone()), clear);
        let tile = [200u8, 80, 20, 255].repeat(9);
        assert_eq!(without_backing(3, 3, tile.clone()), tile);
    }

    #[test]
    fn the_one_message_let_in_is_the_icons() {
        assert_eq!(click_message(&mut |m| m == 0xB00), Some(0xB00));
        assert_eq!(click_message(&mut |_| false), None);
        // An app that takes anything: none can be told apart, and it isn't
        // flooded with guesses.
        let mut sent = 0;
        assert_eq!(click_message(&mut |_| { sent += 1; true }), None);
        assert_eq!(sent, 2);
    }

    #[test]
    fn a_changed_saved_picture_or_tip_is_noticed_and_an_unchanged_one_is_not() {
        let a = png_stamp(Some(b"gray"));
        let b = png_stamp(Some(b"color"));
        assert_eq!(look_changed(a, None, "offline", a, Some("offline")), (false, false));
        assert_eq!(look_changed(None, None, "offline", b, Some("offline")), (true, false));
        assert_eq!(look_changed(a, None, "offline", b, Some("offline")), (true, false));
        assert_eq!(look_changed(a, None, "offline", None, Some("offline")), (false, false), "a missing snapshot never blanks an icon");
        assert_eq!(look_changed(a, None, "offline", a, Some("online")), (false, true));
        assert_eq!(look_changed(a, None, "offline", a, None), (false, false), "an unreadable tooltip preserves the previous one");
        assert_eq!(look_changed(a, None, "offline", a, Some("")), (false, true), "an explicitly empty tooltip applies");
    }

    #[test]
    fn a_failed_saved_picture_retries_until_the_cap_then_accepts_new_bytes() {
        let old = png_stamp(Some(b"old")).unwrap();
        let bad = png_stamp(Some(b"bad")).unwrap();
        let fresh = png_stamp(Some(b"fresh")).unwrap();
        let mut look = AdoptedLook { key: String::new(), png: Some(old), failed_png: None, tip: String::new() };
        for expected in 1..=MAX_PNG_RETRIES {
            assert!(should_decode_png(look.png, look.failed_png, Some(bad)));
            record_png_outcome(&mut look, bad, false);
            assert_eq!(look.png, Some(old));
            assert_eq!(look.failed_png, Some((bad, expected)));
        }
        assert!(!should_decode_png(look.png, look.failed_png, Some(bad)), "stops retrying after MAX_PNG_RETRIES");
        assert!(should_decode_png(look.png, look.failed_png, Some(fresh)), "new bytes are tried immediately");
        record_png_outcome(&mut look, fresh, true);
        assert_eq!((look.png, look.failed_png), (Some(fresh), None));
    }

    #[test]
    fn a_recreated_settings_key_replaces_the_stale_one() {
        let id = TrayId::Guid(7);
        let mut finder = Finder::default();
        finder.adopted_looks.insert(id, AdoptedLook { key: "old-key".into(), png: png_stamp(Some(b"old")), failed_png: None, tip: "old".into() });
        finder.settings = vec![IconSetting { key: "new-key".into(), guid: Some(7), uid: None, exe: r"C:\Apps\chat.exe".into(), promoted: false, tip: String::new() }];
        let updates = finder.refresh_from(&[(id, r"C:\Apps\chat.exe".into())], &|| false, |k| {
            assert_eq!(k, "new-key");
            (Some("fresh".into()), None)
        });
        assert_eq!(updates.len(), 1);
        assert_eq!(updates[0].2.as_deref(), Some("fresh"));
        assert_eq!(finder.adopted_looks[&id].key, "new-key");
    }

    /// Live check (run with --ignored): with the tray just started, what
    /// Explorer holds and we don't is found. Counts only.
    #[test]
    #[ignore]
    fn live_held_icons_are_found() {
        let explorer = crate::taskbar::explorer::explorer_main_tray().expect("taskbar");
        let icons = Finder::default().missing(explorer, &[], Whose::Everyone, &|| false);
        let n = |f: &dyn Fn(&Icon) -> bool| icons.iter().filter(|i| f(i)).count();
        println!("held {}, with picture {}, with tip {}, clickable {}", icons.len(), n(&|i| i.icon.is_some()), n(&|i| !i.tip.is_empty()), n(&|i| i.callback != 0));
        assert!(!icons.is_empty());
        assert!(icons.iter().all(|i| i.icon.is_some()));
    }

    /// Live check (run with --ignored): what each look costs, and that one
    /// with kept names finds the same windows as a fresh one. Counts only.
    #[test]
    #[ignore]
    fn live_a_look_costs_little() {
        let explorer = crate::taskbar::explorer::explorer_main_tray().expect("taskbar");
        let mut finder = Finder::default();
        for whose in [Whose::Everyone, Whose::Everyone, Whose::Explorer, Whose::Explorer] {
            let at = std::time::Instant::now();
            let n = finder.missing(explorer, &[], whose, &|| false).len();
            println!("{whose:?}: {n} held, {:?}", at.elapsed());
        }
        let pids = |mut f: Finder| f.windows(false).into_iter().map(|w| (w.pid, w.image)).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(pids(finder), pids(Finder::default()));
    }

    /// Live check (run with --ignored): how many of Explorer's own icons
    /// (Bluetooth's among them) it holds now. Counts only.
    #[test]
    #[ignore]
    fn live_explorers_own_icons_held() {
        let explorer = crate::taskbar::explorer::explorer_main_tray().expect("taskbar");
        let settings = super::super::settings::read_settings().unwrap_or_default();
        let own: Vec<_> = settings.iter().filter(|s| s.exe.to_ascii_lowercase().ends_with("\\explorer.exe") && s.uid.is_some()).collect();
        let windows = Finder::default().windows(true);
        let held: usize = own.iter().map(|s| candidates(s, &windows).iter().filter(|w| s.uid.is_some_and(|u| holds(explorer, w.hwnd, u))).count()).sum();
        println!("Explorer's own icons: known {}, held now {}", own.len(), held);
    }
}
