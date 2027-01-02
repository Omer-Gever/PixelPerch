//! Which icons the person keeps on the taskbar rather than under "^":
//! Windows' own choices, from `HKCU\Control Panel\NotifyIconSettings`. Without
//! that key (Windows 10), the icons Explorer remembers are in `IconStreams`.

use std::collections::HashSet;

use windows::Win32::Foundation::{ERROR_SUCCESS, FILETIME};
use windows::Win32::System::Registry::{
    HKEY, HKEY_CURRENT_USER, KEY_READ, RRF_RT_REG_BINARY, RRF_RT_REG_DWORD, RRF_RT_REG_SZ, RegCloseKey, RegEnumKeyExW, RegGetValueW,
    RegOpenKeyExW, RegQueryInfoKeyW,
};
use windows::core::{HSTRING, PCWSTR, PWSTR, w};

use super::parse::{text_at, u32_at, u128_at};
use crate::taskbar::pins::{expand_known_folder, known_folder};

/// One icon Windows remembers.
#[derive(Clone, Debug, PartialEq)]
pub struct IconSetting {
    /// Its name under the settings key; empty for one from `IconStreams`.
    pub key: String,
    pub guid: Option<u128>,
    pub uid: Option<u32>,
    /// The app's program, known folders expanded.
    pub exe: String,
    /// Shown on the taskbar itself.
    pub promoted: bool,
    /// Its tip, from `IconStreams` only: `read_look` reads the others'.
    pub tip: String,
}

/// Every icon Windows remembers, or `None` when Windows has no
/// `NotifyIconSettings` key (Windows 10 and early Windows 11) or it can't be
/// opened.
pub fn read_settings() -> Option<Vec<IconSetting>> {
    if !crate::winver::is_11() {
        return None;
    }
    let mut root = HKEY::default();
    if unsafe { RegOpenKeyExW(HKEY_CURRENT_USER, KEY, None, KEY_READ, &mut root) } != ERROR_SUCCESS {
        return None;
    }
    let mut out = Vec::new();
    for i in 0.. {
        let mut name = [0u16; 256];
        let mut len = name.len() as u32;
        let r = unsafe { RegEnumKeyExW(root, i, Some(PWSTR(name.as_mut_ptr())), &mut len, None, None, None, None) };
        if r != ERROR_SUCCESS {
            break;
        }
        let sub = PCWSTR(name.as_ptr());
        let exe = reg_text(root, sub, w!("ExecutablePath")).unwrap_or_default();
        out.push(IconSetting {
            key: String::from_utf16_lossy(&name[..len as usize]),
            guid: reg_guid(root, sub),
            uid: reg_dword(root, sub, w!("UID")),
            exe: expand_known_folder(&exe, known_folder),
            promoted: reg_dword(root, sub, w!("IsPromoted")).is_some_and(|v| v != 0),
            tip: String::new(),
        });
    }
    unsafe {
        let _ = RegCloseKey(root);
    }
    Some(out)
}

/// The icons to look for in Explorer: Windows' settings, or without them those
/// Explorer remembers from before. Not for what is on the dock: `promoted`
/// means nothing in the latter.
pub fn known_icons() -> Vec<IconSetting> {
    read_settings().unwrap_or_else(|| {
        let stream = |name| parse_icon_stream(&reg_bytes(HKEY_CURRENT_USER, TRAY_NOTIFY, name).unwrap_or_default(), known_folder);
        once_each(stream(w!("IconStreams")).into_iter().chain(stream(w!("PastIconsStream"))))
    })
}

/// The icons in an `IconStreams` value. Explorer writes its texts in ROT13.
pub fn parse_icon_stream(bytes: &[u8], resolve: impl Fn(&str) -> Option<String>) -> Vec<IconSetting> {
    let field = |off: usize| u32_at(bytes, off).unwrap_or(0) as usize;
    // The records follow the header at once: read from anywhere else, every
    // field would be another's.
    if field(0) != STREAM_HEADER || field(STREAM_FIRST) != STREAM_HEADER {
        return Vec::new();
    }
    // The count is only believed as far as there are bytes for it.
    let records = bytes.get(STREAM_HEADER..).unwrap_or_default().chunks_exact(RECORD);
    records.take(field(STREAM_COUNT)).filter_map(|r| stream_icon(r, &resolve)).collect()
}

fn stream_icon(r: &[u8], resolve: impl Fn(&str) -> Option<String>) -> Option<IconSetting> {
    let exe = expand_known_folder(&rot13(&text_at(r, 0, RECORD_CHARS)), resolve);
    let guid = u128_at(r, RECORD_GUID).filter(|&g| g != 0);
    if exe.is_empty() && guid.is_none() {
        return None;
    }
    // An icon with a GUID is known by that alone: its number there is no use.
    let uid = if guid.is_some() { None } else { Some(u32_at(r, RECORD_UID)?) };
    Some(IconSetting { key: String::new(), guid, uid, exe, promoted: true, tip: rot13(&text_at(r, RECORD_TIP, RECORD_CHARS)) })
}

fn rot13(s: &str) -> String {
    let turn = |c: char, a: u8| ((c as u8 - a + 13) % 26 + a) as char;
    s.chars()
        .map(|c| match c {
            'a'..='z' => turn(c, b'a'),
            'A'..='Z' => turn(c, b'A'),
            _ => c,
        })
        .collect()
}

/// `icons` with each only where it came first.
fn once_each(icons: impl Iterator<Item = IconSetting>) -> Vec<IconSetting> {
    let mut seen = HashSet::new();
    let known_by = |i: &IconSetting| match i.guid {
        Some(_) => (i.guid, None, String::new()),
        None => (None, i.uid, i.exe.to_ascii_lowercase()),
    };
    icons.filter(|i| seen.insert(known_by(i))).collect()
}

/// How many icons Windows has settings for, and when one was last added or
/// taken away: cheap to ask, unlike reading them all.
pub fn stamp() -> Option<(u32, u64)> {
    if !crate::winver::is_11() {
        return None;
    }
    key_info(KEY).map(|(keys, _, at)| (keys, at))
}

/// The same for what `known_icons` reads.
pub fn known_stamp() -> Option<(u32, u64)> {
    stamp().or_else(|| key_info(TRAY_NOTIFY).map(|(_, values, at)| (values, at)))
}

/// How many keys and values a key of the user's has, and when it last changed.
fn key_info(key: PCWSTR) -> Option<(u32, u32, u64)> {
    let mut root = HKEY::default();
    if unsafe { RegOpenKeyExW(HKEY_CURRENT_USER, key, None, KEY_READ, &mut root) } != ERROR_SUCCESS {
        return None;
    }
    let (mut keys, mut values, mut at) = (0u32, 0u32, FILETIME::default());
    let r = unsafe { RegQueryInfoKeyW(root, None, None, None, Some(&mut keys), None, None, Some(&mut values), None, None, None, Some(&mut at)) };
    unsafe {
        let _ = RegCloseKey(root);
    }
    (r == ERROR_SUCCESS).then_some((keys, values, u64::from(at.dwHighDateTime) << 32 | u64::from(at.dwLowDateTime)))
}

/// An icon's tip and picture (PNG) as Windows last kept them.
pub fn read_look(key: &str) -> (Option<String>, Option<Vec<u8>>) {
    let sub = HSTRING::from(format!(r"Control Panel\NotifyIconSettings\{key}"));
    let sub = PCWSTR(sub.as_ptr());
    let tip = reg_text(HKEY_CURRENT_USER, sub, w!("InitialTooltip"));
    (tip, reg_bytes(HKEY_CURRENT_USER, sub, w!("IconSnapshot")))
}

/// Whether an icon is kept on the taskbar: the setting with its GUID, else
/// the one for its program with its id, else the program's without an id (which
/// may be another icon's, known by GUID). Without a settings key (`None`, as on
/// Windows 10), icons stay on the dock rather than hiding under "^".
pub fn is_promoted(s: Option<&[IconSetting]>, guid: Option<u128>, uid: u32, exe: &str) -> bool {
    let Some(s) = s else {
        return true;
    };
    let by_guid = guid.and_then(|g| s.iter().find(|x| x.guid == Some(g)));
    let by_exe = |id: Option<u32>| s.iter().find(|x| x.uid == id && x.exe.eq_ignore_ascii_case(exe));
    by_guid.or_else(|| by_exe(Some(uid))).or_else(|| by_exe(None)).is_some_and(|x| x.promoted)
}

/// A GUID as `{xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx}`, in the same form the
/// tray message carries it (its 16 bytes, little-endian).
pub fn guid_from_text(s: &str) -> Option<u128> {
    let hex: String = s.trim().trim_start_matches('{').trim_end_matches('}').split('-').collect();
    if hex.len() != 32 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let mut b = [0u8; 16];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16).ok()?;
    }
    // A GUID keeps its first three groups little-endian.
    b[0..4].reverse();
    b[4..6].reverse();
    b[6..8].reverse();
    Some(u128::from_le_bytes(b))
}

const KEY: PCWSTR = w!(r"Control Panel\NotifyIconSettings");
const TRAY_NOTIFY: PCWSTR = w!(r"Software\Classes\Local Settings\Software\Microsoft\Windows\CurrentVersion\TrayNotify");

/// An `IconStreams` value: a header that starts with its own size, then
/// records of one size. Not documented; read from what Explorer writes.
const STREAM_HEADER: usize = 20;
const STREAM_COUNT: usize = 12;
const STREAM_FIRST: usize = 16;
const RECORD: usize = 1640;
const RECORD_UID: usize = 520;
const RECORD_TIP: usize = 536;
const RECORD_GUID: usize = 1068;
/// The room for a program's path, and for a tip.
const RECORD_CHARS: usize = 260;

fn reg_dword(root: HKEY, sub: PCWSTR, name: PCWSTR) -> Option<u32> {
    let mut v = 0u32;
    let mut len = 4u32;
    let r = unsafe { RegGetValueW(root, sub, name, RRF_RT_REG_DWORD, None, Some((&mut v as *mut u32).cast()), Some(&mut len)) };
    (r == ERROR_SUCCESS).then_some(v)
}

pub(in crate::taskbar) fn reg_text(root: HKEY, sub: PCWSTR, name: PCWSTR) -> Option<String> {
    let mut buf = [0u16; 1024];
    let mut len = (buf.len() * 2) as u32;
    let r = unsafe { RegGetValueW(root, sub, name, RRF_RT_REG_SZ, None, Some(buf.as_mut_ptr().cast()), Some(&mut len)) };
    if r != ERROR_SUCCESS {
        return None;
    }
    let n = buf.iter().position(|&u| u == 0).unwrap_or(buf.len());
    Some(String::from_utf16_lossy(&buf[..n]))
}

fn reg_bytes(root: HKEY, sub: PCWSTR, name: PCWSTR) -> Option<Vec<u8>> {
    let mut len = 0u32;
    let r = unsafe { RegGetValueW(root, sub, name, RRF_RT_REG_BINARY, None, None, Some(&mut len)) };
    if r != ERROR_SUCCESS || len == 0 {
        return None;
    }
    let mut buf = vec![0u8; len as usize];
    let r = unsafe { RegGetValueW(root, sub, name, RRF_RT_REG_BINARY, None, Some(buf.as_mut_ptr().cast()), Some(&mut len)) };
    buf.truncate(len as usize);
    (r == ERROR_SUCCESS).then_some(buf)
}

/// `IconGuid`, stored as 16 bytes or as text.
fn reg_guid(root: HKEY, sub: PCWSTR) -> Option<u128> {
    let mut b = [0u8; 16];
    let mut len = 16u32;
    let r = unsafe { RegGetValueW(root, sub, w!("IconGuid"), RRF_RT_REG_BINARY, None, Some(b.as_mut_ptr().cast()), Some(&mut len)) };
    let guid = if r == ERROR_SUCCESS && len == 16 {
        Some(u128::from_le_bytes(b))
    } else {
        reg_text(root, sub, w!("IconGuid")).and_then(|t| guid_from_text(&t))
    };
    guid.filter(|&g| g != 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setting(guid: Option<u128>, uid: Option<u32>, exe: &str, promoted: bool) -> IconSetting {
        IconSetting { key: String::new(), guid, uid, exe: exe.into(), promoted, tip: String::new() }
    }

    /// A record as Explorer writes it, its texts already in ROT13.
    fn record(exe: &str, uid: u32, tip: &str, guid: u128) -> Vec<u8> {
        let mut r = vec![0u8; RECORD];
        for (off, text) in [(0, exe), (RECORD_TIP, tip)] {
            for (i, u) in text.encode_utf16().enumerate() {
                r[off + i * 2..off + i * 2 + 2].copy_from_slice(&u.to_le_bytes());
            }
        }
        r[RECORD_UID..RECORD_UID + 4].copy_from_slice(&uid.to_le_bytes());
        r[RECORD_GUID..RECORD_GUID + 16].copy_from_slice(&guid.to_le_bytes());
        r
    }

    fn stream(count: u32, records: &[Vec<u8>]) -> Vec<u8> {
        let header = [STREAM_HEADER as u32, 7, 1, count, STREAM_HEADER as u32];
        header.iter().flat_map(|v| v.to_le_bytes()).chain(records.concat()).collect()
    }

    #[test]
    fn rot13_turns_letters_only_and_twice_gives_the_text_back() {
        assert_eq!(rot13(r"P:\Gbbyf\sna.rkr"), r"C:\Tools\fan.exe");
        let text = "Ağ 100% (x64) – 音量";
        assert_eq!(rot13(&rot13(text)), text);
    }

    #[test]
    fn an_icon_stream_gives_programs_tips_and_how_each_icon_is_known() {
        let bytes = stream(
            4,
            &[
                record(r"P:\Gbbyf\sna.rkr", 7, "Sna: 40%", 0),
                record(r"{6Q809377-6NS0-444O-8957-N3773S02200R}\Pung\pung.rkr", 3, "", 9),
                record("", 5, "", 0),
                record("", 0, "", 8),
            ],
        );
        let icons = parse_icon_stream(&bytes, |g| (g == "{6D809377-6AF0-444B-8957-A3773F02200E}").then(|| r"C:\Program Files".to_string()));
        assert_eq!(
            icons,
            [
                IconSetting { tip: "Fan: 40%".into(), ..setting(None, Some(7), r"C:\Tools\fan.exe", true) },
                setting(Some(9), None, r"C:\Program Files\Chat\chat.exe", true),
                setting(Some(8), None, "", true),
            ],
            "one with a GUID has no number, one with neither program nor GUID is left out"
        );
    }

    #[test]
    fn a_damaged_icon_stream_gives_only_what_is_whole() {
        let read = |b: &[u8]| parse_icon_stream(b, |_| None).len();
        let two = [record(r"P:\n.rkr", 1, "", 0), record(r"P:\o.rkr", 2, "", 0)];
        assert_eq!(read(&stream(2, &two)), 2);
        assert_eq!(read(&stream(1, &two)), 1, "no more than it says");
        assert_eq!(read(&stream(u32::MAX, &two)), 2, "nor more than there is");
        let whole = stream(2, &two);
        assert_eq!(read(&whole[..whole.len() - 1]), 1);
        assert_eq!((read(&[]), read(&whole[..STREAM_HEADER]), read(&whole[..10])), (0, 0, 0));
        let with = |off: usize, v: u32| {
            let mut b = whole.clone();
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
            read(&b)
        };
        assert_eq!(with(0, 24), 0, "another header");
        assert_eq!((with(STREAM_FIRST, 4), with(STREAM_FIRST, u32::MAX)), (0, 0));
    }

    /// Written out without the names the reader uses, so that a wrong one
    /// can't agree with itself.
    #[test]
    fn an_icon_stream_is_read_from_the_places_explorer_writes_to() {
        let mut b = vec![0u8; 20 + 2 * 1640];
        let mut put = |at: usize, bytes: &[u8]| b[at..at + bytes.len()].copy_from_slice(bytes);
        let utf16 = |s: &str| s.encode_utf16().flat_map(u16::to_le_bytes).collect::<Vec<u8>>();
        put(0, &[20, 0, 0, 0]);
        put(4, &[7, 0, 0, 0]);
        put(8, &[1, 0, 1, 0]);
        put(12, &[2, 0, 0, 0]);
        put(16, &[20, 0, 0, 0]);
        // One with a number.
        put(20, &utf16(r"P:\Neüçygre\sna.rkr"));
        put(20 + 520, &[0x04, 0x03, 0x02, 0x01]);
        put(20 + 536, &utf16("Sna: 40 °P 音量"));
        // One with a GUID, {04030201-0605-0807-090A-0B0C0D0E0F10}.
        put(20 + 1640, &utf16(r"P:\Pung\pung.rkr"));
        put(20 + 1640 + 520, &[9, 0, 0, 0]);
        put(20 + 1640 + 536, &utf16("Pung"));
        put(20 + 1640 + 1068, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]);
        let icons = parse_icon_stream(&b, |_| None);
        let guid = guid_from_text("{04030201-0605-0807-090A-0B0C0D0E0F10}");
        assert_eq!(
            icons,
            [
                IconSetting { tip: "Fan: 40 °C 音量".into(), ..setting(None, Some(0x0102_0304), r"C:\Arüçlter\fan.exe", true) },
                IconSetting { tip: "Chat".into(), ..setting(guid, None, r"C:\Chat\chat.exe", true) },
            ]
        );
        assert!(guid.is_some());
        // Records said to start elsewhere, though there are bytes: none is made up.
        b[16] = 24;
        assert!(parse_icon_stream(&b, |_| None).is_empty());
    }

    #[test]
    fn an_icon_in_both_streams_counts_once_as_the_first_has_it() {
        let named = |tip: &str, i: IconSetting| IconSetting { tip: tip.into(), ..i };
        let now = [named("now", setting(None, Some(1), r"C:\A\a.exe", true)), setting(Some(9), None, r"C:\B\b.exe", true)];
        let past = [
            named("past", setting(None, Some(1), r"c:\a\A.EXE", true)),
            setting(Some(9), None, r"C:\Old\b.exe", true),
            setting(None, Some(2), r"C:\A\a.exe", true),
        ];
        let all = once_each(now.iter().chain(&past).cloned());
        assert_eq!(all, [now[0].clone(), now[1].clone(), past[2].clone()]);
    }

    #[test]
    fn an_icons_own_number_goes_before_its_programs_guid_icon() {
        let s = [setting(Some(9), None, r"C:\A\a.exe", false), setting(None, Some(1), r"C:\A\a.exe", true)];
        assert!(is_promoted(Some(&s), None, 1, r"C:\A\a.exe"));
        assert!(!is_promoted(Some(&s), None, 2, r"C:\A\a.exe"), "another number still falls back");
    }

    #[test]
    fn promoted_lookup_matches_guid_or_exe_and_uid() {
        let s = [
            setting(Some(9), None, r"C:\A\a.exe", true),
            setting(None, Some(1), r"C:\B\b.exe", true),
            setting(None, Some(2), r"C:\B\b.exe", false),
            setting(None, None, r"C:\C\c.exe", true),
        ];
        assert!(is_promoted(Some(&s), Some(9), 0, r"C:\Other\o.exe"));
        assert!(is_promoted(Some(&s), None, 1, r"c:\b\B.EXE"));
        assert!(!is_promoted(Some(&s), None, 2, r"C:\B\b.exe"));
        assert!(!is_promoted(Some(&s), None, 3, r"C:\B\b.exe"));
        assert!(is_promoted(Some(&s), None, 42, r"C:\C\c.exe"));
        assert!(!is_promoted(Some(&s), None, 1, r"C:\D\d.exe"));
    }

    #[test]
    fn missing_settings_promote_icons_by_default() {
        // Windows 10 has no NotifyIconSettings key: icons stay on the dock.
        assert!(is_promoted(None, Some(9), 0, r"C:\A\a.exe"));
        assert!(is_promoted(None, None, 1, r"C:\B\b.exe"));
        assert!(is_promoted(None, None, 0, ""));
        // An existing empty key on Windows 11 still keeps unknown icons under "^".
        assert!(!is_promoted(Some(&[]), Some(9), 0, r"C:\A\a.exe"));
        assert!(!is_promoted(Some(&[]), None, 1, r"C:\B\b.exe"));
    }

    /// Live check (run with --ignored): Windows' icon settings read. Counts only.
    #[test]
    #[ignore]
    fn live_icon_settings_read() {
        let s = read_settings().unwrap_or_default();
        let promoted = s.iter().filter(|x| x.promoted).count();
        let guids = s.iter().filter(|x| x.guid.is_some()).count();
        let paths = s.iter().filter(|x| !x.exe.is_empty() && !x.exe.starts_with('{')).count();
        println!("settings {}, promoted {promoted}, with guid {guids}, with a program path {paths}", s.len());
        assert!(!s.is_empty());
    }

    #[test]
    fn a_guid_reads_the_same_as_the_message_carries_it() {
        // {00112233-4455-6677-8899-AABBCCDDEEFF} as GUID bytes.
        let bytes = [0x33, 0x22, 0x11, 0x00, 0x55, 0x44, 0x77, 0x66, 0x88, 0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF];
        let want = u128::from_le_bytes(bytes);
        assert_eq!(guid_from_text("{00112233-4455-6677-8899-AABBCCDDEEFF}"), Some(want));
        assert_eq!(guid_from_text("00112233-4455-6677-8899-aabbccddeeff"), Some(want));
        assert_eq!(guid_from_text("{not a guid}"), None);
    }
}
