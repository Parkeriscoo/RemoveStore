//! RemoveStore: a standalone mod that removes the Store row from the pause-menu
//! sidebar on the runtime layout verified by Meritline 1.7.0.
//!
//! * Hooks the pause page's "enter" function inline (never the vtable slot), so
//!   Meritline can still install its own slot hooks. If Meritline is loaded, this
//!   mod waits until Meritline has finished, then hooks underneath it: the Store
//!   row is gone before Meritline scans the sidebar.
//! * The Store row is hardcoded: the third sidebar button (label 487E79D9).
//! * Every native structure is validated before it is touched; any failed check
//!   leaves the menu unchanged.
use std::ffi::c_void;
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

const O: Ordering = Ordering::SeqCst;

// ---- Verified layout (from Meritline 1.7.0 pause_lifecycle.rs) -------------
const SIZE: usize = 0xB06D000;
const LANDING: u32 = 0xEC2120BE;
const ENTER_SLOT: usize = 0x062F6DA8;
const ENTER_TARGET: usize = 0x057E5680;
const ENTER_SIG: [u8; 16] = [0x41,0x56,0x56,0x57,0x53,0x48,0x83,0xEC,0x38,0x48,0x89,0xCF,0x8B,0x89,0x48,0x01];
const ENTER_PROLOGUE: usize = 9; // push r14; push rsi; push rdi; push rbx; sub rsp,38h
const LOOKUPS: [(usize, [u8; 16]); 3] = [
    (0x19DA0, [0x89,0x0A,0xC3,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC,0xCC]),
    (0x169DA90, [0x56,0x48,0x83,0xEC,0x30,0x48,0x8D,0x54,0x24,0x2C,0x48,0x8D,0x74,0x24,0x28,0x89]),
    (0x593240, [0x56,0x57,0x48,0x83,0xEC,0x28,0x48,0x8D,0x7C,0x24,0x24,0x48,0x89,0xCE,0x48,0x89]),
];
const LIST: usize = 0x631AD00;
const BUTTON: usize = 0x6310470;
const TEXT_WIDGET: usize = 0x61A2C90;
const FOCUSABLE: usize = 0x61B9AE0;
const ICON_CLASS: usize = 0x619DBA0;
const ICON_NODE_ID: u32 = 0x4C950F98;
const PANEL_ID: u32 = 0x2482E34C;
const SETTINGS_LABEL: u32 = 0x2226FB22;
const ACH_LABEL: u32 = 0x4D524C41; // Meritline's Achievements row
const MAP_LABEL: u32 = 0x8860E613;
const MAX_TRIES: usize = 24;
/// The game rebuilds the sidebar (and re-adds Store) each time the menu opens, so the
/// check is re-armed on every pause-page call, at most once per this many ms.
const RECHECK_MS: u64 = 500;

// ---- Win32 -------------------------------------------------------------------
#[repr(C)]
struct ModuleInfo { base: *mut c_void, size: u32, entry: *mut c_void }
#[repr(C)]
#[derive(Default)]
struct Mbi { base: usize, alloc_base: usize, alloc_protect: u32, partition: u16, _p: u16, region: usize, state: u32, protect: u32, kind: u32, _q: u32 }
#[link(name = "kernel32")]
extern "system" {
    fn GetCurrentProcess() -> *mut c_void;
    fn ReadProcessMemory(p: *mut c_void, a: *const c_void, b: *mut c_void, n: usize, got: *mut usize) -> i32;
    fn WriteProcessMemory(p: *mut c_void, a: *mut c_void, b: *const c_void, n: usize, w: *mut usize) -> i32;
    fn VirtualQuery(a: *const c_void, m: *mut Mbi, n: usize) -> usize;
    fn VirtualProtect(a: *mut c_void, n: usize, new: u32, old: *mut u32) -> i32;
    fn VirtualAlloc(a: *mut c_void, n: usize, t: u32, p: u32) -> *mut c_void;
    fn FlushInstructionCache(p: *mut c_void, a: *const c_void, n: usize) -> i32;
    fn GetModuleHandleExW(f: u32, n: *const u16, m: *mut *mut c_void) -> i32;
    fn GetModuleFileNameW(m: *mut c_void, b: *mut u16, n: u32) -> u32;
    fn K32EnumProcessModules(p: *mut c_void, m: *mut *mut c_void, cb: u32, needed: *mut u32) -> i32;
    fn K32GetModuleBaseNameW(p: *mut c_void, m: *mut c_void, b: *mut u16, n: u32) -> u32;
    fn K32GetModuleInformation(p: *mut c_void, m: *mut c_void, i: *mut ModuleInfo, cb: u32) -> i32;
}

// ---- Logging ----------------------------------------------------------
static LOG: Mutex<Option<std::fs::File>> = Mutex::new(None);
static START: OnceLock<Instant> = OnceLock::new();
fn log(line: &str) {
    let t = START.get().map_or(0, |s| s.elapsed().as_millis());
    if let Ok(mut g) = LOG.lock() {
        if let Some(f) = g.as_mut() {
            let _ = writeln!(f, "[{t:>9}ms] {line}");
            let _ = f.flush();
        }
    }
}
// ---- Memory helpers ----------------------------------------------------------------
fn read<const N: usize>(a: usize) -> Option<[u8; N]> {
    if a < 0x10000 || a.checked_add(N).is_none() { return None; }
    let mut d = [0u8; N];
    let mut got = 0usize;
    let ok = unsafe { ReadProcessMemory(GetCurrentProcess(), a as *const c_void, d.as_mut_ptr().cast(), N, &mut got) };
    (ok != 0 && got == N).then_some(d)
}
fn ptr(p: usize, off: usize) -> Option<usize> { read::<8>(p.checked_add(off)?).map(|x| u64::from_le_bytes(x) as usize) }
fn word(p: usize, off: usize) -> Option<u32> { read::<4>(p.checked_add(off)?).map(u32::from_le_bytes) }
fn half(p: usize, off: usize) -> Option<u16> { read::<2>(p.checked_add(off)?).map(u16::from_le_bytes) }
fn executable(a: usize) -> bool {
    let mut m = Mbi::default();
    if a < 0x10000 || unsafe { VirtualQuery(a as *const c_void, &mut m, std::mem::size_of::<Mbi>()) } == 0 { return false; }
    m.state == 0x1000 && m.protect & 0x100 == 0 && matches!(m.protect & 0xff, 0x20 | 0x40 | 0x80)
}
fn replace_word(a: usize, old: usize, new: usize) -> bool {
    if ptr(a, 0) != Some(old) { return false; }
    let b = (new as u64).to_le_bytes();
    let mut w = 0usize;
    let ok = unsafe { WriteProcessMemory(GetCurrentProcess(), a as *mut c_void, b.as_ptr().cast(), 8, &mut w) };
    ok != 0 && w == 8 && ptr(a, 0) == Some(new)
}
fn replace_u32(a: usize, old: u32, new: u32) -> bool {
    if word(a, 0) != Some(old) { return false; }
    let b = new.to_le_bytes();
    let mut w = 0usize;
    let ok = unsafe { WriteProcessMemory(GetCurrentProcess(), a as *mut c_void, b.as_ptr().cast(), 4, &mut w) };
    ok != 0 && w == 4 && word(a, 0) == Some(new)
}
struct Image { name: String, base: usize, size: usize }
unsafe fn images() -> Vec<Image> {
    let mut mods = vec![std::ptr::null_mut::<c_void>(); 1024];
    let mut needed = 0u32;
    if K32EnumProcessModules(GetCurrentProcess(), mods.as_mut_ptr(), (mods.len() * 8) as u32, &mut needed) == 0 { return Vec::new(); }
    let mut out = Vec::new();
    for &m in &mods[..(needed as usize / 8).min(mods.len())] {
        let mut name = [0u16; 260];
        let n = K32GetModuleBaseNameW(GetCurrentProcess(), m, name.as_mut_ptr(), 260) as usize;
        let mut info = ModuleInfo { base: std::ptr::null_mut(), size: 0, entry: std::ptr::null_mut() };
        if n == 0 || K32GetModuleInformation(GetCurrentProcess(), m, &mut info, std::mem::size_of::<ModuleInfo>() as u32) == 0 { continue; }
        out.push(Image { name: String::from_utf16_lossy(&name[..n.min(260)]).to_ascii_lowercase(), base: info.base as usize, size: info.size as usize });
    }
    out
}

// ---- Inline hook (5-byte rel32 jump to a nearby relay) -----------------------------
unsafe fn alloc_near(target: usize, size: usize) -> Option<usize> {
    const GRAN: usize = 0x10000;
    let start = target & !(GRAN - 1);
    for i in 1..0x4000usize {
        for cand in [start.checked_sub(i * GRAN), start.checked_add(i * GRAN)] {
            let Some(c) = cand else { continue; };
            if c < 0x10000 { continue; }
            let p = VirtualAlloc(c as *mut c_void, size, 0x3000, 0x40) as usize;
            if p != 0 && p.abs_diff(target) < 0x7000_0000 { return Some(p); }
        }
    }
    None
}
/// Installs a hook whose trampoline address is published into `tramp` before
/// the jump is written. `prologue` must be position-independent instructions.
unsafe fn inline_hook(target: usize, prologue: &[u8], detour: usize, tramp: &AtomicUsize) -> Result<(), String> {
    let n = prologue.len();
    if !(5..=16).contains(&n) || target % 8 != 0 { return Err("unsupported prologue or alignment".into()); }
    let cur = read::<16>(target).ok_or("target unreadable")?;
    if &cur[..n] != prologue || !executable(target) { return Err("target prologue changed".into()); }
    let mem = alloc_near(target, 64).ok_or("no executable memory near target")?;
    let mut code = [0xCCu8; 64];
    code[0..6].copy_from_slice(&[0xFF, 0x25, 0, 0, 0, 0]);
    code[6..14].copy_from_slice(&(detour as u64).to_le_bytes());
    code[16..16 + n].copy_from_slice(prologue);
    code[16 + n..22 + n].copy_from_slice(&[0xFF, 0x25, 0, 0, 0, 0]);
    code[22 + n..30 + n].copy_from_slice(&((target + n) as u64).to_le_bytes());
    std::ptr::copy_nonoverlapping(code.as_ptr(), mem as *mut u8, 64);
    FlushInstructionCache(GetCurrentProcess(), mem as *const c_void, 64);
    let rel = i32::try_from(mem as i64 - (target as i64 + 5)).map_err(|_| "relay out of range")?;
    tramp.store(mem + 16, O);
    let mut new = [0u8; 8];
    new[0] = 0xE9;
    new[1..5].copy_from_slice(&rel.to_le_bytes());
    new[5..8].copy_from_slice(&cur[5..8]);
    let old = u64::from_le_bytes(cur[..8].try_into().unwrap());
    let mut prot = 0u32;
    if VirtualProtect(target as *mut c_void, 8, 0x40, &mut prot) == 0 { return Err("VirtualProtect failed".into()); }
    let ok = (*(target as *const AtomicU64)).compare_exchange(old, u64::from_le_bytes(new), O, O).is_ok();
    let mut ignored = 0u32;
    VirtualProtect(target as *mut c_void, 8, prot, &mut ignored);
    FlushInstructionCache(GetCurrentProcess(), target as *const c_void, 8);
    if ok { Ok(()) } else { Err("target changed during install".into()) }
}

// ---- Scene inspection ------------------------------------------------------------------
static BASE: AtomicUsize = AtomicUsize::new(0);
fn in_image(base: usize, p: usize) -> bool { p >= base && p - base < SIZE }
fn class(base: usize, p: usize) -> Option<usize> {
    let vt = ptr(p, 0)?;
    if !in_image(base, vt) { return None; }
    let e = ptr(vt, 0)?;
    if !in_image(base, e) || !executable(e) { return None; }
    Some(vt - base)
}
fn helpers_ok(base: usize) -> bool {
    LOOKUPS.iter().all(|(rva, b)| executable(base + rva) && read::<16>(base + rva) == Some(*b))
        && [LIST, BUTTON, TEXT_WIDGET, FOCUSABLE].iter().all(|rva| {
            (0..4).all(|i| ptr(base + rva, i * 8).is_some_and(|v| in_image(base, v) && executable(v)))
        })
}
unsafe fn kids(base: usize, node: usize) -> Option<Vec<usize>> {
    class(base, node)?;
    let convert: unsafe extern "system" fn(*mut c_void) -> *mut c_void = std::mem::transmute(base + LOOKUPS[2].0);
    let c = convert(node as *mut c_void) as usize;
    if c == 0 { return Some(Vec::new()); }
    class(base, c)?;
    let n = word(c, 0x16C)? as usize;
    if n > 256 { return None; }
    let array = if n == 0 { 0 } else { ptr(c, 0x170)? };
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let child = ptr(array, i * 8)?;
        if child == 0 { return None; }
        out.push(child);
    }
    Some(out)
}
unsafe fn walk(base: usize, root: usize, limit: usize, depth_limit: usize) -> Option<Vec<(usize, usize)>> {
    let mut todo = vec![(root, 0usize)];
    let mut seen: Vec<(usize, usize)> = Vec::new();
    while let Some((node, depth)) = todo.pop() {
        if seen.iter().any(|&(p, _)| p == node) { continue; }
        if seen.len() >= limit || depth > depth_limit { return None; }
        let kind = class(base, node)?;
        let children = kids(base, node)?;
        if todo.len() + children.len() > limit { return None; }
        seen.push((node, kind));
        todo.extend(children.into_iter().rev().map(|p| (p, depth + 1)));
    }
    Some(seen)
}
unsafe fn locate_panel(base: usize, root: usize) -> Option<usize> {
    let mut todo = std::collections::VecDeque::new();
    todo.push_back((root, 0usize));
    let mut seen = Vec::new();
    while let Some((node, depth)) = todo.pop_front() {
        if seen.contains(&node) { continue; }
        if seen.len() >= 768 { return None; }
        seen.push(node);
        if class(base, node) == Some(LIST) && word(node, 0x134) == Some(PANEL_ID) { return Some(node); }
        if depth >= 16 { continue; }
        if let Some(children) = kids(base, node) {
            if todo.len() + children.len() > 768 { return None; }
            todo.extend(children.into_iter().map(|p| (p, depth + 1)));
        }
    }
    None
}
struct Focus { owner: usize, owner_kind: usize, set: usize, index: usize, behaviour: usize }
struct Row { index: usize, label: u32, node: usize, icon: Option<u32>, focus: Vec<Focus> }
struct Scene { panel: usize, rows: Vec<Row> }
fn own_focus(base: usize, owner: usize, kind: usize) -> Vec<Focus> {
    let mut out = Vec::new();
    let Some(set) = ptr(owner, 0x78) else { return out; };
    if set == 0 { return out; }
    let (Some(arr), Some(n)) = (ptr(set, 0), half(set, 8)) else { return out; };
    if arr == 0 || n > 64 { return out; }
    for i in 0..usize::from(n) {
        if let Some(b) = ptr(arr, 8 * i) {
            if b != 0 && ptr(b, 0) == Some(base + FOCUSABLE) {
                out.push(Focus { owner, owner_kind: kind, set, index: i, behaviour: b });
            }
        }
    }
    out
}
fn focus_flag(base: usize, f: &Focus) -> Option<bool> {
    if ptr(f.owner, 0) != Some(base + f.owner_kind) || ptr(f.owner, 0x78) != Some(f.set) { return None; }
    let count = half(f.set, 8)? as usize;
    if count > 64 || f.index >= count { return None; }
    let array = ptr(f.set, 0)?;
    if ptr(array, f.index * 8) != Some(f.behaviour) || ptr(f.behaviour, 0) != Some(base + FOCUSABLE) { return None; }
    Some(read::<1>(f.behaviour + 0x40)?[0] != 0)
}
unsafe fn scan(base: usize) -> Result<Scene, &'static str> {
    if !helpers_ok(base) { return Err("native helper signature changed"); }
    let resolve: unsafe extern "system" fn(u32, *mut u32) = std::mem::transmute(base + LOOKUPS[0].0);
    let lookup: unsafe extern "system" fn(u32) -> *mut c_void = std::mem::transmute(base + LOOKUPS[1].0);
    let mut key = 0;
    resolve(LANDING, &mut key);
    if key == 0 { return Err("page key not resolved"); }
    let view = lookup(key) as usize;
    if view == 0 { return Err("live view unavailable"); }
    let panel = locate_panel(base, view).ok_or("sidebar panel unavailable")?;
    let children = kids(base, panel).ok_or("sidebar children unreadable")?;
    let mut rows = Vec::new();
    for (index, node) in children.into_iter().enumerate() {
        if class(base, node) != Some(BUTTON) { continue; }
        let sub = walk(base, node, 128, 8).ok_or("button tree incomplete")?;
        let labels: Vec<u32> = sub.iter().filter_map(|&(p, c)| if c == TEXT_WIDGET { word(p, 0x198) } else { None }).collect();
        let label = if labels.contains(&ACH_LABEL) { ACH_LABEL }
            else if labels.contains(&SETTINGS_LABEL) { SETTINGS_LABEL }
            else { labels.first().copied().unwrap_or(0) };
        let icon = sub.iter().find(|&&(p, k)| k == ICON_CLASS && word(p, 0x134) == Some(ICON_NODE_ID)).and_then(|&(p, _)| word(p, 0x190));
        let mut focus = Vec::new();
        for &(owner, kind) in &sub { focus.extend(own_focus(base, owner, kind)); }
        rows.push(Row { index, label, node, icon, focus });
    }
    if rows.iter().filter(|r| r.label == SETTINGS_LABEL).count() != 1 { return Err("Settings row missing or ambiguous"); }
    Ok(Scene { panel, rows })
}

// ---- Store row ----------------------------------------------------------------------------
/// Label hash of the Store row (third sidebar button, after Map and one other row).
const STORE_LABEL: u32 = 0x487E79D9;
fn protected(label: u32) -> bool { matches!(label, 0 | ACH_LABEL | SETTINGS_LABEL | MAP_LABEL) }

// ---- Removal -------------------------------------------------------------------------------
unsafe fn remove_store(base: usize, scene: &Scene) -> Result<bool, String> {
    let label = STORE_LABEL;
    if protected(label) { return Ok(false); }
    let mut hits = scene.rows.iter().filter(|r| r.label == label);
    let Some(row) = hits.next() else { return Ok(false); };
    if hits.next().is_some() { return Err("Store row ambiguous".into()); }
    if class(base, scene.panel) != Some(LIST) || word(scene.panel, 0x134) != Some(PANEL_ID) { return Err("sidebar identity changed".into()); }
    if row.focus.iter().any(|f| focus_flag(base, f) != Some(false)) { return Err("Store row focused or focus unreadable".into()); }
    let before = kids(base, scene.panel).ok_or("sidebar children unreadable")?;
    let count = word(scene.panel, 0x16C).ok_or("sidebar count unreadable")?;
    let array = ptr(scene.panel, 0x170).ok_or("sidebar array unreadable")?;
    let n = before.len();
    if n < 3 || n > 64 || count as usize != n { return Err(format!("sidebar count inconsistent: children={n} raw={count}")); }
    if before.get(row.index) != Some(&row.node) || class(base, row.node) != Some(BUTTON) { return Err("Store index does not match sidebar".into()); }
    for (i, &p) in before.iter().enumerate() {
        if ptr(array, i * 8) != Some(p) { return Err("sidebar array differs from native child view".into()); }
    }
    // Shift left first (a transient duplicate is safer than a missing pointer),
    // then shrink the count. The Store widget is unlinked, never freed.
    let mut written: Vec<usize> = Vec::new();
    for i in row.index..n - 1 {
        if !replace_word(array + i * 8, before[i], before[i + 1]) {
            for &j in written.iter().rev() { let _ = replace_word(array + j * 8, before[j + 1], before[j]); }
            return Err(format!("shift write failed at {i}; rolled back"));
        }
        written.push(i);
    }
    if !replace_u32(scene.panel + 0x16C, count, count - 1) {
        for &j in written.iter().rev() { let _ = replace_word(array + j * 8, before[j + 1], before[j]); }
        return Err("count write failed; rolled back".into());
    }
    let mut expected = before.clone();
    expected.remove(row.index);
    if kids(base, scene.panel).as_ref() != Some(&expected) {
        return Err("post-removal topology differs; restart the game if the menu looks wrong".into());
    }
    if REMOVALS.fetch_add(1, O) < 200 { log(&format!("STORE REMOVED label={label:08X} index={} old_count={count} new_count={}", row.index, count - 1)); }
    Ok(true)
}

// ---- Enter hook ----------------------------------------------------------------------------
static ENTER_TRAMP: AtomicUsize = AtomicUsize::new(0);
static BUSY: AtomicBool = AtomicBool::new(false);
static HOST: AtomicUsize = AtomicUsize::new(0);
static DONE: AtomicBool = AtomicBool::new(false);
static TRIES: AtomicUsize = AtomicUsize::new(0);
static SCANS_LOGGED: AtomicUsize = AtomicUsize::new(0);
static CYCLE_START: AtomicU64 = AtomicU64::new(0);
static REMOVALS: AtomicUsize = AtomicUsize::new(0);
fn now_ms() -> u64 { START.get().map_or(0, |s| s.elapsed().as_millis() as u64) }
unsafe extern "system" fn enter_detour(p: *mut c_void, a: usize, b: usize, c: usize) -> usize {
    let f: unsafe extern "system" fn(*mut c_void, usize, usize, usize) -> usize = std::mem::transmute(ENTER_TRAMP.load(Ordering::Relaxed));
    let result = f(p, a, b, c);
    if !BUSY.swap(true, O) {
        on_enter(p as usize);
        BUSY.store(false, O);
    }
    result
}
unsafe fn on_enter(host: usize) {
    if host == 0 || word(host, 0x188) != Some(LANDING) { return; }
    if HOST.swap(host, O) != host { DONE.store(false, O); TRIES.store(0, O); }
    match read::<1>(host + 0x181) {
        Some([0]) => { DONE.store(false, O); TRIES.store(0, O); return; } // page torn down / not set up
        Some(_) => {}
        None => return,
    }
    // Re-arm on every call (throttled): run the Store check again even if it already
    // succeeded (or ran out of tries). Removal is a no-op when no Store row exists.
    let now = now_ms();
    let cycle = CYCLE_START.load(O);
    if now.saturating_sub(cycle) >= RECHECK_MS && CYCLE_START.compare_exchange(cycle, now, O, O).is_ok() {
        DONE.store(false, O);
        TRIES.store(0, O);
    }
    if DONE.load(O) || TRIES.fetch_add(1, O) >= MAX_TRIES { return; }
    let base = BASE.load(O);
    let scene = match scan(base) {
        Ok(s) => s,
        Err(reason) => { if TRIES.load(O) == 1 || TRIES.load(O) == MAX_TRIES { log(&format!("sidebar waiting: {reason}")); } return; }
    };
    DONE.store(true, O);
    if SCANS_LOGGED.fetch_add(1, O) < 12 {
        let rows = scene.rows.iter().map(|r| format!("{}:label={:08X}/icon={}", r.index, r.label,
            r.icon.map_or("?".into(), |v| format!("{v:08X}")))).collect::<Vec<_>>().join(" ");
        log(&format!("sidebar rows=[{rows}] store_label={STORE_LABEL:08X}"));
    }
    if let Err(reason) = remove_store(base, &scene) { log(&format!("STORE SKIP: {reason}; menu left unchanged")); }
}

// ---- Startup -------------------------------------------------------------------------------
unsafe fn run() {
    log(&format!("RemoveStore {} starting; store_label={STORE_LABEL:08X}", env!("CARGO_PKG_VERSION")));

    let t = Instant::now();
    let image = loop {
        let mut hits = images().into_iter().filter(|m| m.size == SIZE && helpers_ok(m.base)
            && executable(m.base + ENTER_TARGET) && read::<16>(m.base + ENTER_TARGET) == Some(ENTER_SIG));
        if let Some(m) = hits.next() {
            if hits.next().is_some() { log("SKIP: ambiguous game image"); return; }
            break m;
        }
        if t.elapsed() > Duration::from_secs(120) { log("SKIP: verified pause-menu layout not found (unsupported game build?)"); return; }
        std::thread::sleep(Duration::from_millis(500));
    };
    BASE.store(image.base, O);
    log(&format!("layout verified image={} base={:#x}", image.name, image.base));

    // Let Meritline install first: it refuses to start if its targets are already patched.
    let meritline = images().iter().any(|m| m.name == "achievements.dll");
    if meritline {
        log("Meritline detected; waiting for it to install its pause hooks");
        let w = Instant::now();
        while ptr(image.base + ENTER_SLOT, 0) == Some(image.base + ENTER_TARGET) && w.elapsed() < Duration::from_secs(150) {
            std::thread::sleep(Duration::from_millis(250));
        }
        std::thread::sleep(Duration::from_secs(2));
        log(&format!("Meritline hooks {}", if ptr(image.base + ENTER_SLOT, 0) == Some(image.base + ENTER_TARGET) { "not installed (continuing)" } else { "installed" }));
    }

    if let Err(e) = inline_hook(image.base + ENTER_TARGET, &ENTER_SIG[..ENTER_PROLOGUE], enter_detour as *const () as usize, &ENTER_TRAMP) {
        log(&format!("SKIP: pause hook failed: {e}"));
        return;
    }
    log("pause hook installed");
}

fn start(module: *mut c_void) {
    let _ = START.set(Instant::now());
    let mut buf = [0u16; 1024];
    let n = unsafe { GetModuleFileNameW(module, buf.as_mut_ptr(), buf.len() as u32) } as usize;
    let dir = PathBuf::from(String::from_utf16_lossy(&buf[..n.min(buf.len())]))
        .parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("."));
    if let Ok(f) = std::fs::OpenOptions::new().create(true).write(true).truncate(true).open(dir.join("RemoveStore.log")) {
        if let Ok(mut g) = LOG.lock() { *g = Some(f); }
    }
    // Pin the DLL: hooks must never outlive it. FROM_ADDRESS | PIN.
    let mut pinned = std::ptr::null_mut();
    unsafe { GetModuleHandleExW(5, start as *const () as *const u16, &mut pinned) };
    std::thread::spawn(|| unsafe { run() });
}

#[no_mangle]
extern "system" fn DllMain(module: *mut c_void, reason: u32, _r: *mut c_void) -> i32 {
    if reason == 1 { start(module); }
    1
}
