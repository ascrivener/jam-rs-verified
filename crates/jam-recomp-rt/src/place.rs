//! Placement: the compiled module at the bases the runtime chose. `place` is the checked
//! constructor of docs/recompiler-core.md §3.4 (H3): it accepts the bases only when the regions
//! do not overlap or wrap around 2^64 and the return address is outside the code, and it computes
//! every absolute address the native code uses (the entries, the relocated djump table, the entry
//! stub). Proved equal to the Lean `Refines.JamRecompArm64.place` in
//! `lean/Refines/JamRecompRt/Place.lean` (`place_spec`).

use jam_recomp_arm64::module::Module;

/// $2^{32}$, the size of the PVM region.
pub const REGION_SIZE: u64 = 1 << 32;

/// $2^{20}$, the number of pages, one permission byte each.
pub const PAGE_TABLE_SIZE: u64 = 1 << 20;

/// The context words the native code may write (`RecompilerCore.ctxWords`).
pub const CTX_WORDS: u64 = 20;

/// The context block's full size in words (`RecompilerCore.ctxBlockWords`): the 20 the native code
/// may write, then the trampoline's saved stack pointer (word 20) and a spare word. The regions must
/// be disjoint from all 22, so the trampoline's slot cannot overlap a region the module writes.
pub const CTX_BLOCK_WORDS: u64 = 22;

/// The bases the runtime chose: code, PVM region, page table, context block, djump table, and the
/// return address the exit stubs go to.
#[derive(Clone, Copy)]
pub struct Bases {
    pub code: u64,
    pub mem: u64,
    pub perm: u64,
    pub ctx: u64,
    pub djump: u64,
    pub exit: u64,
}

/// The module's absolute addresses at the chosen bases.
pub struct Placed {
    /// No-charge entries, one per index below `entry_l.len()`.
    pub entry_l: Vec<u64>,
    /// Charging entries.
    pub entry_c: Vec<u64>,
    /// The relocated djump table.
    pub djump: Vec<u64>,
    /// The panic stub (the entry of every index past the tables).
    pub panic: u64,
    /// The entry stub.
    pub call: u64,
}

/// `[base, base + size)` does not wrap around $2^{64}$.
fn fits(base: u64, size: u128) -> bool {
    (base as u128) + size <= (1u128 << 64)
}

/// `[a, a + n)` and `[b, b + m)` are disjoint.
fn apart(a: u64, n: u128, b: u64, m: u128) -> bool {
    (a as u128) + n <= (b as u128) || (b as u128) + m <= (a as u128)
}

/// `RecompilerCore.LayoutDisjoint` and `ExitOutsideCode` of the placed layout, and the code base
/// 4-byte aligned.
fn bases_ok(code_len: u64, djump_len: u64, b: &Bases) -> bool {
    let region = REGION_SIZE as u128;
    let pages = PAGE_TABLE_SIZE as u128;
    let ctx_size = 8 * (CTX_BLOCK_WORDS as u128);
    let dj_size = 8 * (djump_len as u128);
    let code_size = code_len as u128;
    // All seventeen checks are evaluated (`&`, not `&&`): the result is their conjunction.
    let f1 = fits(b.mem, region);
    let f2 = fits(b.perm, pages);
    let f3 = fits(b.ctx, ctx_size);
    let f4 = fits(b.djump, dj_size);
    let f5 = fits(b.code, code_size);
    let a1 = apart(b.mem, region, b.perm, pages);
    let a2 = apart(b.mem, region, b.ctx, ctx_size);
    let a3 = apart(b.mem, region, b.djump, dj_size);
    let a4 = apart(b.mem, region, b.code, code_size);
    let a5 = apart(b.perm, pages, b.ctx, ctx_size);
    let a6 = apart(b.perm, pages, b.djump, dj_size);
    let a7 = apart(b.perm, pages, b.code, code_size);
    let a8 = apart(b.ctx, ctx_size, b.djump, dj_size);
    let a9 = apart(b.ctx, ctx_size, b.code, code_size);
    let a10 = apart(b.djump, dj_size, b.code, code_size);
    let x = b.exit.wrapping_sub(b.code) >= code_len;
    let al = b.code % 4 == 0;
    f1 & f2 & f3 & f4 & f5 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & x & al
}

/// Each offset plus the code base, modulo $2^{64}$.
fn relocate(base: u64, offs: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut k: usize = 0;
    while k < offs.len() {
        out.push(base.wrapping_add(offs[k]));
        k += 1;
    }
    out
}

/// The checked constructor: `None` unless the bases are acceptable (`BasesOK`); otherwise the
/// absolute addresses of `m` at `b`.
///
/// Refines `Refines.JamRecompArm64.place` and `BasesOK`.
pub fn place(m: &Module, b: Bases) -> Option<Placed> {
    if !bases_ok(m.code.len() as u64, m.djump.len() as u64, &b) {
        return None;
    }
    Some(Placed {
        entry_l: relocate(b.code, &m.entry_l),
        entry_c: relocate(b.code, &m.entry_c),
        djump: relocate(b.code, &m.djump),
        panic: b.code.wrapping_add(m.stubs.panic),
        call: b.code.wrapping_add(m.stubs.call),
    })
}

/// The code-only checks: the code `[code, code + code_len)` does not wrap around $2^{64}$ and the
/// return address is outside it (`RecompilerCore.ExitOutsideCode`), and the code base is 4-byte
/// aligned (instruction fetch).
fn code_ok(code_len: u64, code: u64, exit: u64) -> bool {
    let f = fits(code, code_len as u128);
    let x = exit.wrapping_sub(code) >= code_len;
    let al = code % 4 == 0;
    f & x & al
}

/// The module's absolute addresses with the code at `code` and the return address `exit`. Every
/// address the proved Rust computes (the entries, the relocated djump table, the panic and entry
/// stubs) depends on the code base only: the native code reaches the PVM region, the page table,
/// the context block and the djump table through X20–X23, which the trusted call sets from the
/// buffers' actual addresses. So the data bases are not chosen here, and their disjointness is the
/// operating system's (`NativeCallAt`). `None` unless the code-only checks pass.
///
/// Refines `Refines.JamRecompArm64.place` at any bases with this code base and return address.
pub fn place_code(m: &Module, code: u64, exit: u64) -> Option<Placed> {
    if !code_ok(m.code.len() as u64, code, exit) {
        return None;
    }
    Some(Placed {
        entry_l: relocate(code, &m.entry_l),
        entry_c: relocate(code, &m.entry_c),
        djump: relocate(code, &m.djump),
        panic: code.wrapping_add(m.stubs.panic),
        call: code.wrapping_add(m.stubs.call),
    })
}
