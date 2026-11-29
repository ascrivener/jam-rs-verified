//! The compiler: blob → `Module` (docs/recompiler-core.md §2.2, §2.6, decision D7).
//!
//! **Layout.** `[stubs][L_i for each valid index i, in order][C_i for each valid index i, in
//! order]`. Templates are contiguous, so a non-terminator's continuation (the next index's
//! no-charge entry) is the next byte; each charge sequence `C_i` ends in a branch to `L_i`. An index
//! where deblob fails gets the panic stub for both entries and no code.
//!
//! **Passes.** (1) Lay out with short branch forms; if the code fits in `NEAR_LIMIT` bytes keep
//! that, else (2) lay out again with long forms everywhere. Template sizes depend only on the
//! instruction and the flag, never on addresses, and long forms are never shorter, so
//! `near ⇔ final code length ≤ NEAR_LIMIT`. (3) Emit.
//!
//! Every fact the layout needs about the program comes from `jam-pvm`'s proved functions:
//! `blob::parse`, `v_blob`, `v_inst` (deblob), `decode::decode`, `control::next`,
//! `control::sjump`/`branch`/`is_block_start`, `control::block_start_of`, `gas::block_cost` and
//! `terminator::is_terminator`.

use crate::encode::encode;
use crate::encode::Inst;
use crate::module::{EmitCtx, Module, StubOffsets};
use crate::templates;
use jam_pvm::blob::{parse, v_blob, v_inst};
use jam_pvm::control::{block_start_of, branch, is_block_start, next, sjump};
use jam_pvm::decode::decode;
use jam_pvm::exec::Status;
use jam_pvm::gas::block_cost;
use jam_pvm::instr::{Instr, NoArgsOp, RegImmOffsetOp};
use jam_pvm::program::Program;
use jam_pvm::terminator::is_terminator;

/// Short branch forms (`B.cond`, `CBZ`: ±1 MiB) reach every address in code of at most this
/// many bytes.
pub const NEAR_LIMIT: u64 = 1 << 20;

/// Appends the little-endian bytes of each instruction's encoding.
pub fn push_insts(code: &mut Vec<u8>, xs: &Vec<Inst>) {
    let mut k: usize = 0;
    while k < xs.len() {
        let w = encode(&xs[k]);
        code.push((w & 0xff) as u8);
        code.push(((w >> 8) & 0xff) as u8);
        code.push(((w >> 16) & 0xff) as u8);
        code.push(((w >> 24) & 0xff) as u8);
        k += 1;
    }
}

/// The module for a blob that deblob rejects at every index: the stubs, every entry the panic
/// stub (no entries listed), and no djump table.
pub fn stubs_only() -> Module {
    let mut code = Vec::new();
    let xs = templates::emit_stubs(true);
    push_insts(&mut code, &xs);
    Module {
        code,
        entry_l: Vec::new(),
        entry_c: Vec::new(),
        djump: Vec::new(),
        stubs: templates::stub_offsets(),
    }
}

/// The entries of every index and the code length, for one value of `near`. `valid[i]` is
/// `v_inst` at `i` (the program has already passed `parse` and `v_blob`).
pub struct Layout {
    /// No-charge entries.
    pub entry_l: Vec<u64>,
    /// Charging entries.
    pub entry_c: Vec<u64>,
    /// Total code length in bytes.
    pub size: u64,
}

/// Pass 1 or 2: offsets of every entry. Templates first, in index order, so that a
/// non-terminator's template is directly followed by the next index's template (its
/// continuation, entered without charging); then the charge sequences, each ending in a branch to
/// its template.
pub fn layout(prog: Program, near: bool) -> Layout {
    let stubs = templates::stub_offsets();
    let mut entry_l = Vec::new();
    let mut entry_c = Vec::new();
    let mut valid = Vec::new();
    let mut off: u64 = 4 * (templates::stubs_len() as u64);
    let charge = 4 * (templates::charge_len(near) as u64);
    let mut i: usize = 0;
    while i < prog.code.len() {
        let mut placed = false;
        if v_inst(prog.code, prog.mask, i) {
            match decode(prog.code, prog.mask, i) {
                Some(ins) => {
                    entry_l.push(off);
                    off += 4 * (templates::len(&ins, near) as u64);
                    placed = true;
                }
                None => {}
            }
        }
        if !placed {
            entry_l.push(stubs.panic);
        }
        valid.push(placed);
        i += 1;
    }
    let mut k: usize = 0;
    while k < valid.len() {
        if valid[k] {
            entry_c.push(off);
            off += charge;
        } else {
            entry_c.push(stubs.panic);
        }
        k += 1;
    }
    Layout {
        entry_l,
        entry_c,
        size: off,
    }
}

/// The entry for (index `j`, charged flag `ch`): the panic stub beyond the listed indices.
pub fn entry(lay: &Layout, ch: bool, j: usize, panic: u64) -> u64 {
    if j < lay.entry_l.len() {
        if ch {
            lay.entry_l[j]
        } else {
            lay.entry_c[j]
        }
    } else {
        panic
    }
}

/// The static target of the instruction at `i`, resolved as jam-lean's `sjump` (jump,
/// load_imm_jump, fallthrough) or `branch` with the condition taken (the conditional branches): the
/// charging entry of the target if they continue, else the panic stub. Zero for other instructions.
pub fn static_target(prog: Program, lay: &Layout, i: usize, ins: &Instr, panic: u64) -> u64 {
    match resolve(prog, i, ins) {
        None => 0,
        Some((st, t)) => match st {
            Status::Cont => entry(lay, false, t, panic),
            _ => panic,
        },
    }
}

/// jam-lean's resolution of a static jump or branch at `i` (`sjump`, or `branch` with the
/// condition taken; `fallthrough` is `sjump` to the next index); `None` for other instructions.
pub fn resolve(prog: Program, i: usize, ins: &Instr) -> Option<(Status, usize)> {
    match ins {
        Instr::OneOffset(_, x) => Some(sjump(prog, i, *x)),
        Instr::RegImmOffset(op, _, _, y) => match op {
            RegImmOffsetOp::LoadImmJump => Some(sjump(prog, i, *y)),
            _ => Some(branch(prog, i, *y, true)),
        },
        Instr::TwoRegOffset(_, _, _, x) => Some(branch(prog, i, *x, true)),
        Instr::NoArgs(NoArgsOp::Fallthrough) => Some(sjump(prog, i, next(prog, i) as i128)),
        _ => None,
    }
}

/// The emitter context of the template at valid index `i` (instruction `ins`).
pub fn instr_ctx(
    prog: Program,
    lay: &Layout,
    i: usize,
    ins: &Instr,
    near: bool,
    stubs: StubOffsets,
) -> EmitCtx {
    let term = is_terminator(prog.code[i]);
    let nx = next(prog, i);
    EmitCtx {
        at: lay.entry_l[i],
        cont: entry(lay, !term, nx, stubs.panic),
        target: static_target(prog, lay, i, ins, stubs.panic),
        i: i as u32,
        term,
        near,
        stubs,
        djump_len: prog.jump_table.len() as u64,
    }
}

/// The emitter context of the charge sequence of valid index `j`. The charge sequence depends
/// only on (index, cost, offsets): `term` is not part of the backend's `emitCharge` interface, so
/// it is fixed to `false`.
pub fn charge_ctx(
    prog: Program,
    lay: &Layout,
    j: usize,
    near: bool,
    stubs: StubOffsets,
) -> EmitCtx {
    EmitCtx {
        at: lay.entry_c[j],
        cont: lay.entry_l[j],
        target: 0,
        i: j as u32,
        term: false,
        near,
        stubs,
        djump_len: prog.jump_table.len() as u64,
    }
}

/// The template at index `i`: empty where deblob fails.
pub fn template_at(
    prog: Program,
    lay: &Layout,
    i: usize,
    near: bool,
    stubs: StubOffsets,
) -> Vec<Inst> {
    if v_inst(prog.code, prog.mask, i) {
        match decode(prog.code, prog.mask, i) {
            Some(ins) => {
                let cx = instr_ctx(prog, lay, i, &ins, near, stubs);
                return templates::emit(&ins, &cx);
            }
            None => {}
        }
    }
    Vec::new()
}

/// The charge sequence of index `j`: empty where deblob fails.
pub fn charge_at(
    prog: Program,
    lay: &Layout,
    j: usize,
    near: bool,
    stubs: StubOffsets,
) -> Vec<Inst> {
    if v_inst(prog.code, prog.mask, j) {
        match decode(prog.code, prog.mask, j) {
            Some(_) => {
                let cx = charge_ctx(prog, lay, j, near, stubs);
                let cost = block_cost(&prog, block_start_of(prog, j));
                return templates::emit_charge(cost, &cx);
            }
            None => {}
        }
    }
    Vec::new()
}

/// Pass 3: the code and the djump table, for a program that passed `parse` and `v_blob`.
pub fn emit_all(prog: Program, lay: Layout, near: bool) -> Module {
    let stubs: StubOffsets = templates::stub_offsets();
    let mut code = Vec::new();
    let xs = templates::emit_stubs(near);
    push_insts(&mut code, &xs);
    let mut i: usize = 0;
    while i < prog.code.len() {
        let ts = template_at(prog, &lay, i, near, stubs);
        push_insts(&mut code, &ts);
        i += 1;
    }
    let mut j: usize = 0;
    while j < prog.code.len() {
        let cs = charge_at(prog, &lay, j, near, stubs);
        push_insts(&mut code, &cs);
        j += 1;
    }
    let mut djump = Vec::new();
    let mut k: usize = 0;
    while k < prog.jump_table.len() {
        let t = prog.jump_table[k] as usize;
        if is_block_start(prog, t) {
            djump.push(entry(&lay, false, t, stubs.panic));
        } else {
            djump.push(stubs.panic);
        }
        k += 1;
    }
    Module {
        code,
        entry_l: lay.entry_l,
        entry_c: lay.entry_c,
        djump,
        stubs,
    }
}

/// **The compiler.** Every blob compiles: one that deblob rejects at every index (it does not
/// parse, or fails 𝔳_blob) gives the stubs only.
pub fn compile(blob: &[u8]) -> Module {
    match parse(blob) {
        None => stubs_only(),
        Some(pb) => {
            let prog = pb.as_program();
            if !v_blob(prog.code, prog.mask) {
                return stubs_only();
            }
            let lay = layout(prog, true);
            if lay.size <= NEAR_LIMIT {
                emit_all(prog, lay, true)
            } else {
                let far = layout(prog, false);
                emit_all(prog, far, false)
            }
        }
    }
}

#[cfg(test)]
mod tests;
