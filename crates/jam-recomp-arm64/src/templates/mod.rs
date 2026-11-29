//! The template dispatcher: which group emits which PVM instruction. Owned by the compiler
//! (piece 5); the groups live in `alu`, `mem`, `control` and `misc` (pieces 2a–2d).
//!
//! Every group function `len(ins, near)` is the instruction count of its template for `ins`, and
//! `emit(ins, cx)` returns exactly that many instructions.

pub mod alu;
pub mod control;
pub mod mem;
pub mod misc;

use crate::encode::Inst;
use crate::module::{EmitCtx, StubOffsets};
use jam_pvm::exec_mem::is_mem_instr;
use jam_pvm::instr::Instr;

/// The template group of `ins`: 0 ALU, 1 memory, 2 control (including `trap`, `fallthrough`,
/// `unlikely` and `ecalli`), 3 the rest.
pub fn group(ins: &Instr) -> u8 {
    if is_mem_instr(ins) {
        return 1;
    }
    match ins {
        Instr::NoArgs(_)
        | Instr::OneImm(_, _)
        | Instr::OneOffset(_, _)
        | Instr::RegImmOffset(_, _, _, _)
        | Instr::TwoRegOffset(_, _, _, _)
        | Instr::TwoRegTwoImm(_, _, _, _, _) => 2,
        Instr::RegImm(jam_pvm::instr::RegImmOp::JumpInd, _, _) => 2,
        _ => 0,
    }
}

/// Instruction count of the template for `ins`.
pub fn len(ins: &Instr, near: bool) -> usize {
    match group(ins) {
        0 => alu::len(ins, near),
        1 => mem::len(ins, near),
        2 => control::len(ins, near),
        _ => misc::len(ins, near),
    }
}

/// The template for `ins`.
pub fn emit(ins: &Instr, cx: &EmitCtx) -> Vec<Inst> {
    match group(ins) {
        0 => alu::emit(ins, cx),
        1 => mem::emit(ins, cx),
        2 => control::emit(ins, cx),
        _ => misc::emit(ins, cx),
    }
}

/// Instruction count of the charge sequence (independent of the index and the cost).
pub fn charge_len(near: bool) -> usize {
    misc::charge_len(near)
}

/// The charge sequence at `cx.at` for index `cx.i` and block cost `cost`; it ends in a branch to
/// the no-charge entry `cx.cont`.
pub fn emit_charge(cost: u64, cx: &EmitCtx) -> Vec<Inst> {
    misc::emit_charge(cost, cx)
}

/// Instruction count of the stubs: the stub group's, then the memory slow path.
pub fn stubs_len() -> usize {
    misc::stubs_len() + mem::slow_len()
}

/// The stub offsets: the stub group's, with the memory slow path right after its stubs.
pub fn stub_offsets() -> StubOffsets {
    let s = misc::stub_offsets();
    StubOffsets { panic: s.panic, exit: s.exit, mem_slow: 4 * (misc::stubs_len() as u64), call: s.call }
}

/// The stubs, placed at offset 0: the stub group's, then the memory slow path (group 2b).
pub fn emit_stubs(near: bool) -> Vec<Inst> {
    let mut v = misc::emit_stubs(near);
    let w = mem::emit_slow(near);
    let mut k: usize = 0;
    while k < w.len() {
        v.push(w[k]);
        k += 1;
    }
    v
}
