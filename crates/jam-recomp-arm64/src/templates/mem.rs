//! PLACEHOLDER, owned by template group 2b (memory), which replaces this file wholesale.
//! Interface: `len(ins, near)` instructions; `emit(ins, cx)` returns exactly that many.

use crate::encode::Inst;
use crate::module::EmitCtx;
use jam_pvm::instr::Instr;

/// Instruction count of the template for `ins` (placeholder: one `NOP`).
pub fn len(_ins: &Instr, _near: bool) -> usize {
    1
}

/// The template for `ins` (placeholder).
pub fn emit(_ins: &Instr, _cx: &EmitCtx) -> Vec<Inst> {
    let mut v = Vec::new();
    v.push(Inst::Nop);
    v
}

/// Instruction count of the memory slow path (placeholder).
pub fn slow_len() -> usize {
    1
}

/// The memory slow path, spliced into the stubs at `stubs.mem_slow` (placeholder).
pub fn emit_slow(_near: bool) -> Vec<Inst> {
    let mut v = Vec::new();
    v.push(Inst::Nop);
    v
}
