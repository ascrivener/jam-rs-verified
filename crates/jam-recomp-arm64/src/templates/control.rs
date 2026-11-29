//! PLACEHOLDER, owned by template group 2c (control), which replaces this file wholesale.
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
