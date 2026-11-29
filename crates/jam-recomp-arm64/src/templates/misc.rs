//! PLACEHOLDER, owned by template group 2d (ecalli, trap, fallthrough, the charge sequence and
//! the stubs), which replaces this file wholesale. Interface as in `templates/mod.rs`.

use crate::encode::Inst;
use crate::module::{EmitCtx, StubOffsets};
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

/// Instruction count of the charge sequence (placeholder).
pub fn charge_len(_near: bool) -> usize {
    1
}

/// The charge sequence (placeholder).
pub fn emit_charge(_cost: u64, _cx: &EmitCtx) -> Vec<Inst> {
    let mut v = Vec::new();
    v.push(Inst::Nop);
    v
}

/// Instruction count of the stubs (placeholder: four one-instruction stubs).
pub fn stubs_len() -> usize {
    4
}

/// The stub offsets (placeholder). The entry stub must come first (`call = 0`: `LayoutSpec` has
/// `callAddr = stubBase`); every offset is 4-aligned and inside these stubs. `mem_slow` is ignored:
/// the dispatcher places the memory slow path right after these stubs.
pub fn stub_offsets() -> StubOffsets {
    StubOffsets { panic: 4, exit: 8, mem_slow: 0, call: 0 }
}

/// The stubs (placeholder).
pub fn emit_stubs(_near: bool) -> Vec<Inst> {
    let mut v = Vec::new();
    v.push(Inst::Nop);
    v.push(Inst::Nop);
    v.push(Inst::Nop);
    v.push(Inst::Nop);
    v
}
