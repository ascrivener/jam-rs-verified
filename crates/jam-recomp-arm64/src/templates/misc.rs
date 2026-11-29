//! Template group 2d: the block-entry gas charge and the shared stubs (docs/recompiler-core.md
//! §2.5, §2.7). The Lean mirror is `lean-isa/RecompArm64/Templates/Misc.lean`.
//!
//! Straight-line Rust (no loops), so the Lean translation is a plain list of pushes.
//!
//! Register use (lean-isa/RecompArm64/Target.lean): φ in X0–X12, ϱ in X19, the context block base
//! in X23, scratch X13–X17. Context block words: 0 kind, 1 payload, 2 ı, 3 ϱ, 4 ϱ̃, 5–17 φ,
//! 18 the native entry the runtime asks for.
//!
//! **Stubs** (at the start of the code, offsets in bytes):
//! - `call` = 0, the entry stub: load ϱ and φ from the context block, then `BR` to the native
//!   entry the runtime wrote in word 18.
//! - `panic` = 64: X13 := 2 (☇), X14 := 0, X15 := 0 (ı = 0), then falls into the exit stub.
//! - `exit` = 76, the common exit: stores X13 (kind), X14 (payload), X15 (ı), X19 (ϱ),
//!   ϱ̃ = kind >> 2 (ORR with LSR #2; 1 exactly for F = 4 and ħ = 5) and φ into the context block, then `BR X24`
//!   (the return address).
//!
//! **Charge sequence** for index ı and cost c (fixed length per `near`):
//! `X13 := c ; CMP X19, X13 ; B.LO oog ; SUB X19, X19, X13 ; jump L_ı ;`
//! `oog: X13 := 3 (∞) ; X14 := 0 ; X15 := ı ; jump exit`.

use crate::encode::{
    jump_far, AddShift, BrOp, Cond, Gpr, Hw, Imm12, Imm19, Imm26, Imm6, Inst, LdStOp, LogicOp,
    MovOp, Sf, Shift, Size,
};
use crate::module::{EmitCtx, StubOffsets};
use jam_pvm::instr::Instr;

/// Instruction count of the template for `ins`. The dispatcher sends no row to this group.
pub fn len(_ins: &Instr, _near: bool) -> usize {
    1
}

/// The template for `ins` (unreachable from the dispatcher).
pub fn emit(_ins: &Instr, _cx: &EmitCtx) -> Vec<Inst> {
    let mut v = Vec::new();
    v.push(Inst::Nop);
    v
}

/// `MOVZ`/`MOVK Xd, #imm16, LSL #(16·hw)`.
pub fn mov_wide(op: MovOp, hw: Hw, imm16: u16, rd: Gpr) -> Inst {
    Inst::MovWide { sf: Sf::X, op, hw, imm16, rd }
}

/// 64-bit `LDR`/`STR Xt, [X23, #8·w]` (context-block word `w` < 4096).
pub fn ctx_word(op: LdStOp, w: u16, rt: Gpr) -> Inst {
    let imm12 = match Imm12::new(w as u32) {
        Some(x) => x,
        None => Imm12::ZERO,
    };
    Inst::LdStImm { size: Size::X, op, imm12, rn: Gpr::X23, rt }
}

/// `B` by the word offset of `to − from`.
pub fn b_to(from: u64, to: u64) -> Inst {
    let d = to.wrapping_sub(from);
    match Imm26::new(((d >> 2) & 0x3ff_ffff) as u32) {
        Some(imm26) => Inst::B { link: false, imm26 },
        None => Inst::Nop,
    }
}

/// Instructions of a jump: `B` (near) or the far form.
pub fn jump_len(near: bool) -> usize {
    if near {
        1
    } else {
        7
    }
}

/// The jump from `from` to `to`.
pub fn jump_to(v: &mut Vec<Inst>, near: bool, from: u64, to: u64) {
    if near {
        v.push(b_to(from, to));
    } else {
        let xs = jump_far(from, to);
        v.push(xs[0]);
        v.push(xs[1]);
        v.push(xs[2]);
        v.push(xs[3]);
        v.push(xs[4]);
        v.push(xs[5]);
        v.push(xs[6]);
    }
}

/// Instruction count of the charge sequence (independent of the index and the cost).
pub fn charge_len(near: bool) -> usize {
    11 + 2 * jump_len(near)
}

/// The charge sequence at `cx.at` for index `cx.i` and block cost `cost`; it ends in a branch to
/// the no-charge entry `cx.cont`.
pub fn emit_charge(cost: u64, cx: &EmitCtx) -> Vec<Inst> {
    let near = cx.near;
    let jl = jump_len(near) as u64;
    let mut v = Vec::new();
    v.push(mov_wide(MovOp::Movz, Hw::H0, (cost & 0xffff) as u16, Gpr::X13));
    v.push(mov_wide(MovOp::Movk, Hw::H1, ((cost >> 16) & 0xffff) as u16, Gpr::X13));
    v.push(mov_wide(MovOp::Movk, Hw::H2, ((cost >> 32) & 0xffff) as u16, Gpr::X13));
    v.push(mov_wide(MovOp::Movk, Hw::H3, ((cost >> 48) & 0xffff) as u16, Gpr::X13));
    // CMP X19, X13
    v.push(Inst::AddSubReg {
        sf: Sf::X,
        sub: true,
        setflags: true,
        shift: AddShift::Lsl,
        rm: Gpr::X13,
        imm6: Imm6::ZERO,
        rn: Gpr::X19,
        rd: Gpr::R31,
    });
    // B.LO oog (the out-of-gas path starts 2 + jl words on)
    let imm19 = match Imm19::new((2 + jl) as u32) {
        Some(x) => x,
        None => Imm19::ZERO,
    };
    v.push(Inst::BCond { cond: Cond::Lo, imm19 });
    // SUB X19, X19, X13
    v.push(Inst::AddSubReg {
        sf: Sf::X,
        sub: true,
        setflags: false,
        shift: AddShift::Lsl,
        rm: Gpr::X13,
        imm6: Imm6::ZERO,
        rn: Gpr::X19,
        rd: Gpr::X19,
    });
    jump_to(&mut v, near, cx.at.wrapping_add(28), cx.cont);
    // oog: X13 := 3 (∞), X14 := 0, X15 := ı
    v.push(mov_wide(MovOp::Movz, Hw::H0, 3, Gpr::X13));
    v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X14));
    v.push(mov_wide(MovOp::Movz, Hw::H0, (cx.i & 0xffff) as u16, Gpr::X15));
    v.push(mov_wide(MovOp::Movk, Hw::H1, ((cx.i >> 16) & 0xffff) as u16, Gpr::X15));
    jump_to(&mut v, near, cx.at.wrapping_add(28 + 4 * jl + 16), cx.stubs.exit);
    v
}

/// Instruction count of the entry stub.
pub const CALL_LEN: usize = 16;
/// Instruction count of the panic stub (it falls into the exit stub).
pub const PANIC_LEN: usize = 3;
/// Instruction count of the exit stub.
pub const EXIT_LEN: usize = 20;

/// Instruction count of the stubs.
pub fn stubs_len() -> usize {
    CALL_LEN + PANIC_LEN + EXIT_LEN
}

/// The stub offsets. `mem_slow` is ignored: the dispatcher places the memory slow path right after
/// these stubs.
pub fn stub_offsets() -> StubOffsets {
    StubOffsets { panic: 64, exit: 76, mem_slow: 0, call: 0 }
}

/// The stubs: entry, panic, exit. They contain no PC-relative branch, so `near` is unused.
pub fn emit_stubs(_near: bool) -> Vec<Inst> {
    let mut v = Vec::new();
    // entry stub (offset 0): ϱ, φ, then the requested entry
    v.push(ctx_word(LdStOp::Ldr, 3, Gpr::X19));
    v.push(ctx_word(LdStOp::Ldr, 5, Gpr::X0));
    v.push(ctx_word(LdStOp::Ldr, 6, Gpr::X1));
    v.push(ctx_word(LdStOp::Ldr, 7, Gpr::X2));
    v.push(ctx_word(LdStOp::Ldr, 8, Gpr::X3));
    v.push(ctx_word(LdStOp::Ldr, 9, Gpr::X4));
    v.push(ctx_word(LdStOp::Ldr, 10, Gpr::X5));
    v.push(ctx_word(LdStOp::Ldr, 11, Gpr::X6));
    v.push(ctx_word(LdStOp::Ldr, 12, Gpr::X7));
    v.push(ctx_word(LdStOp::Ldr, 13, Gpr::X8));
    v.push(ctx_word(LdStOp::Ldr, 14, Gpr::X9));
    v.push(ctx_word(LdStOp::Ldr, 15, Gpr::X10));
    v.push(ctx_word(LdStOp::Ldr, 16, Gpr::X11));
    v.push(ctx_word(LdStOp::Ldr, 17, Gpr::X12));
    v.push(ctx_word(LdStOp::Ldr, 18, Gpr::X16));
    v.push(Inst::BrReg { op: BrOp::Br, rn: Gpr::X16 });
    // panic stub (offset 64): ☇, payload 0, ı = 0; falls into the exit stub
    v.push(mov_wide(MovOp::Movz, Hw::H0, 2, Gpr::X13));
    v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X14));
    v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X15));
    // exit stub (offset 76)
    v.push(ctx_word(LdStOp::Str, 0, Gpr::X13));
    v.push(ctx_word(LdStOp::Str, 1, Gpr::X14));
    v.push(ctx_word(LdStOp::Str, 2, Gpr::X15));
    v.push(ctx_word(LdStOp::Str, 3, Gpr::X19));
    // ORR X14, XZR, X13, LSR #2: ϱ̃ = 1 exactly for kinds 4 (F) and 5 (ħ)
    v.push(Inst::LogicalReg {
        sf: Sf::X,
        op: LogicOp::Orr,
        invert: false,
        shift: Shift::Lsr,
        rm: Gpr::X13,
        imm6: Imm6::lit(2),
        rn: Gpr::R31,
        rd: Gpr::X14,
    });
    v.push(ctx_word(LdStOp::Str, 4, Gpr::X14));
    v.push(ctx_word(LdStOp::Str, 5, Gpr::X0));
    v.push(ctx_word(LdStOp::Str, 6, Gpr::X1));
    v.push(ctx_word(LdStOp::Str, 7, Gpr::X2));
    v.push(ctx_word(LdStOp::Str, 8, Gpr::X3));
    v.push(ctx_word(LdStOp::Str, 9, Gpr::X4));
    v.push(ctx_word(LdStOp::Str, 10, Gpr::X5));
    v.push(ctx_word(LdStOp::Str, 11, Gpr::X6));
    v.push(ctx_word(LdStOp::Str, 12, Gpr::X7));
    v.push(ctx_word(LdStOp::Str, 13, Gpr::X8));
    v.push(ctx_word(LdStOp::Str, 14, Gpr::X9));
    v.push(ctx_word(LdStOp::Str, 15, Gpr::X10));
    v.push(ctx_word(LdStOp::Str, 16, Gpr::X11));
    v.push(ctx_word(LdStOp::Str, 17, Gpr::X12));
    v.push(Inst::BrReg { op: BrOp::Br, rn: Gpr::X24 });
    v
}
