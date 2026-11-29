//! Template group 2c: control flow (docs/recomp-control.md). Rows: `trap`, `fallthrough`,
//! `unlikely`, `ecalli`, `jump`, `jump_ind`, `load_imm_jump`, `load_imm_jump_ind`, the
//! `branch_*_imm` rows and the two-register branches.
//!
//! Interface (templates/mod.rs): `len(ins, near)` instructions; `emit(ins, cx)` returns exactly
//! that many. Lengths depend only on the row and `near` (decision D7).
//!
//! **Branch forms.** Near (code ≤ 1 MiB): `B`, `B.cond`. Far: `ADR X16, #0 ; MOVZ/MOVK X17,
//! (to − from) ; ADD X16, X16, X17 ; BR X16`, which reaches any distance and depends only on the
//! offset, so the bytes do not depend on where the runtime places the code.
//!
//! The Lean mirror is `emitControl` in `lean-isa/RecompArm64/Templates/Control.lean`.

use crate::encode::{
    AddShift, BrOp, Cond, Gpr, Hw, Imm12, Imm19, Imm2, Imm26, Imm6, Inst, LdStOp, LogicOp,
    MovOp, Sf, Shift, Size, Extend,
};
use crate::module::EmitCtx;
use jam_pvm::instr::{
    Instr, NoArgsOp, OneImmOp, OneOffsetOp, Reg, RegImmOffsetOp, RegImmOp, TwoRegOffsetOp,
    TwoRegTwoImmOp,
};

/// φ_k lives in `X k`.
pub fn reg(r: Reg) -> Gpr {
    match r {
        Reg::R0 => Gpr::X0,
        Reg::R1 => Gpr::X1,
        Reg::R2 => Gpr::X2,
        Reg::R3 => Gpr::X3,
        Reg::R4 => Gpr::X4,
        Reg::R5 => Gpr::X5,
        Reg::R6 => Gpr::X6,
        Reg::R7 => Gpr::X7,
        Reg::R8 => Gpr::X8,
        Reg::R9 => Gpr::X9,
        Reg::R10 => Gpr::X10,
        Reg::R11 => Gpr::X11,
        Reg::R12 => Gpr::X12,
    }
}

/// Instructions of an unconditional jump.
pub fn jump_len(near: bool) -> usize {
    if near {
        1
    } else {
        7
    }
}

/// Instructions of a two-way branch.
pub fn branch2_len(near: bool) -> usize {
    if near {
        2
    } else {
        1 + 2 * jump_len(false)
    }
}

/// Instructions of the djump sequence after the address (and `pre`) are computed.
pub const DJUMP_BODY: usize = 17;

/// Instruction count of the template for `ins`. Zero for rows this group does not emit.
pub fn len(ins: &Instr, near: bool) -> usize {
    match ins {
        Instr::NoArgs(op) => match op {
            NoArgsOp::Unlikely => 1,
            _ => jump_len(near),
        },
        Instr::OneImm(OneImmOp::Ecalli, _) => 9 + jump_len(near),
        Instr::OneOffset(OneOffsetOp::Jump, _) => jump_len(near),
        Instr::RegImmOffset(op, _, _, _) => match op {
            RegImmOffsetOp::LoadImmJump => 4 + jump_len(near),
            _ => 5 + branch2_len(near),
        },
        Instr::TwoRegOffset(_, _, _, _) => 1 + branch2_len(near),
        Instr::RegImm(RegImmOp::JumpInd, _, _) => 3 + DJUMP_BODY + 3 + 2 * jump_len(near),
        Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, _, _, _, _) => {
            7 + DJUMP_BODY + 3 + 2 * jump_len(near)
        }
        _ => 0,
    }
}

/// `MOVZ`/`MOVK Xd, #imm16, LSL #(16·hw)`.
pub fn mov_wide(op: MovOp, hw: Hw, imm16: u16, rd: Gpr) -> Inst {
    Inst::MovWide { sf: Sf::X, op, hw, imm16, rd }
}

/// `Xd := v` in four instructions (MOVZ, then three MOVK).
pub fn mov_const(v: &mut Vec<Inst>, rd: Gpr, x: u64) {
    v.push(mov_wide(MovOp::Movz, Hw::H0, (x & 0xffff) as u16, rd));
    v.push(mov_wide(MovOp::Movk, Hw::H1, ((x >> 16) & 0xffff) as u16, rd));
    v.push(mov_wide(MovOp::Movk, Hw::H2, ((x >> 32) & 0xffff) as u16, rd));
    v.push(mov_wide(MovOp::Movk, Hw::H3, ((x >> 48) & 0xffff) as u16, rd));
}

/// ADD/SUB (shifted register, LSL #0); flags only with `setflags`.
pub fn add_sub_reg(sf: Sf, sub: bool, setflags: bool, rm: Gpr, rn: Gpr, rd: Gpr) -> Inst {
    match Imm6::new(0) {
        Some(imm6) => Inst::AddSubReg { sf, sub, setflags, shift: AddShift::Lsl, rm, imm6, rn, rd },
        None => Inst::Nop,
    }
}

/// `CMP Xn, Xm`.
pub fn cmp(rn: Gpr, rm: Gpr) -> Inst {
    add_sub_reg(Sf::X, true, true, rm, rn, Gpr::R31)
}

/// `ORR Xd, XZR, Xm, <shift> #sh` (`sh` < 64).
pub fn orr_shift(shift: Shift, rd: Gpr, rm: Gpr, sh: u32) -> Inst {
    match Imm6::new(sh) {
        Some(imm6) => Inst::LogicalReg {
            sf: Sf::X,
            op: LogicOp::Orr,
            invert: false,
            shift,
            rm,
            imm6,
            rn: Gpr::R31,
            rd,
        },
        None => Inst::Nop,
    }
}

/// `B` by the word offset of `to − from` (bits 2..28 of the offset, as the Lean `bField`).
pub fn b_to(from: u64, to: u64) -> Inst {
    let d = to.wrapping_sub(from);
    match Imm26::new(((d >> 2) & 0x3ff_ffff) as u32) {
        Some(imm26) => Inst::B { link: false, imm26 },
        None => Inst::Nop,
    }
}

/// `B.cond` by a word offset given in words, taken mod 2^19.
pub fn bcond_words(cond: Cond, words: u64) -> Inst {
    match Imm19::new((words & 0x7_ffff) as u32) {
        Some(imm19) => Inst::BCond { cond, imm19 },
        None => Inst::Nop,
    }
}

/// `B.cond` by the word offset of `to − from` (bits 2..21, as the Lean `condField`).
pub fn bcond_to(cond: Cond, from: u64, to: u64) -> Inst {
    bcond_words(cond, to.wrapping_sub(from) >> 2)
}

/// The jump from `from` to `to`: `B` (near), or the far form.
pub fn jump_to(v: &mut Vec<Inst>, near: bool, from: u64, to: u64) {
    if near {
        v.push(b_to(from, to));
    } else {
        match (Imm2::new(0), Imm19::new(0)) {
            (Some(immlo), Some(immhi)) => v.push(Inst::Adr { page: false, immlo, immhi, rd: Gpr::X16 }),
            _ => v.push(Inst::Nop),
        }
        mov_const(v, Gpr::X17, to.wrapping_sub(from));
        v.push(add_sub_reg(Sf::X, false, false, Gpr::X17, Gpr::X16, Gpr::X16));
        v.push(Inst::BrReg { op: BrOp::Br, rn: Gpr::X16 });
    }
}

/// The negated condition.
pub fn neg_cond(c: Cond) -> Cond {
    match c {
        Cond::Eq => Cond::Ne,
        Cond::Ne => Cond::Eq,
        Cond::Hs => Cond::Lo,
        Cond::Lo => Cond::Hs,
        Cond::Mi => Cond::Pl,
        Cond::Pl => Cond::Mi,
        Cond::Vs => Cond::Vc,
        Cond::Vc => Cond::Vs,
        Cond::Hi => Cond::Ls,
        Cond::Ls => Cond::Hi,
        Cond::Ge => Cond::Lt,
        Cond::Lt => Cond::Ge,
        Cond::Gt => Cond::Le,
        Cond::Le => Cond::Gt,
        Cond::Al => Cond::Nv,
        Cond::Nv => Cond::Al,
    }
}

/// From `from`: to `t` if `cond`, else to `e`. Near: `B.cond t ; B e`. Far: `B.!cond` over the
/// first far jump, then a far jump to `t` and one to `e`.
pub fn branch2(v: &mut Vec<Inst>, near: bool, from: u64, cond: Cond, t: u64, e: u64) {
    if near {
        v.push(bcond_to(cond, from, t));
        v.push(b_to(from.wrapping_add(4), e));
    } else {
        let j = jump_len(false) as u64;
        v.push(bcond_words(neg_cond(cond), 1 + j));
        jump_to(v, false, from.wrapping_add(4), t);
        jump_to(v, false, from.wrapping_add(4 + 4 * j), e);
    }
}

/// The condition of a register-immediate branch.
pub fn imm_cond(op: RegImmOffsetOp) -> Cond {
    match op {
        RegImmOffsetOp::LoadImmJump => Cond::Al,
        RegImmOffsetOp::BranchEqImm => Cond::Eq,
        RegImmOffsetOp::BranchNeImm => Cond::Ne,
        RegImmOffsetOp::BranchLtUImm => Cond::Lo,
        RegImmOffsetOp::BranchLeUImm => Cond::Ls,
        RegImmOffsetOp::BranchGeUImm => Cond::Hs,
        RegImmOffsetOp::BranchGtUImm => Cond::Hi,
        RegImmOffsetOp::BranchLtSImm => Cond::Lt,
        RegImmOffsetOp::BranchLeSImm => Cond::Le,
        RegImmOffsetOp::BranchGeSImm => Cond::Ge,
        RegImmOffsetOp::BranchGtSImm => Cond::Gt,
    }
}

/// The condition of a two-register branch.
pub fn reg_cond(op: TwoRegOffsetOp) -> Cond {
    match op {
        TwoRegOffsetOp::BranchEq => Cond::Eq,
        TwoRegOffsetOp::BranchNe => Cond::Ne,
        TwoRegOffsetOp::BranchLtU => Cond::Lo,
        TwoRegOffsetOp::BranchLtS => Cond::Lt,
        TwoRegOffsetOp::BranchGeU => Cond::Hs,
        TwoRegOffsetOp::BranchGeS => Cond::Ge,
    }
}

/// The `else` arm of a static branch: the continuation, or the panic stub when jam-lean's
/// `branch` panics (then `target` is the panic stub, and both arms panic).
pub fn else_arm(cx: &EmitCtx) -> u64 {
    if cx.target == cx.stubs.panic {
        cx.stubs.panic
    } else {
        cx.cont
    }
}

/// djump on `Xr + y` (mod 2^32); `pre_x` is `Some((a, x))` for `load_imm_jump_ind`, whose write
/// φ_a := x happens after the address is read and before the jump decides.
pub fn emit_djump(v: &mut Vec<Inst>, cx: &EmitCtx, r: Gpr, y: u64, pre_x: Option<(Gpr, u64)>) {
    let near = cx.near;
    v.push(mov_wide(MovOp::Movz, Hw::H0, (y & 0xffff) as u16, Gpr::X14));
    v.push(mov_wide(MovOp::Movk, Hw::H1, ((y >> 16) & 0xffff) as u16, Gpr::X14));
    v.push(add_sub_reg(Sf::W, false, false, Gpr::X14, r, Gpr::X13));
    match pre_x {
        Some((a, x)) => mov_const(v, a, x),
        None => {}
    }
    let h = v.len() as u64;
    let halt_at = h + DJUMP_BODY as u64;
    let panic_at = halt_at + 3 + jump_len(near) as u64;
    // halt address 2^32 − 2^16
    v.push(mov_wide(MovOp::Movz, Hw::H1, 0xffff, Gpr::X14));
    v.push(cmp(Gpr::X13, Gpr::X14));
    v.push(bcond_words(Cond::Eq, halt_at - (h + 2)));
    // odd
    v.push(orr_shift(Shift::Lsr, Gpr::X14, Gpr::X13, 1));
    v.push(add_sub_reg(Sf::X, false, false, Gpr::X14, Gpr::X14, Gpr::X15));
    v.push(cmp(Gpr::X13, Gpr::X15));
    v.push(bcond_words(Cond::Ne, panic_at - (h + 6)));
    // k = a/2 − 1, range
    match Imm12::new(1) {
        Some(one) => v.push(Inst::AddSubImm {
            sf: Sf::X,
            sub: true,
            setflags: false,
            lsl12: false,
            imm12: one,
            rn: Gpr::X14,
            rd: Gpr::X14,
        }),
        None => v.push(Inst::Nop),
    }
    mov_const(v, Gpr::X15, cx.djump_len);
    v.push(cmp(Gpr::X14, Gpr::X15));
    v.push(bcond_words(Cond::Hs, panic_at - (h + 13)));
    // the table entry
    v.push(orr_shift(Shift::Lsl, Gpr::X14, Gpr::X14, 3));
    v.push(Inst::LdStReg {
        size: Size::X,
        op: LdStOp::Ldr,
        rm: Gpr::X14,
        ext: Extend::Lsl,
        scaled: false,
        rn: Gpr::X22,
        rt: Gpr::X16,
    });
    v.push(Inst::BrReg { op: BrOp::Br, rn: Gpr::X16 });
    // halt: kind 1, payload 0, ı = 0
    v.push(mov_wide(MovOp::Movz, Hw::H0, 1, Gpr::X13));
    v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X14));
    v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X15));
    jump_to(v, near, cx.at.wrapping_add(4 * (halt_at + 3)), cx.stubs.exit);
    // panic
    jump_to(v, near, cx.at.wrapping_add(4 * panic_at), cx.stubs.panic);
}

/// The template for `ins` (empty for rows this group does not emit).
pub fn emit(ins: &Instr, cx: &EmitCtx) -> Vec<Inst> {
    let mut v = Vec::new();
    let near = cx.near;
    let at = cx.at;
    match ins {
        Instr::NoArgs(op) => match op {
            NoArgsOp::Trap => jump_to(&mut v, near, at, cx.stubs.panic),
            NoArgsOp::Fallthrough => jump_to(&mut v, near, at, cx.target),
            // one step, then the next template (contiguous)
            NoArgsOp::Unlikely => v.push(mov_wide(MovOp::Movz, Hw::H0, 0, Gpr::X13)),
        },
        Instr::OneImm(OneImmOp::Ecalli, x) => {
            mov_const(&mut v, Gpr::X14, *x);
            v.push(mov_wide(MovOp::Movz, Hw::H0, 5, Gpr::X13));
            mov_const(&mut v, Gpr::X15, cx.i as u64);
            jump_to(&mut v, near, at.wrapping_add(36), cx.stubs.exit);
        }
        Instr::OneOffset(OneOffsetOp::Jump, _) => jump_to(&mut v, near, at, cx.target),
        Instr::RegImmOffset(op, a, x, _) => match op {
            RegImmOffsetOp::LoadImmJump => {
                mov_const(&mut v, reg(*a), *x);
                jump_to(&mut v, near, at.wrapping_add(16), cx.target);
            }
            _ => {
                mov_const(&mut v, Gpr::X14, *x);
                v.push(cmp(reg(*a), Gpr::X14));
                branch2(&mut v, near, at.wrapping_add(20), imm_cond(*op), cx.target, else_arm(cx));
            }
        },
        Instr::TwoRegOffset(op, a, b, _) => {
            v.push(cmp(reg(*a), reg(*b)));
            branch2(&mut v, near, at.wrapping_add(4), reg_cond(*op), cx.target, else_arm(cx));
        }
        Instr::RegImm(RegImmOp::JumpInd, a, y) => emit_djump(&mut v, cx, reg(*a), *y, None),
        Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, a, b, x, y) => {
            emit_djump(&mut v, cx, reg(*b), *y, Some((reg(*a), *x)))
        }
        _ => {}
    }
    v
}

#[cfg(test)]
mod tests;
