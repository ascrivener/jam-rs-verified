//! ALU templates (template group 2a): the ARM64 code for jam-lean's `threeRegAlu`, `twoRegAlu` and
//! `twoRegImmAlu` rows (GP v0.8.1 §A.5.9, §A.5.10, §A.5.13).
//!
//! Register assignment (lean-isa `RecompArm64/Target.lean`): PVM register φ_k is `Xk`; X13–X15
//! are scratch. A template is a straight-line body; the layout places the next instruction's
//! template right after it, so no branch is emitted, and the template does not depend on the
//! emit context.
//!
//! Every row's body mirrors the Lean function `Recomp.Arm64.aluBody` (lean-isa
//! `RecompArm64/Templates/Alu.lean`), whose correctness against jam-lean is
//! `Recomp.Arm64.alu_templateOKAsm`. `AluRows` covers every row of the group: the 83 ALU rows,
//! load_imm and load_imm_64. `Recomp.Arm64.alu_templateOK` proves this file emits that template.
//! Instructions outside the group get one NOP, unreachable through `templates::group`.

use crate::encode::{
    AddShift, Cond, CselOp, Gpr, Hw, Imm6, Inst, LogicOp, MovOp, RevOpc, Sf, Shift, ShiftVOp,
};
use crate::module::EmitCtx;
use jam_pvm::instr::{Instr, Reg, RegExtImmOp, RegImmOp, ThreeRegOp, TwoRegImmOp, TwoRegOp};

/// φ_k lives in `Xk`.
pub fn gpr(r: Reg) -> Gpr {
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

const S0: Gpr = Gpr::X13;
const S1: Gpr = Gpr::X14;
const S2: Gpr = Gpr::X15;
const ZR: Gpr = Gpr::R31;

fn add_reg(sf: Sf, sub: bool, setflags: bool, rd: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::AddSubReg { sf, sub, setflags, shift: AddShift::Lsl, rm, imm6: Imm6::ZERO, rn, rd }
}

fn logic(op: LogicOp, invert: bool, rd: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::LogicalReg { sf: Sf::X, op, invert, shift: Shift::Lsl, rm, imm6: Imm6::ZERO, rn, rd }
}

fn shiftv(sf: Sf, op: ShiftVOp, rd: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::ShiftV { sf, op, rm, rn, rd }
}

fn mul_add(sf: Sf, sub: bool, rd: Gpr, rn: Gpr, rm: Gpr, ra: Gpr) -> Inst {
    Inst::MulAdd { sf, sub, rm, ra, rn, rd }
}

fn csel(op: CselOp, rd: Gpr, rn: Gpr, rm: Gpr, cond: Cond) -> Inst {
    Inst::CondSel { sf: Sf::X, op, rm, cond, rn, rd }
}

fn movw(op: MovOp, hw: Hw, imm16: u16, rd: Gpr) -> Inst {
    Inst::MovWide { sf: Sf::X, op, hw, imm16, rd }
}

/// `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`).
fn cmp(rn: Gpr, rm: Gpr) -> Inst {
    add_reg(Sf::X, true, true, ZR, rn, rm)
}

/// The 64-bit constant `v` in `rd`: MOVZ then three MOVK (Lean `movConst`).
fn mov_const(out: &mut Vec<Inst>, rd: Gpr, v: u64) {
    out.push(movw(MovOp::Movz, Hw::H0, (v & 0xffff) as u16, rd));
    out.push(movw(MovOp::Movk, Hw::H1, ((v >> 16) & 0xffff) as u16, rd));
    out.push(movw(MovOp::Movk, Hw::H2, ((v >> 32) & 0xffff) as u16, rd));
    out.push(movw(MovOp::Movk, Hw::H3, ((v >> 48) & 0xffff) as u16, rd));
}

/// Sign-extend bit 31 of X13 into `rd`: `MOVZ X14, #32; LSLV X13, X13, X14; ASRV rd, X13, X14`
/// (Lean `sext32Tail`).
fn sext32_tail(out: &mut Vec<Inst>, rd: Gpr) {
    out.push(movw(MovOp::Movz, Hw::H0, 32, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lslv, S0, S0, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Asrv, rd, S0, S1));
}

/// The three-register body on machine registers (Lean `body3 op ra rb rd`).
pub fn body3(out: &mut Vec<Inst>, op: ThreeRegOp, ra: Gpr, rb: Gpr, rd: Gpr) {
    match op {
        ThreeRegOp::Add64 => out.push(add_reg(Sf::X, false, false, rd, ra, rb)),
        ThreeRegOp::Sub64 => out.push(add_reg(Sf::X, true, false, rd, ra, rb)),
        ThreeRegOp::Mul64 => out.push(mul_add(Sf::X, false, rd, ra, rb, ZR)),
        ThreeRegOp::And => out.push(logic(LogicOp::And, false, rd, ra, rb)),
        ThreeRegOp::AndInv => out.push(logic(LogicOp::And, true, rd, ra, rb)),
        ThreeRegOp::Or => out.push(logic(LogicOp::Orr, false, rd, ra, rb)),
        ThreeRegOp::OrInv => out.push(logic(LogicOp::Orr, true, rd, ra, rb)),
        ThreeRegOp::Xor => out.push(logic(LogicOp::Eor, false, rd, ra, rb)),
        ThreeRegOp::Xnor => out.push(logic(LogicOp::Eor, true, rd, ra, rb)),
        ThreeRegOp::ShloL64 => out.push(shiftv(Sf::X, ShiftVOp::Lslv, rd, ra, rb)),
        ThreeRegOp::ShloR64 => out.push(shiftv(Sf::X, ShiftVOp::Lsrv, rd, ra, rb)),
        ThreeRegOp::SharR64 => out.push(shiftv(Sf::X, ShiftVOp::Asrv, rd, ra, rb)),
        ThreeRegOp::RotR64 => out.push(shiftv(Sf::X, ShiftVOp::Rorv, rd, ra, rb)),
        ThreeRegOp::RotL64 => {
            out.push(add_reg(Sf::X, true, false, S0, ZR, rb));
            out.push(shiftv(Sf::X, ShiftVOp::Rorv, rd, ra, S0));
        }
        ThreeRegOp::CmovIz => {
            out.push(cmp(rb, ZR));
            out.push(csel(CselOp::Csel, rd, ra, rd, Cond::Eq));
        }
        ThreeRegOp::CmovNz => {
            out.push(cmp(rb, ZR));
            out.push(csel(CselOp::Csel, rd, ra, rd, Cond::Ne));
        }
        ThreeRegOp::MaxU => {
            out.push(cmp(ra, rb));
            out.push(csel(CselOp::Csel, rd, ra, rb, Cond::Hs));
        }
        ThreeRegOp::MinU => {
            out.push(cmp(ra, rb));
            out.push(csel(CselOp::Csel, rd, ra, rb, Cond::Lo));
        }
        ThreeRegOp::Max => {
            out.push(cmp(ra, rb));
            out.push(csel(CselOp::Csel, rd, ra, rb, Cond::Ge));
        }
        ThreeRegOp::Min => {
            out.push(cmp(ra, rb));
            out.push(csel(CselOp::Csel, rd, ra, rb, Cond::Lt));
        }
        ThreeRegOp::SetLtU => {
            out.push(cmp(ra, rb));
            out.push(movw(MovOp::Movz, Hw::H0, 1, S0));
            out.push(csel(CselOp::Csel, rd, S0, ZR, Cond::Lo));
        }
        ThreeRegOp::SetLtS => {
            out.push(cmp(ra, rb));
            out.push(movw(MovOp::Movz, Hw::H0, 1, S0));
            out.push(csel(CselOp::Csel, rd, S0, ZR, Cond::Lt));
        }
        ThreeRegOp::Add32 => {
            out.push(add_reg(Sf::X, false, false, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::Sub32 => {
            out.push(add_reg(Sf::X, true, false, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::Mul32 => {
            out.push(mul_add(Sf::X, false, S0, ra, rb, ZR));
            sext32_tail(out, rd);
        }
        ThreeRegOp::ShloL32 => {
            out.push(shiftv(Sf::W, ShiftVOp::Lslv, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::ShloR32 => {
            out.push(shiftv(Sf::W, ShiftVOp::Lsrv, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::SharR32 => {
            out.push(shiftv(Sf::W, ShiftVOp::Asrv, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::RotR32 => {
            out.push(shiftv(Sf::W, ShiftVOp::Rorv, S0, ra, rb));
            sext32_tail(out, rd);
        }
        ThreeRegOp::DivU64 => {
            out.push(Inst::Div { sf: Sf::X, signed: false, rm: rb, rn: ra, rd: S0 });
            out.push(cmp(rb, ZR));
            out.push(csel(CselOp::Csinv, rd, S0, ZR, Cond::Ne));
        }
        ThreeRegOp::DivS64 => {
            out.push(Inst::Div { sf: Sf::X, signed: true, rm: rb, rn: ra, rd: S0 });
            out.push(cmp(rb, ZR));
            out.push(csel(CselOp::Csinv, rd, S0, ZR, Cond::Ne));
        }
        ThreeRegOp::RemU64 => {
            out.push(Inst::Div { sf: Sf::X, signed: false, rm: rb, rn: ra, rd: S0 });
            out.push(mul_add(Sf::X, true, rd, S0, rb, ra));
        }
        ThreeRegOp::RemS64 => {
            out.push(Inst::Div { sf: Sf::X, signed: true, rm: rb, rn: ra, rd: S0 });
            out.push(mul_add(Sf::X, true, rd, S0, rb, ra));
        }
        // ---- Not yet proved (outside `AluRows` in lean-isa). ----
        ThreeRegOp::RotL32 => {
            out.push(add_reg(Sf::X, true, false, S2, ZR, rb));
            out.push(shiftv(Sf::W, ShiftVOp::Rorv, S0, ra, S2));
            sext32_tail(out, rd);
        }
        ThreeRegOp::DivU32 => div32(out, false, ra, rb, rd),
        ThreeRegOp::DivS32 => div32(out, true, ra, rb, rd),
        ThreeRegOp::RemU32 => rem32(out, false, ra, rb, rd),
        ThreeRegOp::RemS32 => rem32(out, true, ra, rb, rd),
        ThreeRegOp::MulUpperUU => out.push(Inst::MulHigh { signed: false, rm: rb, rn: ra, rd }),
        ThreeRegOp::MulUpperSS => out.push(Inst::MulHigh { signed: true, rm: rb, rn: ra, rd }),
        ThreeRegOp::MulUpperSU => {
            // signed × unsigned: SMULH, plus φ_A when φ_B has its top bit set.
            out.push(Inst::MulHigh { signed: true, rm: rb, rn: ra, rd: S0 });
            out.push(cmp(rb, ZR));
            out.push(csel(CselOp::Csel, S1, ra, ZR, Cond::Lt));
            out.push(add_reg(Sf::X, false, false, rd, S0, S1));
        }
    }
}

/// 32-bit divide (Lean `nat_div32`): `{U,S}DIV W13`, sign-extend, then all ones if φ_B mod 2^32 = 0.
fn div32(out: &mut Vec<Inst>, signed: bool, ra: Gpr, rb: Gpr, rd: Gpr) {
    out.push(Inst::Div { sf: Sf::W, signed, rm: rb, rn: ra, rd: S0 });
    out.push(movw(MovOp::Movz, Hw::H0, 32, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lslv, S0, S0, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Asrv, S0, S0, S1));
    out.push(add_reg(Sf::W, true, true, ZR, rb, ZR));
    out.push(csel(CselOp::Csinv, rd, S0, ZR, Cond::Ne));
}

/// 32-bit remainder (Lean `pre_rem32`): `{U,S}DIV W13; MSUB W13`, then sign-extend.
fn rem32(out: &mut Vec<Inst>, signed: bool, ra: Gpr, rb: Gpr, rd: Gpr) {
    out.push(Inst::Div { sf: Sf::W, signed, rm: rb, rn: ra, rd: S0 });
    out.push(mul_add(Sf::W, true, S0, S0, rb, ra));
    sext32_tail(out, rd);
}

/// Count set bits of X13 into `rd` (SWAR; Lean `popList`, `swar_toNat`). Clobbers X13–X15.
fn popcount_x13(out: &mut Vec<Inst>, rd: Gpr) {
    out.push(movw(MovOp::Movz, Hw::H0, 1, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lsrv, S2, S0, S1));
    mov_const(out, S1, 0x5555_5555_5555_5555);
    out.push(logic(LogicOp::And, false, S2, S2, S1));
    out.push(add_reg(Sf::X, true, false, S0, S0, S2));
    out.push(movw(MovOp::Movz, Hw::H0, 2, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lsrv, S2, S0, S1));
    mov_const(out, S1, 0x3333_3333_3333_3333);
    out.push(logic(LogicOp::And, false, S2, S2, S1));
    out.push(logic(LogicOp::And, false, S0, S0, S1));
    out.push(add_reg(Sf::X, false, false, S0, S0, S2));
    out.push(movw(MovOp::Movz, Hw::H0, 4, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lsrv, S2, S0, S1));
    out.push(add_reg(Sf::X, false, false, S0, S0, S2));
    mov_const(out, S1, 0x0f0f_0f0f_0f0f_0f0f);
    out.push(logic(LogicOp::And, false, S0, S0, S1));
    mov_const(out, S1, 0x0101_0101_0101_0101);
    out.push(mul_add(Sf::X, false, S0, S0, S1, ZR));
    out.push(movw(MovOp::Movz, Hw::H0, 56, S1));
    out.push(shiftv(Sf::X, ShiftVOp::Lsrv, rd, S0, S1));
}

/// The two-register body (`twoReg op d a`).
pub fn body2(out: &mut Vec<Inst>, op: TwoRegOp, rd: Gpr, ra: Gpr) {
    match op {
        TwoRegOp::MoveReg => out.push(logic(LogicOp::Orr, false, rd, ZR, ra)),
        TwoRegOp::ZeroExtend16 => {
            out.push(movw(MovOp::Movz, Hw::H0, 0xffff, S0));
            out.push(logic(LogicOp::And, false, rd, ra, S0));
        }
        TwoRegOp::SignExtend8 => {
            out.push(movw(MovOp::Movz, Hw::H0, 56, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Lslv, S0, ra, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Asrv, rd, S0, S1));
        }
        TwoRegOp::SignExtend16 => {
            out.push(movw(MovOp::Movz, Hw::H0, 48, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Lslv, S0, ra, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Asrv, rd, S0, S1));
        }
        // ---- Not yet proved (outside `AluRows` in lean-isa). ----
        TwoRegOp::ReverseBytes => out.push(Inst::Rev { sf: Sf::X, opc: RevOpc::Rev64, rn: ra, rd }),
        TwoRegOp::LeadingZeroBits64 => out.push(Inst::Clz { sf: Sf::X, rn: ra, rd }),
        TwoRegOp::LeadingZeroBits32 => out.push(Inst::Clz { sf: Sf::W, rn: ra, rd }),
        TwoRegOp::TrailingZeroBits64 => {
            out.push(Inst::Rbit { sf: Sf::X, rn: ra, rd: S0 });
            out.push(Inst::Clz { sf: Sf::X, rn: S0, rd });
        }
        TwoRegOp::TrailingZeroBits32 => {
            out.push(Inst::Rbit { sf: Sf::W, rn: ra, rd: S0 });
            out.push(Inst::Clz { sf: Sf::W, rn: S0, rd });
        }
        TwoRegOp::CountSetBits64 => {
            out.push(logic(LogicOp::Orr, false, S0, ZR, ra));
            popcount_x13(out, rd);
        }
        TwoRegOp::CountSetBits32 => {
            out.push(movw(MovOp::Movz, Hw::H0, 32, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Lslv, S0, ra, S1));
            out.push(shiftv(Sf::X, ShiftVOp::Lsrv, S0, S0, S1));
            popcount_x13(out, rd);
        }
    }
}

/// How a two-register-immediate row reads as a three-register row (Lean `Spec.Pvm.immMap`):
/// `Some((op', swapped))`, where `swapped` puts the immediate first. `None` for loads and stores.
pub fn imm_map(op: TwoRegImmOp) -> Option<(ThreeRegOp, bool)> {
    match op {
        TwoRegImmOp::AddImm32 => Some((ThreeRegOp::Add32, false)),
        TwoRegImmOp::AndImm => Some((ThreeRegOp::And, false)),
        TwoRegImmOp::XorImm => Some((ThreeRegOp::Xor, false)),
        TwoRegImmOp::OrImm => Some((ThreeRegOp::Or, false)),
        TwoRegImmOp::MulImm32 => Some((ThreeRegOp::Mul32, false)),
        TwoRegImmOp::SetLtUImm => Some((ThreeRegOp::SetLtU, false)),
        TwoRegImmOp::SetLtSImm => Some((ThreeRegOp::SetLtS, false)),
        TwoRegImmOp::ShloLImm32 => Some((ThreeRegOp::ShloL32, false)),
        TwoRegImmOp::ShloRImm32 => Some((ThreeRegOp::ShloR32, false)),
        TwoRegImmOp::SharRImm32 => Some((ThreeRegOp::SharR32, false)),
        TwoRegImmOp::NegAddImm32 => Some((ThreeRegOp::Sub32, true)),
        TwoRegImmOp::SetGtUImm => Some((ThreeRegOp::SetLtU, true)),
        TwoRegImmOp::SetGtSImm => Some((ThreeRegOp::SetLtS, true)),
        TwoRegImmOp::ShloLImmAlt32 => Some((ThreeRegOp::ShloL32, true)),
        TwoRegImmOp::ShloRImmAlt32 => Some((ThreeRegOp::ShloR32, true)),
        TwoRegImmOp::SharRImmAlt32 => Some((ThreeRegOp::SharR32, true)),
        TwoRegImmOp::CmovIzImm => Some((ThreeRegOp::CmovIz, true)),
        TwoRegImmOp::CmovNzImm => Some((ThreeRegOp::CmovNz, true)),
        TwoRegImmOp::AddImm64 => Some((ThreeRegOp::Add64, false)),
        TwoRegImmOp::MulImm64 => Some((ThreeRegOp::Mul64, false)),
        TwoRegImmOp::ShloLImm64 => Some((ThreeRegOp::ShloL64, false)),
        TwoRegImmOp::ShloRImm64 => Some((ThreeRegOp::ShloR64, false)),
        TwoRegImmOp::SharRImm64 => Some((ThreeRegOp::SharR64, false)),
        TwoRegImmOp::NegAddImm64 => Some((ThreeRegOp::Sub64, true)),
        TwoRegImmOp::ShloLImmAlt64 => Some((ThreeRegOp::ShloL64, true)),
        TwoRegImmOp::ShloRImmAlt64 => Some((ThreeRegOp::ShloR64, true)),
        TwoRegImmOp::SharRImmAlt64 => Some((ThreeRegOp::SharR64, true)),
        TwoRegImmOp::RotR64Imm => Some((ThreeRegOp::RotR64, false)),
        TwoRegImmOp::RotR64ImmAlt => Some((ThreeRegOp::RotR64, true)),
        TwoRegImmOp::RotR32Imm => Some((ThreeRegOp::RotR32, false)),
        TwoRegImmOp::RotR32ImmAlt => Some((ThreeRegOp::RotR32, true)),
        _ => None,
    }
}

/// The template body for `ins` (Lean `aluBody` on the proved rows). A single NOP for
/// instructions outside this group, so a template is never empty.
pub fn body(ins: &Instr) -> Vec<Inst> {
    let mut out = Vec::new();
    match *ins {
        Instr::ThreeReg(op, a, b, d) => body3(&mut out, op, gpr(a), gpr(b), gpr(d)),
        Instr::TwoReg(op, d, a) => body2(&mut out, op, gpr(d), gpr(a)),
        Instr::TwoRegImm(op, a, b, x) => match imm_map(op) {
            Some((op3, false)) => {
                mov_const(&mut out, S1, x);
                body3(&mut out, op3, gpr(b), S1, gpr(a));
            }
            Some((op3, true)) => {
                mov_const(&mut out, S1, x);
                body3(&mut out, op3, S1, gpr(b), gpr(a));
            }
            None => out.push(Inst::Nop),
        },
        // φ_A := ν_X (load_imm, load_imm_64; Lean `loadImm_template`).
        Instr::RegImm(RegImmOp::LoadImm, a, x) => mov_const(&mut out, gpr(a), x),
        Instr::RegExtImm(RegExtImmOp::LoadImm64, a, x) => mov_const(&mut out, gpr(a), x),
        // Not dispatched to this group (`templates::group`); a template is never empty.
        _ => out.push(Inst::Nop),
    }
    out
}

/// Instruction count of the template for `ins`. It does not depend on `near`.
pub fn len(ins: &Instr, _near: bool) -> usize {
    body(ins).len()
}

/// The template for `ins`: its body (falls through to the next index's template).
pub fn emit(ins: &Instr, _cx: &EmitCtx) -> Vec<Inst> {
    body(ins)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::encode;
    use jam_pvm::instr::Reg;

    /// Every covered row emits a non-empty body whose instructions all encode.
    #[test]
    fn bodies_encode() {
        let ops3 = [
            ThreeRegOp::Add64, ThreeRegOp::Sub64, ThreeRegOp::Mul64, ThreeRegOp::And,
            ThreeRegOp::Xnor, ThreeRegOp::RotL64, ThreeRegOp::CmovIz, ThreeRegOp::SetLtS,
            ThreeRegOp::Add32, ThreeRegOp::ShloL32, ThreeRegOp::DivS64, ThreeRegOp::RemU64,
            ThreeRegOp::MulUpperSU, ThreeRegOp::DivU32, ThreeRegOp::RemS32, ThreeRegOp::RotL32,
        ];
        for op in ops3 {
            let b = body(&Instr::ThreeReg(op, Reg::R1, Reg::R2, Reg::R3));
            assert!(!b.is_empty());
            for x in &b {
                let _ = encode(x);
            }
        }
        let b = body(&Instr::TwoRegImm(TwoRegImmOp::NegAddImm64, Reg::R4, Reg::R5, 0xdead_beef));
        assert_eq!(b.len(), 5);
        let b = body(&Instr::TwoReg(TwoRegOp::CountSetBits64, Reg::R0, Reg::R12));
        assert!(!b.is_empty());
    }
}
