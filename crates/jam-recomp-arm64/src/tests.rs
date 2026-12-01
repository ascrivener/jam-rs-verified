//! Tests of the encoder.
//!
//! `llvm_mc_agrees`: an independent cross-check. Every case is assembled by LLVM's assembler
//! (`llvm-mc -triple=aarch64 -show-encoding`) and its bytes compared with `encode_le`. Each mnemonic
//! family and each value of each enum field appears at least once. The test fails if no `llvm-mc`
//! is found (CI installs it).

use crate::encode::*;
use std::process::Command;

fn i6(v: u32) -> Imm6 {
    Imm6::new(v).unwrap()
}
fn i12(v: u32) -> Imm12 {
    Imm12::new(v).unwrap()
}
fn i19(v: u32) -> Imm19 {
    Imm19::new(v).unwrap()
}
fn i26(v: u32) -> Imm26 {
    Imm26::new(v).unwrap()
}

use Gpr::*;

/// (instruction, assembly). Branch targets are written as offsets from the instruction (llvm-mc
/// reads `#imm` as a pc-relative byte offset for B/BL/B.cond/CBZ/ADR, and as a page offset × 4096
/// for ADRP).
fn cases() -> Vec<(Inst, &'static str)> {
    vec![
        // add/sub immediate
        (
            Inst::AddSubImm {
                sf: Sf::X,
                sub: false,
                setflags: false,
                lsl12: false,
                imm12: i12(1),
                rn: X1,
                rd: X0,
            },
            "add x0, x1, #1",
        ),
        (
            Inst::AddSubImm {
                sf: Sf::W,
                sub: true,
                setflags: false,
                lsl12: true,
                imm12: i12(4095),
                rn: X3,
                rd: X2,
            },
            "sub w2, w3, #4095, lsl #12",
        ),
        (
            Inst::AddSubImm {
                sf: Sf::X,
                sub: true,
                setflags: true,
                lsl12: false,
                imm12: i12(7),
                rn: X5,
                rd: R31,
            },
            "cmp x5, #7",
        ),
        (
            Inst::AddSubImm {
                sf: Sf::X,
                sub: false,
                setflags: true,
                lsl12: false,
                imm12: i12(0),
                rn: R31,
                rd: X4,
            },
            "adds x4, sp, #0",
        ),
        (
            Inst::AddSubImm {
                sf: Sf::X,
                sub: false,
                setflags: false,
                lsl12: false,
                imm12: i12(0x123),
                rn: X16,
                rd: X16,
            },
            "add x16, x16, #0x123",
        ),
        // add/sub shifted register
        (
            Inst::AddSubReg {
                sf: Sf::X,
                sub: false,
                setflags: false,
                shift: AddShift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "add x0, x1, x2",
        ),
        (
            Inst::AddSubReg {
                sf: Sf::W,
                sub: true,
                setflags: false,
                shift: AddShift::Lsr,
                rm: X9,
                imm6: i6(31),
                rn: X8,
                rd: X7,
            },
            "sub w7, w8, w9, lsr #31",
        ),
        (
            Inst::AddSubReg {
                sf: Sf::X,
                sub: true,
                setflags: true,
                shift: AddShift::Asr,
                rm: X12,
                imm6: i6(63),
                rn: X11,
                rd: X10,
            },
            "subs x10, x11, x12, asr #63",
        ),
        (
            Inst::AddSubReg {
                sf: Sf::X,
                sub: false,
                setflags: true,
                shift: AddShift::Lsl,
                rm: X30,
                imm6: i6(1),
                rn: X29,
                rd: R31,
            },
            "cmn x29, x30, lsl #1",
        ),
        // logical shifted register
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::And,
                invert: false,
                shift: Shift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "and x0, x1, x2",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Orr,
                invert: false,
                shift: Shift::Lsr,
                rm: X2,
                imm6: i6(3),
                rn: X1,
                rd: X0,
            },
            "orr x0, x1, x2, lsr #3",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::W,
                op: LogicOp::Eor,
                invert: false,
                shift: Shift::Asr,
                rm: X2,
                imm6: i6(5),
                rn: X1,
                rd: X0,
            },
            "eor w0, w1, w2, asr #5",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Ands,
                invert: false,
                shift: Shift::Ror,
                rm: X2,
                imm6: i6(7),
                rn: X1,
                rd: X0,
            },
            "ands x0, x1, x2, ror #7",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::And,
                invert: true,
                shift: Shift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "bic x0, x1, x2",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Orr,
                invert: true,
                shift: Shift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "orn x0, x1, x2",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Eor,
                invert: true,
                shift: Shift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "eon x0, x1, x2",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Ands,
                invert: true,
                shift: Shift::Lsl,
                rm: X2,
                imm6: i6(0),
                rn: X1,
                rd: X0,
            },
            "bics x0, x1, x2",
        ),
        (
            Inst::LogicalReg {
                sf: Sf::X,
                op: LogicOp::Orr,
                invert: false,
                shift: Shift::Lsl,
                rm: X5,
                imm6: i6(0),
                rn: R31,
                rd: X4,
            },
            "mov x4, x5",
        ),
        // logical immediate: 0xff (N=1 immr=0 imms=7), 0x1 in 32 bits (N=0 immr=0 imms=0)
        (
            Inst::LogicalImm {
                sf: Sf::X,
                op: LogicOp::And,
                n: true,
                immr: i6(0),
                imms: i6(7),
                rn: X1,
                rd: X0,
            },
            "and x0, x1, #0xff",
        ),
        (
            Inst::LogicalImm {
                sf: Sf::W,
                op: LogicOp::Orr,
                n: false,
                immr: i6(0),
                imms: i6(0),
                rn: X1,
                rd: X0,
            },
            "orr w0, w1, #0x1",
        ),
        (
            Inst::LogicalImm {
                sf: Sf::X,
                op: LogicOp::Eor,
                n: true,
                immr: i6(1),
                imms: i6(0),
                rn: X1,
                rd: X0,
            },
            "eor x0, x1, #0x8000000000000000",
        ),
        (
            Inst::LogicalImm {
                sf: Sf::X,
                op: LogicOp::Ands,
                n: true,
                immr: i6(0),
                imms: i6(0),
                rn: X1,
                rd: R31,
            },
            "tst x1, #0x1",
        ),
        // variable shifts
        (
            Inst::ShiftV {
                sf: Sf::X,
                op: ShiftVOp::Lslv,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "lsl x0, x1, x2",
        ),
        (
            Inst::ShiftV {
                sf: Sf::W,
                op: ShiftVOp::Lsrv,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "lsr w0, w1, w2",
        ),
        (
            Inst::ShiftV {
                sf: Sf::X,
                op: ShiftVOp::Asrv,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "asr x0, x1, x2",
        ),
        (
            Inst::ShiftV {
                sf: Sf::X,
                op: ShiftVOp::Rorv,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "ror x0, x1, x2",
        ),
        // divide
        (
            Inst::Div {
                sf: Sf::X,
                signed: false,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "udiv x0, x1, x2",
        ),
        (
            Inst::Div {
                sf: Sf::W,
                signed: true,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "sdiv w0, w1, w2",
        ),
        // multiply
        (
            Inst::MulAdd {
                sf: Sf::X,
                sub: false,
                rm: X2,
                ra: X3,
                rn: X1,
                rd: X0,
            },
            "madd x0, x1, x2, x3",
        ),
        (
            Inst::MulAdd {
                sf: Sf::W,
                sub: true,
                rm: X2,
                ra: X3,
                rn: X1,
                rd: X0,
            },
            "msub w0, w1, w2, w3",
        ),
        (
            Inst::MulAdd {
                sf: Sf::X,
                sub: false,
                rm: X2,
                ra: R31,
                rn: X1,
                rd: X0,
            },
            "mul x0, x1, x2",
        ),
        (
            Inst::MulHigh {
                signed: false,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "umulh x0, x1, x2",
        ),
        (
            Inst::MulHigh {
                signed: true,
                rm: X2,
                rn: X1,
                rd: X0,
            },
            "smulh x0, x1, x2",
        ),
        // one source
        (
            Inst::Rbit {
                sf: Sf::X,
                rn: X1,
                rd: X0,
            },
            "rbit x0, x1",
        ),
        (
            Inst::Rbit {
                sf: Sf::W,
                rn: X1,
                rd: X0,
            },
            "rbit w0, w1",
        ),
        (
            Inst::Clz {
                sf: Sf::X,
                rn: X1,
                rd: X0,
            },
            "clz x0, x1",
        ),
        (
            Inst::Clz {
                sf: Sf::W,
                rn: X1,
                rd: X0,
            },
            "clz w0, w1",
        ),
        (
            Inst::Rev {
                sf: Sf::X,
                opc: RevOpc::Rev64,
                rn: X1,
                rd: X0,
            },
            "rev x0, x1",
        ),
        (
            Inst::Rev {
                sf: Sf::W,
                opc: RevOpc::Rev32,
                rn: X1,
                rd: X0,
            },
            "rev w0, w1",
        ),
        (
            Inst::Rev {
                sf: Sf::X,
                opc: RevOpc::Rev32,
                rn: X1,
                rd: X0,
            },
            "rev32 x0, x1",
        ),
        (
            Inst::Rev {
                sf: Sf::X,
                opc: RevOpc::Rev16,
                rn: X1,
                rd: X0,
            },
            "rev16 x0, x1",
        ),
        // conditional select, every condition
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Eq,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, eq",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csinc,
                rm: X2,
                cond: Cond::Ne,
                rn: X1,
                rd: X0,
            },
            "csinc x0, x1, x2, ne",
        ),
        (
            Inst::CondSel {
                sf: Sf::W,
                op: CselOp::Csinv,
                rm: X2,
                cond: Cond::Hs,
                rn: X1,
                rd: X0,
            },
            "csinv w0, w1, w2, hs",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csneg,
                rm: X2,
                cond: Cond::Lo,
                rn: X1,
                rd: X0,
            },
            "csneg x0, x1, x2, lo",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Mi,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, mi",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Pl,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, pl",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Vs,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, vs",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Vc,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, vc",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Hi,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, hi",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Ls,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, ls",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Ge,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, ge",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Lt,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, lt",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Gt,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, gt",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Le,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, le",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Al,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, al",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csel,
                rm: X2,
                cond: Cond::Nv,
                rn: X1,
                rd: X0,
            },
            "csel x0, x1, x2, nv",
        ),
        (
            Inst::CondSel {
                sf: Sf::X,
                op: CselOp::Csinc,
                rm: R31,
                cond: Cond::Ne,
                rn: R31,
                rd: X0,
            },
            "cset x0, eq",
        ),
        // move wide
        (
            Inst::MovWide {
                sf: Sf::X,
                op: MovOp::Movz,
                hw: Hw::H0,
                imm16: 0xbeef,
                rd: X0,
            },
            "movz x0, #0xbeef",
        ),
        (
            Inst::MovWide {
                sf: Sf::X,
                op: MovOp::Movk,
                hw: Hw::H1,
                imm16: 0xdead,
                rd: X0,
            },
            "movk x0, #0xdead, lsl #16",
        ),
        (
            Inst::MovWide {
                sf: Sf::X,
                op: MovOp::Movk,
                hw: Hw::H2,
                imm16: 0xffff,
                rd: X0,
            },
            "movk x0, #0xffff, lsl #32",
        ),
        (
            Inst::MovWide {
                sf: Sf::X,
                op: MovOp::Movk,
                hw: Hw::H3,
                imm16: 1,
                rd: X0,
            },
            "movk x0, #0x1, lsl #48",
        ),
        (
            Inst::MovWide {
                sf: Sf::W,
                op: MovOp::Movn,
                hw: Hw::H0,
                imm16: 5,
                rd: X3,
            },
            "movn w3, #5",
        ),
        // bitfield
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Ubfm,
                n: true,
                immr: i6(60),
                imms: i6(59),
                rn: X1,
                rd: X0,
            },
            "lsl x0, x1, #4",
        ),
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Ubfm,
                n: true,
                immr: i6(4),
                imms: i6(63),
                rn: X1,
                rd: X0,
            },
            "lsr x0, x1, #4",
        ),
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Sbfm,
                n: true,
                immr: i6(4),
                imms: i6(63),
                rn: X1,
                rd: X0,
            },
            "asr x0, x1, #4",
        ),
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Sbfm,
                n: true,
                immr: i6(0),
                imms: i6(7),
                rn: X1,
                rd: X0,
            },
            "sxtb x0, w1",
        ),
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Sbfm,
                n: true,
                immr: i6(0),
                imms: i6(15),
                rn: X1,
                rd: X0,
            },
            "sxth x0, w1",
        ),
        (
            Inst::Bitfield {
                sf: Sf::X,
                op: BfOp::Sbfm,
                n: true,
                immr: i6(0),
                imms: i6(31),
                rn: X1,
                rd: X0,
            },
            "sxtw x0, w1",
        ),
        (
            Inst::Bitfield {
                sf: Sf::W,
                op: BfOp::Ubfm,
                n: false,
                immr: i6(0),
                imms: i6(7),
                rn: X1,
                rd: X0,
            },
            "uxtb w0, w1",
        ),
        (
            Inst::Bitfield {
                sf: Sf::W,
                op: BfOp::Ubfm,
                n: false,
                immr: i6(0),
                imms: i6(15),
                rn: X1,
                rd: X0,
            },
            "uxth w0, w1",
        ),
        // extract
        (
            Inst::Extr {
                sf: Sf::X,
                n: true,
                rm: X2,
                imms: i6(8),
                rn: X1,
                rd: X0,
            },
            "extr x0, x1, x2, #8",
        ),
        (
            Inst::Extr {
                sf: Sf::X,
                n: true,
                rm: X1,
                imms: i6(63),
                rn: X1,
                rd: X0,
            },
            "ror x0, x1, #63",
        ),
        (
            Inst::Extr {
                sf: Sf::W,
                n: false,
                rm: X2,
                imms: i6(3),
                rn: X1,
                rd: X0,
            },
            "extr w0, w1, w2, #3",
        ),
        // loads and stores, unsigned immediate
        (
            Inst::LdStImm {
                size: Size::B,
                op: LdStOp::Str,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "strb w1, [x2, #1]",
        ),
        (
            Inst::LdStImm {
                size: Size::H,
                op: LdStOp::Str,
                imm12: i12(2),
                rn: X2,
                rt: X1,
            },
            "strh w1, [x2, #4]",
        ),
        (
            Inst::LdStImm {
                size: Size::W,
                op: LdStOp::Str,
                imm12: i12(3),
                rn: X2,
                rt: X1,
            },
            "str w1, [x2, #12]",
        ),
        (
            Inst::LdStImm {
                size: Size::X,
                op: LdStOp::Str,
                imm12: i12(4095),
                rn: R31,
                rt: X1,
            },
            "str x1, [sp, #32760]",
        ),
        (
            Inst::LdStImm {
                size: Size::B,
                op: LdStOp::Ldr,
                imm12: i12(0),
                rn: X2,
                rt: X1,
            },
            "ldrb w1, [x2]",
        ),
        (
            Inst::LdStImm {
                size: Size::H,
                op: LdStOp::Ldr,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "ldrh w1, [x2, #2]",
        ),
        (
            Inst::LdStImm {
                size: Size::W,
                op: LdStOp::Ldr,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "ldr w1, [x2, #4]",
        ),
        (
            Inst::LdStImm {
                size: Size::X,
                op: LdStOp::Ldr,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "ldr x1, [x2, #8]",
        ),
        (
            Inst::LdStImm {
                size: Size::B,
                op: LdStOp::Ldrs,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "ldrsb x1, [x2, #1]",
        ),
        (
            Inst::LdStImm {
                size: Size::H,
                op: LdStOp::Ldrs,
                imm12: i12(1),
                rn: X2,
                rt: X1,
            },
            "ldrsh x1, [x2, #2]",
        ),
        (
            Inst::LdStImm {
                size: Size::W,
                op: LdStOp::Ldrs,
                imm12: i12(2),
                rn: X2,
                rt: X1,
            },
            "ldrsw x1, [x2, #8]",
        ),
        // loads and stores, register offset
        (
            Inst::LdStReg {
                size: Size::B,
                op: LdStOp::Ldr,
                rm: X3,
                ext: Extend::Uxtw,
                scaled: false,
                rn: X2,
                rt: X1,
            },
            "ldrb w1, [x2, w3, uxtw]",
        ),
        (
            Inst::LdStReg {
                size: Size::H,
                op: LdStOp::Str,
                rm: X3,
                ext: Extend::Lsl,
                scaled: true,
                rn: X2,
                rt: X1,
            },
            "strh w1, [x2, x3, lsl #1]",
        ),
        (
            Inst::LdStReg {
                size: Size::W,
                op: LdStOp::Ldrs,
                rm: X3,
                ext: Extend::Sxtw,
                scaled: false,
                rn: X2,
                rt: X1,
            },
            "ldrsw x1, [x2, w3, sxtw]",
        ),
        (
            Inst::LdStReg {
                size: Size::X,
                op: LdStOp::Ldr,
                rm: X3,
                ext: Extend::Sxtx,
                scaled: true,
                rn: X2,
                rt: X1,
            },
            "ldr x1, [x2, x3, sxtx #3]",
        ),
        (
            Inst::LdStReg {
                size: Size::X,
                op: LdStOp::Str,
                rm: X3,
                ext: Extend::Lsl,
                scaled: false,
                rn: X2,
                rt: X1,
            },
            "str x1, [x2, x3]",
        ),
        (
            Inst::LdStReg {
                size: Size::B,
                op: LdStOp::Ldrs,
                rm: X3,
                ext: Extend::Lsl,
                scaled: false,
                rn: X2,
                rt: X1,
            },
            "ldrsb x1, [x2, x3]",
        ),
        (
            Inst::LdStReg {
                size: Size::H,
                op: LdStOp::Ldrs,
                rm: X3,
                ext: Extend::Uxtw,
                scaled: true,
                rn: X2,
                rt: X1,
            },
            "ldrsh x1, [x2, w3, uxtw #1]",
        ),
        (
            Inst::LdStReg {
                size: Size::W,
                op: LdStOp::Str,
                rm: X3,
                ext: Extend::Lsl,
                scaled: true,
                rn: X2,
                rt: X1,
            },
            "str w1, [x2, x3, lsl #2]",
        ),
        // branches
        (
            Inst::B {
                link: false,
                imm26: i26(2),
            },
            "b #8",
        ),
        (
            Inst::B {
                link: true,
                imm26: i26(0x3ff_ffff),
            },
            "bl #-4",
        ),
        (
            Inst::B {
                link: false,
                imm26: i26(0x200_0000),
            },
            "b #-134217728",
        ),
        (
            Inst::BCond {
                cond: Cond::Eq,
                imm19: i19(2),
            },
            "b.eq #8",
        ),
        (
            Inst::BCond {
                cond: Cond::Lt,
                imm19: i19(0x7_ffff),
            },
            "b.lt #-4",
        ),
        (
            Inst::BCond {
                cond: Cond::Hs,
                imm19: i19(0x3_ffff),
            },
            "b.hs #1048572",
        ),
        (
            Inst::Cbz {
                sf: Sf::X,
                nonzero: false,
                imm19: i19(1),
                rt: X5,
            },
            "cbz x5, #4",
        ),
        (
            Inst::Cbz {
                sf: Sf::W,
                nonzero: true,
                imm19: i19(0x4_0000),
                rt: X5,
            },
            "cbnz w5, #-1048576",
        ),
        (
            Inst::BrReg {
                op: BrOp::Br,
                rn: X16,
            },
            "br x16",
        ),
        (
            Inst::BrReg {
                op: BrOp::Ret,
                rn: X30,
            },
            "ret",
        ),
        (
            Inst::BrReg {
                op: BrOp::Ret,
                rn: X3,
            },
            "ret x3",
        ),
        // hint
        (Inst::Nop, "nop"),
        // pc-relative addresses
        (
            Inst::Adr {
                page: true,
                immlo: Imm2::new(1).unwrap(),
                immhi: i19(0),
                rd: X16,
            },
            "adrp x16, #4096",
        ),
        (
            Inst::Adr {
                page: true,
                immlo: Imm2::new(3).unwrap(),
                immhi: i19(0x7_ffff),
                rd: X16,
            },
            "adrp x16, #-4096",
        ),
        (
            Inst::Adr {
                page: false,
                immlo: Imm2::new(2).unwrap(),
                immhi: i19(1),
                rd: X0,
            },
            "adr x0, #6",
        ),
    ]
}

fn find_llvm_mc() -> Option<String> {
    let mut names = vec!["llvm-mc".to_string()];
    for v in (14..=21).rev() {
        names.push(format!("llvm-mc-{v}"));
    }
    for n in names {
        if Command::new(&n)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
        {
            return Some(n);
        }
    }
    None
}

/// Parse `// encoding: [0x20,0x7c,0xc2,0x9b]` lines, in order.
fn parse_encodings(out: &str) -> Vec<[u8; 4]> {
    let mut v = Vec::new();
    for line in out.lines() {
        if let Some(pos) = line.find("encoding: [") {
            let rest = &line[pos + "encoding: [".len()..];
            let end = rest.find(']').unwrap();
            let bytes: Vec<u8> = rest[..end]
                .split(',')
                .map(|b| u8::from_str_radix(b.trim().trim_start_matches("0x"), 16).unwrap())
                .collect();
            assert_eq!(bytes.len(), 4, "{line}");
            v.push([bytes[0], bytes[1], bytes[2], bytes[3]]);
        }
    }
    v
}

#[test]
fn llvm_mc_agrees() {
    let mc = find_llvm_mc()
        .expect("llvm-mc not found: install LLVM (apt package llvm) to run the cross-check");
    let cases = cases();
    let src: String = cases.iter().map(|(_, s)| format!("{s}\n")).collect();
    let mut child = Command::new(&mc)
        .args(["-triple=aarch64", "-show-encoding"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(src.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stderr.trim().is_empty(),
        "llvm-mc failed:\n{stderr}"
    );
    let encs = parse_encodings(&String::from_utf8_lossy(&out.stdout));
    assert_eq!(encs.len(), cases.len());
    let mut bad = Vec::new();
    for ((x, s), e) in cases.iter().zip(encs.iter()) {
        let got = encode_le(x);
        if &got != e {
            bad.push(format!(
                "{s}: llvm-mc {e:02x?}, encode_le {got:02x?} ({x:?})"
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "{} mismatches:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

#[test]
fn encode_le_is_little_endian() {
    let x = Inst::AddSubReg {
        sf: Sf::X,
        sub: false,
        setflags: false,
        shift: AddShift::Lsl,
        rm: X2,
        imm6: i6(0),
        rn: X1,
        rd: X0,
    };
    assert_eq!(encode(&x), 0x8b02_0020);
    assert_eq!(encode_le(&x), [0x20, 0x00, 0x02, 0x8b]);
}

// Each checked constructor rejects exactly the first out-of-range value.
#[test]
fn imm_new_bounds() {
    assert!(Imm2::new(3).is_some() && Imm2::new(4).is_none());
    assert!(Imm6::new(63).is_some() && Imm6::new(64).is_none());
    assert!(Imm12::new(4095).is_some() && Imm12::new(4096).is_none());
    assert!(Imm19::new((1 << 19) - 1).is_some() && Imm19::new(1 << 19).is_none());
    assert!(Imm26::new((1 << 26) - 1).is_some() && Imm26::new(1 << 26).is_none());
}

fn sext(v: u64, bits: u32) -> u64 {
    ((v << (64 - bits)) as i64 >> (64 - bits)) as u64
}

// Range and alignment checks of the offset helpers, each rejection alone.
#[test]
fn offset_helpers() {
    let base = 0x1000_0000u64;
    // B: ends of the range, and one past each end
    assert_eq!(
        imm26_offset(base, base + (1 << 27) - 4).map(|i| i.get()),
        Some(0x1ff_ffff)
    );
    assert!(imm26_offset(base, base + (1 << 27)).is_none());
    assert_eq!(
        imm26_offset(base, base - (1 << 27)).map(|i| i.get()),
        Some(0x200_0000)
    );
    assert!(imm26_offset(base, base - (1 << 27) - 4).is_none());
    assert!(imm26_offset(base, base + 2).is_none()); // misaligned only
                                                     // B.cond/CBZ
    assert_eq!(
        imm19_offset(base, base + (1 << 20) - 4).map(|i| i.get()),
        Some(0x3_ffff)
    );
    assert!(imm19_offset(base, base + (1 << 20)).is_none());
    assert_eq!(
        imm19_offset(base, base - (1 << 20)).map(|i| i.get()),
        Some(0x4_0000)
    );
    assert!(imm19_offset(base, base - (1 << 20) - 4).is_none());
    assert!(imm19_offset(base, base + 1).is_none()); // misaligned only
                                                     // the field round-trips to the offset
    for d in [-(1i64 << 27), -4, 0, 4, 1 << 20, (1 << 27) - 4] {
        let to = base.wrapping_add(d as u64);
        let f = imm26_offset(base, to).unwrap().get() as u64;
        assert_eq!(base.wrapping_add(sext(f << 2, 28)), to);
    }
}

// The far jump: ADR's own address plus the MOVZ/MOVK constant reaches `to`, at any distance,
// including across the whole 64-bit space.
#[test]
fn jump_far_reaches_target() {
    let from = 0x7f00_1234_5678u64 & !3;
    for d in [
        0i64,
        4,
        -4,
        4096,
        0x1234_5678,
        -0x1234_5678,
        1 << 40,
        -(1 << 40),
        i64::MAX & !3,
        i64::MIN,
    ] {
        let to = from.wrapping_add(d as u64);
        let insts = jump_far(from, to);
        let x16 = match insts[0] {
            Inst::Adr {
                page: false,
                immlo,
                immhi,
                rd: X16,
            } if immlo.get() == 0 && immhi.get() == 0 => from,
            _ => panic!(),
        };
        let mut x17 = 0u64;
        for (k, inst) in insts[1..5].iter().enumerate() {
            match *inst {
                Inst::MovWide {
                    sf: Sf::X,
                    op,
                    hw,
                    imm16,
                    rd: X17,
                } => {
                    let sh = 16 * k as u32;
                    assert_eq!(hw_bits(hw), k as u32);
                    assert_eq!(op, if k == 0 { MovOp::Movz } else { MovOp::Movk });
                    x17 = (x17 & !(0xffffu64 << sh)) | ((imm16 as u64) << sh);
                }
                _ => panic!(),
            }
        }
        assert_eq!(
            insts[5],
            Inst::AddSubReg {
                sf: Sf::X,
                sub: false,
                setflags: false,
                shift: AddShift::Lsl,
                rm: X17,
                imm6: Imm6::ZERO,
                rn: X16,
                rd: X16
            }
        );
        assert_eq!(x16.wrapping_add(x17), to, "d = {d:#x}");
        assert_eq!(
            insts[6],
            Inst::BrReg {
                op: BrOp::Br,
                rn: X16
            }
        );
    }
}

// The far jump's instructions as LLVM assembles them.
#[test]
fn jump_far_llvm_mc() {
    let insts = jump_far(0x1000, 0x1000 + 0x1234_5678_9abc_def0);
    let asm = [
        "adr x16, #0",
        "movz x17, #0xdef0",
        "movk x17, #0x9abc, lsl #16",
        "movk x17, #0x5678, lsl #32",
        "movk x17, #0x1234, lsl #48",
        "add x16, x16, x17",
        "br x16",
    ];
    let mc = find_llvm_mc().expect("llvm-mc not found");
    let src: String = asm.iter().map(|s| format!("{s}\n")).collect();
    let mut child = Command::new(&mc)
        .args(["-triple=aarch64", "-show-encoding"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(src.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let encs = parse_encodings(&String::from_utf8_lossy(&out.stdout));
    assert_eq!(encs.len(), 7);
    for (x, e) in insts.iter().zip(encs.iter()) {
        assert_eq!(&encode_le(x), e, "{x:?}");
    }
}

// The literal constructors agree with the checked ones.
#[test]
fn imm_lit() {
    const R: Imm6 = Imm6::lit(31);
    assert_eq!(R, Imm6::new(31).unwrap());
    assert_eq!(Imm6::ZERO, Imm6::new(0).unwrap());
    assert_eq!(Imm2::lit(3), Imm2::new(3).unwrap());
    assert_eq!(Imm12::lit(4095), Imm12::new(4095).unwrap());
    assert_eq!(
        Imm19::lit((1 << 19) - 1),
        Imm19::new((1 << 19) - 1).unwrap()
    );
    assert_eq!(
        Imm26::lit((1 << 26) - 1),
        Imm26::new((1 << 26) - 1).unwrap()
    );
}

// An out-of-range literal panics (each width on its own).
#[test]
#[should_panic]
fn imm6_lit_out_of_range() {
    let _ = Imm6::lit(std::hint::black_box(64));
}
#[test]
#[should_panic]
fn imm2_lit_out_of_range() {
    let _ = Imm2::lit(std::hint::black_box(4));
}
#[test]
#[should_panic]
fn imm12_lit_out_of_range() {
    let _ = Imm12::lit(std::hint::black_box(4096));
}
#[test]
#[should_panic]
fn imm19_lit_out_of_range() {
    let _ = Imm19::lit(std::hint::black_box(1 << 19));
}
#[test]
#[should_panic]
fn imm26_lit_out_of_range() {
    let _ = Imm26::lit(std::hint::black_box(1 << 26));
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): the short-branch helpers, which have
/// no caller yet. `B #8`, `B.EQ #8` and `CBZ X0, #8` from 0, and out of range.
#[test]
fn short_branch_helpers() {
    assert_eq!(b_short(0, 8).map(|i| encode(&i)), Some(0x1400_0002));
    assert_eq!(bcond_short(Cond::Eq, 0, 8).map(|i| encode(&i)), Some(0x5400_0040));
    assert_eq!(cbz_short(Sf::X, false, Gpr::X0, 0, 8).map(|i| encode(&i)), Some(0xb400_0040));
    assert!(b_short(0, 1 << 40).is_none());
    assert!(bcond_short(Cond::Eq, 0, 1 << 30).is_none());
    assert!(cbz_short(Sf::X, false, Gpr::X0, 0, 1 << 30).is_none());
}
