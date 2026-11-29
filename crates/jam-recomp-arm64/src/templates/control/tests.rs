use super::*;
use crate::module::StubOffsets;
use jam_pvm::instr::{NoArgsOp, OneImmOp, OneOffsetOp, Reg, RegImmOffsetOp, RegImmOp, TwoRegOffsetOp, TwoRegTwoImmOp};

const PANIC: u64 = 0;
const EXIT: u64 = 4;

fn cx(at: u64, cont: u64, target: u64, near: bool) -> EmitCtx {
    EmitCtx {
        at,
        cont,
        target,
        i: 77,
        term: true,
        near,
        stubs: StubOffsets { panic: PANIC, exit: EXIT, mem_slow: 16, call: 12 },
        djump_len: 5,
    }
}

fn rows() -> Vec<Instr> {
    let mut v = Vec::new();
    v.push(Instr::NoArgs(NoArgsOp::Trap));
    v.push(Instr::NoArgs(NoArgsOp::Fallthrough));
    v.push(Instr::NoArgs(NoArgsOp::Unlikely));
    v.push(Instr::OneImm(OneImmOp::Ecalli, 0x1234_5678_9abc_def0));
    v.push(Instr::OneOffset(OneOffsetOp::Jump, 3));
    v.push(Instr::RegImm(RegImmOp::JumpInd, Reg::R3, 0xffff_fffe));
    v.push(Instr::RegImmOffset(RegImmOffsetOp::LoadImmJump, Reg::R1, 9, 3));
    for op in [
        RegImmOffsetOp::BranchEqImm,
        RegImmOffsetOp::BranchNeImm,
        RegImmOffsetOp::BranchLtUImm,
        RegImmOffsetOp::BranchLeUImm,
        RegImmOffsetOp::BranchGeUImm,
        RegImmOffsetOp::BranchGtUImm,
        RegImmOffsetOp::BranchLtSImm,
        RegImmOffsetOp::BranchLeSImm,
        RegImmOffsetOp::BranchGeSImm,
        RegImmOffsetOp::BranchGtSImm,
    ] {
        v.push(Instr::RegImmOffset(op, Reg::R2, u64::MAX, 3));
    }
    for op in [
        TwoRegOffsetOp::BranchEq,
        TwoRegOffsetOp::BranchNe,
        TwoRegOffsetOp::BranchLtU,
        TwoRegOffsetOp::BranchLtS,
        TwoRegOffsetOp::BranchGeU,
        TwoRegOffsetOp::BranchGeS,
    ] {
        v.push(Instr::TwoRegOffset(op, Reg::R4, Reg::R12, 3));
    }
    v.push(Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, Reg::R5, Reg::R5, 7, 2));
    v
}

/// The address a branch at `pc` reaches, if `x` is a direct branch.
fn dest(pc: u64, x: &Inst) -> Option<u64> {
    match x {
        Inst::B { link: false, imm26 } => {
            let off = ((imm26.get() as i64) << 38) >> 36;
            Some(pc.wrapping_add(off as u64))
        }
        Inst::BCond { imm19, .. } => {
            let off = ((imm19.get() as i64) << 45) >> 43;
            Some(pc.wrapping_add(off as u64))
        }
        _ => None,
    }
}

/// The value a `mov_const` sequence at `v[k..k+4]` loads.
fn movk_value(v: &[Inst], k: usize) -> u64 {
    let mut x: u64 = 0;
    for j in 0..4 {
        match v[k + j] {
            Inst::MovWide { imm16, .. } => x |= (imm16 as u64) << (16 * j),
            _ => panic!("not a move-wide"),
        }
    }
    x
}

/// Where a jump (near `B`, or the far ADR/MOVK/ADD/BR form) starting at `v[k]`, placed at `pc`,
/// goes.
fn jump_dest(v: &[Inst], k: usize, pc: u64) -> u64 {
    match v[k] {
        Inst::B { .. } => dest(pc, &v[k]).unwrap(),
        Inst::Adr { page: false, .. } => {
            assert!(matches!(v[k + 6], Inst::BrReg { op: BrOp::Br, rn: Gpr::X16 }));
            pc.wrapping_add(movk_value(v, k + 1))
        }
        _ => panic!("not a jump"),
    }
}

#[test]
fn lengths_match() {
    for near in [true, false] {
        for ins in rows() {
            let e = emit(&ins, &cx(0x1000, 0x2000, 0x3000, near));
            assert_eq!(e.len(), len(&ins, near));
            assert!(e.len() > 0);
        }
    }
}

#[test]
fn rows_outside_the_group_are_one_nop() {
    let ins = Instr::RegImm(RegImmOp::LoadImm, Reg::R0, 1);
    for near in [true, false] {
        assert_eq!(len(&ins, near), 1);
        assert_eq!(emit(&ins, &cx(0, 0, 0, near)), vec![Inst::Nop]);
    }
}

/// `len_mono` and `len_pos` (the compiler's interface obligations), over every row form.
#[test]
fn near_never_longer_and_positive() {
    let mut all = rows();
    all.push(Instr::RegImm(RegImmOp::LoadImm, Reg::R0, 1));
    for ins in all {
        assert!(len(&ins, true) >= 1);
        assert!(len(&ins, true) <= len(&ins, false));
    }
}

#[test]
fn jumps_reach_target_near_and_far() {
    for near in [true, false] {
        for (at, t) in [(0x1000u64, 0x3000u64), (0x80000, 0x40), (0x40, 0xf_fff0)] {
            let e = emit(&Instr::OneOffset(OneOffsetOp::Jump, 3), &cx(at, 0, t, near));
            assert_eq!(jump_dest(&e, 0, at), t);
        }
    }
    // the far form reaches any distance
    let e = emit(&Instr::OneOffset(OneOffsetOp::Jump, 3), &cx(0x10, 0, 0x7_0000_0000, false));
    assert_eq!(jump_dest(&e, 0, 0x10), 0x7_0000_0000);
}

#[test]
fn trap_goes_to_the_panic_stub() {
    let e = emit(&Instr::NoArgs(NoArgsOp::Trap), &cx(0x100, 0x200, 0x300, true));
    assert_eq!(jump_dest(&e, 0, 0x100), PANIC);
}

#[test]
fn branch_arms() {
    let ins = Instr::RegImmOffset(RegImmOffsetOp::BranchLtUImm, Reg::R2, 5, 3);
    for near in [true, false] {
        let (at, cont, t) = (0x1000u64, 0x9000u64, 0x5000u64);
        let e = emit(&ins, &cx(at, cont, t, near));
        let b = at + 20;
        if near {
            assert_eq!(e[5], bcond_to(Cond::Lo, b, t));
            assert_eq!(dest(b, &e[5]), Some(t));
            assert_eq!(jump_dest(&e, 6, b + 4), cont);
        } else {
            // B.HS over the first far jump to the second
            assert!(matches!(e[5], Inst::BCond { cond: Cond::Hs, .. }));
            assert_eq!(dest(b, &e[5]), Some(b + 32));
            assert_eq!(jump_dest(&e, 6, b + 4), t);
            assert_eq!(jump_dest(&e, 13, b + 32), cont);
        }
    }
}

#[test]
fn branch_resolving_to_panic_panics_on_both_arms() {
    let ins = Instr::TwoRegOffset(TwoRegOffsetOp::BranchEq, Reg::R0, Reg::R1, 3);
    let e = emit(&ins, &cx(0x1000, 0x9000, PANIC, true));
    assert_eq!(dest(0x1004, &e[1]), Some(PANIC));
    assert_eq!(jump_dest(&e, 2, 0x1008), PANIC);
}

#[test]
fn ecalli_sets_kind_payload_index() {
    let e = emit(&Instr::OneImm(OneImmOp::Ecalli, 0xdead_beef_0bad_f00d), &cx(0x100, 0, 0, true));
    assert_eq!(movk_value(&e, 0), 0xdead_beef_0bad_f00d);
    assert_eq!(e[4], mov_wide(MovOp::Movz, Hw::H0, 5, Gpr::X13));
    assert_eq!(movk_value(&e, 5), 77);
    assert_eq!(jump_dest(&e, 9, 0x100 + 36), EXIT);
}

#[test]
fn djump_labels() {
    for near in [true, false] {
        for lij in [false, true] {
            let ins = if lij {
                Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, Reg::R5, Reg::R6, 7, 2)
            } else {
                Instr::RegImm(RegImmOp::JumpInd, Reg::R6, 2)
            };
            let at = 0x4000u64;
            let e = emit(&ins, &cx(at, 0, 0, near));
            let h = if lij { 7 } else { 3 };
            if lij {
                assert_eq!(movk_value(&e, 3), 7);
            }
            let pc = |k: usize| at + 4 * k as u64;
            let halt = h + DJUMP_BODY;
            let panic_l = halt + 3 + jump_len(near);
            // B.EQ → halt, B.NE and B.HS → panic
            assert_eq!(dest(pc(h + 2), &e[h + 2]), Some(pc(halt)));
            assert_eq!(dest(pc(h + 6), &e[h + 6]), Some(pc(panic_l)));
            assert_eq!(dest(pc(h + 13), &e[h + 13]), Some(pc(panic_l)));
            // |𝐣| loaded for the range check
            assert_eq!(movk_value(&e, h + 8), 5);
            // halt sets kind 1 then exits; panic goes to the panic stub
            assert_eq!(e[halt], mov_wide(MovOp::Movz, Hw::H0, 1, Gpr::X13));
            assert_eq!(jump_dest(&e, halt + 3, pc(halt + 3)), EXIT);
            assert_eq!(jump_dest(&e, panic_l, pc(panic_l)), PANIC);
            // the table load and BR X16
            assert!(matches!(e[h + 16], Inst::BrReg { op: BrOp::Br, rn: Gpr::X16 }));
        }
    }
}

#[test]
fn djump_reads_base_before_the_write() {
    // load_imm_jump_ind with a = b: the ADD reading φ_b comes before the MOVZ/MOVK writing φ_a
    let e = emit(
        &Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, Reg::R5, Reg::R5, 7, 2),
        &cx(0, 0, 0, true),
    );
    assert!(matches!(e[2], Inst::AddSubReg { sf: Sf::W, rn: Gpr::X5, rd: Gpr::X13, .. }));
    assert!(matches!(e[3], Inst::MovWide { rd: Gpr::X5, .. }));
}

#[test]
fn every_instruction_encodes() {
    for near in [true, false] {
        for ins in rows() {
            for x in emit(&ins, &cx(0x1000, 0x2000, 0x3000, near)) {
                assert!(!matches!(x, Inst::Nop), "a field constructor failed");
                let _ = crate::encode::encode(&x);
            }
        }
    }
}
