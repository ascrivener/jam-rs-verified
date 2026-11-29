//! The regular execution of one decoded instruction (GP §A.4–A.5, jam-lean's `PVM.Program.exec`),
//! and later the step function $\Psi_1$ and the run loop $\Psi$. Owner: PVM lead.
//!
//! `exec_reg` covers every row that does not touch memory; the 30 memory rows are
//! `crate::exec_mem`. Proved in `lean/Refines/JamPvm/Exec.lean`.

use crate::alu::{three_reg_alu, two_reg_alu, two_reg_imm_alu};
use crate::control::{branch, djump, next, sjump};
use crate::instr::*;
use crate::program::{Program, Regs};

/// Exit reasons and the continuation marker (GP §A.1, §A.4): $\blacktriangleright$ (`Cont`), $\blacksquare$
/// (`Halt`), ☇ (`Panic`), $\infty$ (`Oog`), $\Finv \times a$ (`Fault`), $\hbar \times h$ (`Host`).
///
/// Mirrors `PVM.Status` (`Bridge.Pvm.statusOf`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// $\blacktriangleright$: continue.
    Cont,
    /// $\blacksquare$: halt.
    Halt,
    /// ☇: panic.
    Panic,
    /// $\infty$: out of gas.
    Oog,
    /// $\Finv$: page fault at an address.
    Fault(u64),
    /// $\hbar$: host call with an id.
    Host(u64),
}

/// $\varphi_k$.
fn get(regs: Regs, k: Reg) -> u64 {
    regs[k.index()]
}

/// $\varphi$ with $\varphi_k = v$.
fn set(regs: Regs, k: Reg, v: u64) -> Regs {
    let mut r = regs;
    r[k.index()] = v;
    r
}

/// $(a + b) \bmod 2^{32}$, the dynamic-jump address of §A.5.6 and §A.5.12.
fn jump_addr(a: u64, b: u64) -> u64 {
    a.wrapping_add(b) % (1u64 << 32)
}

/// The branch conditions of §A.5.8, comparing $\varphi_A$ with $\nu_X$; signed comparisons read both as
/// $\mathcal{Z}_8$.
///
/// Refines `PVM.Exec.regImmBranchCond`.
pub fn reg_imm_branch_cond(op: RegImmOffsetOp, a: u64, x: u64) -> bool {
    match op {
        RegImmOffsetOp::LoadImmJump => false,
        RegImmOffsetOp::BranchEqImm => a == x,
        RegImmOffsetOp::BranchNeImm => a != x,
        RegImmOffsetOp::BranchLtUImm => a < x,
        RegImmOffsetOp::BranchLeUImm => a <= x,
        RegImmOffsetOp::BranchGeUImm => a >= x,
        RegImmOffsetOp::BranchGtUImm => a > x,
        RegImmOffsetOp::BranchLtSImm => (a as i64) < (x as i64),
        RegImmOffsetOp::BranchLeSImm => (a as i64) <= (x as i64),
        RegImmOffsetOp::BranchGeSImm => (a as i64) >= (x as i64),
        RegImmOffsetOp::BranchGtSImm => (a as i64) > (x as i64),
    }
}

/// The branch conditions of §A.5.11, comparing $\varphi_A$ with $\varphi_B$.
///
/// Refines `PVM.Exec.twoRegBranchCond`.
pub fn two_reg_branch_cond(op: TwoRegOffsetOp, a: u64, b: u64) -> bool {
    match op {
        TwoRegOffsetOp::BranchEq => a == b,
        TwoRegOffsetOp::BranchNe => a != b,
        TwoRegOffsetOp::BranchLtU => a < b,
        TwoRegOffsetOp::BranchLtS => (a as i64) < (b as i64),
        TwoRegOffsetOp::BranchGeU => a >= b,
        TwoRegOffsetOp::BranchGeS => (a as i64) >= (b as i64),
    }
}

/// The regular execution $(\varepsilon, \imath', \varphi')$ of `ins` at $\imath$ for every row that leaves memory
/// unchanged (GP §A.5.1–A.5.3, A.5.5, A.5.6 jumps and `load_imm`, A.5.8, A.5.9, the ALU rows of A.5.10,
/// A.5.11–A.5.13). On the 30 memory rows (`crate::exec_mem`) it returns $(\text{☇}, \imath, \varphi)$, a value
/// $\Psi_1$ never uses.
///
/// Refines `PVM.Program.exec` on rows with `Spec.Pvm.isMemRow = false`.
pub fn exec_reg(prog: Program, i: usize, ins: Instr, regs: Regs) -> (Status, usize, Regs) {
    let n = next(prog, i);
    match ins {
        Instr::NoArgs(NoArgsOp::Trap) => (Status::Panic, n, regs),
        Instr::NoArgs(NoArgsOp::Fallthrough) => {
            let (s, pc) = sjump(prog, i, n as i128);
            (s, pc, regs)
        }
        Instr::NoArgs(NoArgsOp::Unlikely) => (Status::Cont, n, regs),
        Instr::OneImm(OneImmOp::Ecalli, x) => (Status::Host(x), n, regs),
        Instr::RegExtImm(RegExtImmOp::LoadImm64, a, x) => (Status::Cont, n, set(regs, a, x)),
        Instr::OneOffset(OneOffsetOp::Jump, x) => {
            let (s, pc) = sjump(prog, i, x);
            (s, pc, regs)
        }
        Instr::RegImm(RegImmOp::JumpInd, a, x) => {
            let (s, pc) = djump(prog, i, jump_addr(get(regs, a), x));
            (s, pc, regs)
        }
        Instr::RegImm(RegImmOp::LoadImm, a, x) => (Status::Cont, n, set(regs, a, x)),
        Instr::RegImmOffset(RegImmOffsetOp::LoadImmJump, a, x, y) => {
            let (s, pc) = sjump(prog, i, y);
            (s, pc, set(regs, a, x))
        }
        Instr::RegImmOffset(op, a, x, y) => {
            let (s, pc) = branch(prog, i, y, reg_imm_branch_cond(op, get(regs, a), x));
            (s, pc, regs)
        }
        Instr::TwoReg(op, d, a) => (Status::Cont, n, set(regs, d, two_reg_alu(op, get(regs, a)))),
        Instr::TwoRegImm(op, a, b, x) => match two_reg_imm_alu(op, get(regs, a), get(regs, b), x) {
            Some(v) => (Status::Cont, n, set(regs, a, v)),
            None => (Status::Panic, i, regs),
        },
        Instr::TwoRegOffset(op, a, b, x) => {
            let (s, pc) = branch(
                prog,
                i,
                x,
                two_reg_branch_cond(op, get(regs, a), get(regs, b)),
            );
            (s, pc, regs)
        }
        Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, a, b, x, y) => {
            let (s, pc) = djump(prog, i, jump_addr(get(regs, b), y));
            (s, pc, set(regs, a, x))
        }
        Instr::ThreeReg(op, a, b, d) => (
            Status::Cont,
            n,
            set(
                regs,
                d,
                three_reg_alu(op, get(regs, a), get(regs, b), get(regs, d)),
            ),
        ),
        _ => (Status::Panic, i, regs),
    }
}
