//! The regular execution of one decoded instruction (GP §A.4–A.5, jam-lean's `PVM.Program.exec`),
//! and later the step function $\Psi_1$ and the run loop $\Psi$. Owner: PVM lead.
//!
//! `exec_reg` covers every row that does not touch memory; the 30 memory rows are
//! `crate::exec_mem`. Proved in `lean/Refines/JamPvm/Exec.lean`.

use crate::alu::{s64, three_reg_alu, two_reg_alu, two_reg_imm_alu};
use crate::blob::{parse, v_blob, v_inst};
use crate::control::{branch, djump, next, sjump};
use crate::decode::decode;
use crate::exec_mem::{exec_mem, is_mem_instr};
use crate::gas_charge::{charge_gas, charge_gas_cached};
use crate::instr::*;
use crate::memory::Memory;
use crate::operands::zeta;
use crate::program::{Program, Regs};
use crate::terminator::is_terminator;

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
pub(crate) fn set(regs: Regs, k: Reg, v: u64) -> Regs {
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
        RegImmOffsetOp::BranchLtSImm => s64(a) < s64(x),
        RegImmOffsetOp::BranchLeSImm => s64(a) <= s64(x),
        RegImmOffsetOp::BranchGeSImm => s64(a) >= s64(x),
        RegImmOffsetOp::BranchGtSImm => s64(a) > s64(x),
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
        TwoRegOffsetOp::BranchLtS => s64(a) < s64(b),
        TwoRegOffsetOp::BranchGeU => a >= b,
        TwoRegOffsetOp::BranchGeS => s64(a) >= s64(b),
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

/// $\varepsilon \in \{\blacktriangleright\} \cup \{\hbar\} \times \mathbb{N}_R$: the statuses after which a terminator clears
/// the gas-charged flag.
///
/// Refines `PVM.Program.Status.continuesOrHost`.
pub fn continues_or_host(s: Status) -> bool {
    match s {
        Status::Cont => true,
        Status::Host(_) => true,
        _ => false,
    }
}

/// $\Psi_1(\mathbf{c}, \mathbf{k}, \mathbf{j}, \imath, \varrho, \tilde\varrho, \varphi, \mu)$ (GP §A.4, eqs. (A.7)–(A.10)): charge gas for the block
/// (`charge_gas`); if that does not continue, stop at $\imath$ with $\varphi$ and $\mu$ unchanged; otherwise run the
/// instruction at $\imath$, a memory row through `exec_mem` (which applies $\varepsilon^\mu$) and any other row through
/// `exec_reg`. Returns $(\varepsilon^\ast, \imath^\ast, \varrho^\ast, \tilde\varrho^\ast)$ and updates `regs` and `mem` in place.
///
/// An octet that does not decode is read as `trap`, as jam-lean does; $\Psi$ only steps at indices where
/// $\mathfrak{v}_{\text{inst}}$ holds, so that default is never used there.
///
/// Refines `PVM.Program.step`.
pub fn step(
    prog: Program,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
) -> (Status, usize, u64, bool) {
    let g = charge_gas(prog, i, gas, charged);
    step_charged(prog, i, g, regs, mem)
}

/// The rest of $\Psi_1$ after the gas stage `g` = $(\varepsilon^\varrho, \varrho^{\ast}, \tilde\varrho')$ (from
/// [`charge_gas`] or [`charge_gas_cached`]): shared by [`step`] and [`step_cached`].
pub fn step_charged(
    prog: Program,
    i: usize,
    g: (Status, u64, bool),
    regs: &mut Regs,
    mem: &mut Memory,
) -> (Status, usize, u64, bool) {
    let (eg, gas1, ch1) = g;
    let (s, pc) = match eg {
        Status::Cont => {
            let ins = match decode(prog.code, prog.mask, i) {
                Some(x) => x,
                None => Instr::NoArgs(NoArgsOp::Trap),
            };
            if is_mem_instr(&ins) {
                exec_mem(prog, i, ins, regs, mem)
            } else {
                let (s, pc, r) = exec_reg(prog, i, ins, *regs);
                *regs = r;
                (s, pc)
            }
        }
        _ => (eg, i),
    };
    let ch = ch1 && !(is_terminator(zeta(prog.code, i, 0)) && continues_or_host(s));
    (s, pc, gas1, ch)
}

/// [`step`] with the block cost taken through the cache (`charge_gas_cached`): the same result, and
/// the updated cache.
pub fn step_cached(
    prog: Program,
    cache: Vec<u64>,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
) -> ((Status, usize, u64, bool), Vec<u64>) {
    let (g, cache1) = charge_gas_cached(prog, cache, i, gas, charged);
    (step_charged(prog, i, g, regs, mem), cache1)
}

/// The run loop of $\Psi$ from $\imath$ over a parsed program with $\mathfrak{v}_{\text{blob}}$: at each index, ☇ (with
/// $\imath = 0$) unless $\mathfrak{v}_{\text{inst}}$ holds; otherwise one step of $\Psi_1$, continuing on $\blacktriangleright$.
/// On $\blacksquare$ or ☇ it returns $\imath = 0$ and clears the charged flag; on any other exit it returns the
/// index of the instruction that caused it, with $\varphi$ and $\mu$ as that step left them (which, for these exits,
/// is as they were before it).
pub fn run(
    prog: Program,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
) -> (Status, usize, u64, bool) {
    let mut i = i;
    let mut gas = gas;
    let mut charged = charged;
    loop {
        if !v_inst(prog.code, prog.mask, i) {
            return (Status::Panic, 0, gas, false);
        }
        let (s, pc, g, ch) = step(prog, i, gas, charged, regs, mem);
        match s {
            Status::Cont => {
                i = pc;
                gas = g;
                charged = ch;
            }
            Status::Halt => return (Status::Halt, 0, g, false),
            Status::Panic => return (Status::Panic, 0, g, false),
            _ => return (s, i, g, ch),
        }
    }
}

/// [`run`] with a cache of block costs threaded through its steps (`step_cached`): the same result,
/// and the updated cache. Each basic block's cost is then simulated once per cache rather than
/// at every entry to the block. [`crate::psi_h::psi_h_star`] runs on this.
pub fn run_cached(
    prog: Program,
    cache: Vec<u64>,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
) -> ((Status, usize, u64, bool), Vec<u64>) {
    let mut cache = cache;
    let mut i = i;
    let mut gas = gas;
    let mut charged = charged;
    loop {
        if !v_inst(prog.code, prog.mask, i) {
            return ((Status::Panic, 0, gas, false), cache);
        }
        let ((s, pc, g, ch), cache1) = step_cached(prog, cache, i, gas, charged, regs, mem);
        match s {
            Status::Cont => {
                cache = cache1;
                i = pc;
                gas = g;
                charged = ch;
            }
            Status::Halt => return ((Status::Halt, 0, g, false), cache1),
            Status::Panic => return ((Status::Panic, 0, g, false), cache1),
            _ => return ((s, i, g, ch), cache1),
        }
    }
}

/// $\Psi(\mathfrak{p}, \imath, \varrho, \tilde\varrho, \varphi, \mu)$ (GP §A.1): returns $(\varepsilon, \imath, \varrho, \tilde\varrho)$ and updates
/// `regs` and `mem` in place. The blob is parsed and $\mathfrak{v}_{\text{blob}}$ checked once, since neither depends on
/// $\imath$; jam-lean re-runs deblob at every step, and the theorem shows the two agree.
///
/// Refines `PVM.psi`.
pub fn psi(
    p: &[u8],
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
) -> (Status, usize, u64, bool) {
    let buf = match parse(p) {
        Some(b) => b,
        None => return (Status::Panic, 0, gas, false),
    };
    let prog = buf.as_program();
    if !v_blob(prog.code, prog.mask) {
        return (Status::Panic, 0, gas, false);
    }
    run(prog, i, gas, charged, regs, mem)
}
