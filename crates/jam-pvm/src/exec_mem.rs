//! The 30 memory instructions of GP v0.8.1 §A.5 (the loads and stores of §A.5.4, §A.5.6, §A.5.7 and
//! §A.5.10), each with its memory-access check $\varepsilon^\mu$ (GP eq. (A.9)). Proved in
//! `lean/Refines/JamPvm/ExecMem.lean`.
//!
//! For one of these instructions, $\Psi_1$ (GP eq. (A.7)–(A.10)) gives, once gas is charged, the regular
//! execution $(\blacktriangleright, \imath + 1 + \text{skip}(\imath), \varphi', \mu')$ if every index read or
//! written is accessible, and otherwise ☇ or a page fault with $\imath$, $\varphi$ and $\mu$ unchanged. `exec_mem`
//! computes exactly that.
//!
//! Addresses are jam-lean's raw indices $\varphi_B + \nu_X$ (possibly beyond $2^{64}$) taken modulo $2^{64}$.
//! The access check depends on a raw index only modulo $2^{64}$, and the read or written octets
//! only modulo $2^{32}$.

use crate::exec::Status;
use crate::instr::{Instr, Reg, RegImmOp, RegTwoImmOp, TwoImmOp, TwoRegImmOp};
use crate::memory::{MemCheck, Memory};
use crate::operands::{sext, skip};
use crate::program::{Program, Regs};

/// Whether `ins` is one of the 30 memory instructions: `store_imm_*` (§A.5.4), `load_*` and
/// `store_*` (§A.5.6), `store_imm_ind_*` (§A.5.7), `load_ind_*` and `store_ind_*` (§A.5.10).
pub fn is_mem_instr(ins: &Instr) -> bool {
    match ins {
        Instr::TwoImm(_, _, _) => true,
        Instr::RegImm(op, _, _) => match op {
            RegImmOp::JumpInd => false,
            RegImmOp::LoadImm => false,
            _ => true,
        },
        Instr::RegTwoImm(_, _, _, _) => true,
        Instr::TwoRegImm(op, _, _, _) => match op {
            TwoRegImmOp::StoreIndU8 => true,
            TwoRegImmOp::StoreIndU16 => true,
            TwoRegImmOp::StoreIndU32 => true,
            TwoRegImmOp::StoreIndU64 => true,
            TwoRegImmOp::LoadIndU8 => true,
            TwoRegImmOp::LoadIndI8 => true,
            TwoRegImmOp::LoadIndU16 => true,
            TwoRegImmOp::LoadIndI16 => true,
            TwoRegImmOp::LoadIndU32 => true,
            TwoRegImmOp::LoadIndI32 => true,
            TwoRegImmOp::LoadIndU64 => true,
            _ => false,
        },
        _ => false,
    }
}

/// One memory access: a load of `n` octets at raw address `addr` (mod $2^{64}$) into register `dst`,
/// sign-extended ($\mathcal{X}_n$) when `signed`; or a store of the low `n` octets of `v` at `addr`.
enum MemOp {
    Load(Reg, u64, usize, bool),
    Store(u64, usize, u64),
}

/// The width in octets of a §A.5.4 store.
fn two_imm_width(op: TwoImmOp) -> usize {
    match op {
        TwoImmOp::StoreImmU8 => 1,
        TwoImmOp::StoreImmU16 => 2,
        TwoImmOp::StoreImmU32 => 4,
        TwoImmOp::StoreImmU64 => 8,
    }
}

/// The width in octets of a §A.5.7 store.
fn reg_two_imm_width(op: RegTwoImmOp) -> usize {
    match op {
        RegTwoImmOp::StoreImmIndU8 => 1,
        RegTwoImmOp::StoreImmIndU16 => 2,
        RegTwoImmOp::StoreImmIndU32 => 4,
        RegTwoImmOp::StoreImmIndU64 => 8,
    }
}

/// The access a memory instruction makes, or `None` for any other instruction. A store's value is
/// passed whole: `Memory::store` writes only its low `n` octets, $\mathcal{E}_n(v \bmod 2^{8n}) = \mathcal{E}_n(v)$.
fn mem_op(ins: Instr, regs: &Regs) -> Option<MemOp> {
    match ins {
        // §A.5.4: μ'↺_{ν_X…+n} = ℰ_n(ν_Y)
        Instr::TwoImm(op, x, y) => Some(MemOp::Store(x, two_imm_width(op), y)),
        // §A.5.6
        Instr::RegImm(op, a, x) => {
            let ra = regs[a.index()];
            match op {
                RegImmOp::LoadU8 => Some(MemOp::Load(a, x, 1, false)),
                RegImmOp::LoadI8 => Some(MemOp::Load(a, x, 1, true)),
                RegImmOp::LoadU16 => Some(MemOp::Load(a, x, 2, false)),
                RegImmOp::LoadI16 => Some(MemOp::Load(a, x, 2, true)),
                RegImmOp::LoadU32 => Some(MemOp::Load(a, x, 4, false)),
                RegImmOp::LoadI32 => Some(MemOp::Load(a, x, 4, true)),
                RegImmOp::LoadU64 => Some(MemOp::Load(a, x, 8, false)),
                RegImmOp::StoreU8 => Some(MemOp::Store(x, 1, ra)),
                RegImmOp::StoreU16 => Some(MemOp::Store(x, 2, ra)),
                RegImmOp::StoreU32 => Some(MemOp::Store(x, 4, ra)),
                RegImmOp::StoreU64 => Some(MemOp::Store(x, 8, ra)),
                RegImmOp::JumpInd => None,
                RegImmOp::LoadImm => None,
            }
        }
        // §A.5.7: μ'↺_{φ_A+ν_X…+n} = ℰ_n(ν_Y)
        Instr::RegTwoImm(op, a, x, y) => {
            let addr = regs[a.index()].wrapping_add(x);
            Some(MemOp::Store(addr, reg_two_imm_width(op), y))
        }
        // §A.5.10: address φ_B + ν_X
        Instr::TwoRegImm(op, a, b, x) => {
            let ra = regs[a.index()];
            let addr = regs[b.index()].wrapping_add(x);
            match op {
                TwoRegImmOp::StoreIndU8 => Some(MemOp::Store(addr, 1, ra)),
                TwoRegImmOp::StoreIndU16 => Some(MemOp::Store(addr, 2, ra)),
                TwoRegImmOp::StoreIndU32 => Some(MemOp::Store(addr, 4, ra)),
                TwoRegImmOp::StoreIndU64 => Some(MemOp::Store(addr, 8, ra)),
                TwoRegImmOp::LoadIndU8 => Some(MemOp::Load(a, addr, 1, false)),
                TwoRegImmOp::LoadIndI8 => Some(MemOp::Load(a, addr, 1, true)),
                TwoRegImmOp::LoadIndU16 => Some(MemOp::Load(a, addr, 2, false)),
                TwoRegImmOp::LoadIndI16 => Some(MemOp::Load(a, addr, 2, true)),
                TwoRegImmOp::LoadIndU32 => Some(MemOp::Load(a, addr, 4, false)),
                TwoRegImmOp::LoadIndI32 => Some(MemOp::Load(a, addr, 4, true)),
                TwoRegImmOp::LoadIndU64 => Some(MemOp::Load(a, addr, 8, false)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// $\Psi_1$ for a memory instruction `ins` at index `i`, after the gas charge: checks $\varepsilon^\mu$ for the
/// indices the instruction reads or writes; on ☇ or a fault returns it with `i`, leaving `regs` and
/// `mem` unchanged; otherwise performs the load or store and returns $\blacktriangleright$ with
/// $\imath + 1 + \text{skip}(\imath)$.
///
/// Requires `is_mem_instr(&ins)` and `i + 25 ≤ usize::MAX` (so the next index cannot overflow;
/// skip is at most 24). On any other instruction it returns ☇ with `i` and changes nothing; that
/// path is unreachable from $\Psi_1$, which dispatches only memory instructions here, and is not
/// covered by the theorem (the test `non_memory_instruction_changes_nothing` pins it).
///
/// Refines `PVM.Program.finalState .cont i φ μ m (PVM.memoryException μ m.reads m.writes)` with
/// `m = P.exec i ins φ μ`.
pub fn exec_mem(
    prog: Program,
    i: usize,
    ins: Instr,
    regs: &mut Regs,
    mem: &mut Memory,
) -> (Status, usize) {
    let op = match mem_op(ins, regs) {
        Some(op) => op,
        None => return (Status::Panic, i),
    };
    let check = match op {
        MemOp::Load(_, addr, n, _) => mem.memory_exception(addr, n as u64, false),
        MemOp::Store(addr, n, _) => mem.memory_exception(addr, n as u64, true),
    };
    match check {
        MemCheck::Panic => return (Status::Panic, i),
        MemCheck::Fault(a) => return (Status::Fault(a), i),
        MemCheck::Ok => {}
    }
    match op {
        MemOp::Load(d, addr, n, signed) => {
            let v = mem.load(addr as u32, n);
            regs[d.index()] = if signed { sext(n, v) } else { v };
        }
        MemOp::Store(addr, n, v) => mem.store(addr as u32, n, v),
    }
    (Status::Cont, i + 1 + skip(prog.mask, i))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instr::{NoArgsOp, Reg};
    use crate::memory::Perm;

    /// Code of `len` octets, every octet an opcode start except those listed in `gaps`.
    fn mask_with(len: usize, gaps: &[usize]) -> Vec<bool> {
        (0..len).map(|k| !gaps.contains(&k)).collect()
    }

    const PAGE: u64 = 4096;
    /// A readable and writable page at 2^16 (page 16), a read-only one after it (page 17).
    const RW: u64 = 16 * PAGE;
    const RO: u64 = 17 * PAGE;

    fn mem() -> Memory {
        let mut m = Memory::empty();
        m.set_page(16 * 4096, Perm::Write);
        m.set_page(17 * 4096, Perm::Read);
        m
    }

    fn run(ins: Instr, regs: &mut Regs, m: &mut Memory) -> (Status, usize) {
        let code = [0u8; 8];
        let mask = mask_with(8, &[]);
        let prog = Program {
            code: &code,
            mask: &mask,
            jump_table: &[],
        };
        exec_mem(prog, 3, ins, regs, m)
    }

    fn mem_eq(a: &Memory, b: &Memory) -> bool {
        // Compare the octets of pages 15..=18 and the page modes there.
        let mut k = 15 * PAGE as u32;
        while k < 19 * PAGE as u32 {
            if a.read(k) != b.read(k)
                || a.readable(k) != b.readable(k)
                || a.writable(k) != b.writable(k)
            {
                return false;
            }
            k += 1;
        }
        true
    }

    fn all_mem_instrs() -> Vec<Instr> {
        use RegImmOp as R;
        use TwoRegImmOp as T;
        let mut v = vec![];
        for op in [
            TwoImmOp::StoreImmU8,
            TwoImmOp::StoreImmU16,
            TwoImmOp::StoreImmU32,
            TwoImmOp::StoreImmU64,
        ] {
            v.push(Instr::TwoImm(op, RW, 0));
        }
        for op in [
            R::LoadU8,
            R::LoadI8,
            R::LoadU16,
            R::LoadI16,
            R::LoadU32,
            R::LoadI32,
            R::LoadU64,
            R::StoreU8,
            R::StoreU16,
            R::StoreU32,
            R::StoreU64,
        ] {
            v.push(Instr::RegImm(op, Reg::R1, RW));
        }
        for op in [
            RegTwoImmOp::StoreImmIndU8,
            RegTwoImmOp::StoreImmIndU16,
            RegTwoImmOp::StoreImmIndU32,
            RegTwoImmOp::StoreImmIndU64,
        ] {
            v.push(Instr::RegTwoImm(op, Reg::R2, 0, 0));
        }
        for op in [
            T::StoreIndU8,
            T::StoreIndU16,
            T::StoreIndU32,
            T::StoreIndU64,
            T::LoadIndU8,
            T::LoadIndI8,
            T::LoadIndU16,
            T::LoadIndI16,
            T::LoadIndU32,
            T::LoadIndI32,
            T::LoadIndU64,
        ] {
            v.push(Instr::TwoRegImm(op, Reg::R1, Reg::R2, 0));
        }
        v
    }

    #[test]
    fn exactly_thirty_rows() {
        let rows = all_mem_instrs();
        assert_eq!(rows.len(), 30);
        for ins in &rows {
            assert!(is_mem_instr(ins));
        }
        // Neighbours in the same formats are not memory instructions.
        assert!(!is_mem_instr(&Instr::RegImm(RegImmOp::JumpInd, Reg::R0, 0)));
        assert!(!is_mem_instr(&Instr::RegImm(RegImmOp::LoadImm, Reg::R0, 0)));
        assert!(!is_mem_instr(&Instr::TwoRegImm(
            TwoRegImmOp::AddImm64,
            Reg::R0,
            Reg::R1,
            0
        )));
        assert!(!is_mem_instr(&Instr::TwoRegImm(
            TwoRegImmOp::RotR32ImmAlt,
            Reg::R0,
            Reg::R1,
            0
        )));
        assert!(!is_mem_instr(&Instr::NoArgs(NoArgsOp::Trap)));
    }

    #[test]
    fn every_row_continues_at_next() {
        // With r2 = RW, every row accesses page 16 (read-write) and continues.
        for ins in all_mem_instrs() {
            let mut regs = [0u64; 13];
            regs[2] = RW;
            let mut m = mem();
            assert!(run(ins, &mut regs, &mut m) == (Status::Cont, 4));
        }
    }

    #[test]
    fn next_index_uses_skip() {
        // Octets 4 and 5 are operand octets: skip(3) = 2, so the next index is 3 + 1 + 2.
        let code = [0u8; 8];
        let mask = mask_with(8, &[4, 5]);
        let prog = Program {
            code: &code,
            mask: &mask,
            jump_table: &[],
        };
        let mut regs = [0u64; 13];
        let mut m = mem();
        let ins = Instr::TwoImm(TwoImmOp::StoreImmU8, RW, 7);
        assert!(exec_mem(prog, 3, ins, &mut regs, &mut m) == (Status::Cont, 6));
    }

    #[test]
    fn loads_zero_and_sign_extend() {
        let mut m = mem();
        m.store(RW as u32, 8, 0x8182_8384_8586_8788);
        let cases: [(RegImmOp, u64); 7] = [
            (RegImmOp::LoadU8, 0x88),
            (RegImmOp::LoadI8, 0xffff_ffff_ffff_ff88),
            (RegImmOp::LoadU16, 0x8788),
            (RegImmOp::LoadI16, 0xffff_ffff_ffff_8788),
            (RegImmOp::LoadU32, 0x8586_8788),
            (RegImmOp::LoadI32, 0xffff_ffff_8586_8788),
            (RegImmOp::LoadU64, 0x8182_8384_8586_8788),
        ];
        for (op, want) in cases {
            let mut regs = [0u64; 13];
            assert!(run(Instr::RegImm(op, Reg::R5, RW), &mut regs, &mut m) == (Status::Cont, 4));
            assert_eq!(regs[5], want);
        }
        // load_ind_*: address r2 + 1.
        let ind: [(TwoRegImmOp, u64); 7] = [
            (TwoRegImmOp::LoadIndU8, 0x87),
            (TwoRegImmOp::LoadIndI8, 0xffff_ffff_ffff_ff87),
            (TwoRegImmOp::LoadIndU16, 0x8687),
            (TwoRegImmOp::LoadIndI16, 0xffff_ffff_ffff_8687),
            (TwoRegImmOp::LoadIndU32, 0x8485_8687),
            (TwoRegImmOp::LoadIndI32, 0xffff_ffff_8485_8687),
            (TwoRegImmOp::LoadIndU64, 0x0081_8283_8485_8687),
        ];
        for (op, want) in ind {
            let mut regs = [0u64; 13];
            regs[2] = RW;
            assert!(
                run(Instr::TwoRegImm(op, Reg::R7, Reg::R2, 1), &mut regs, &mut m)
                    == (Status::Cont, 4)
            );
            assert_eq!(regs[7], want);
            assert_eq!(regs[2], RW);
        }
        // A positive value is not extended.
        m.store(RW as u32, 1, 0x7f);
        let mut regs = [0u64; 13];
        run(
            Instr::RegImm(RegImmOp::LoadI8, Reg::R5, RW),
            &mut regs,
            &mut m,
        );
        assert_eq!(regs[5], 0x7f);
    }

    #[test]
    fn stores_write_low_octets_only() {
        let v = 0x1122_3344_5566_7788u64;
        for (k, n) in [1usize, 2, 4, 8].iter().enumerate() {
            let a = RW + 16 * k as u64;
            let mut regs = [0u64; 13];
            regs[3] = v;
            let mut m = mem();
            m.store(a as u32, 9, u64::MAX); // fill 9 octets with ones (the 9th is zero-padded)
            let op = [
                RegImmOp::StoreU8,
                RegImmOp::StoreU16,
                RegImmOp::StoreU32,
                RegImmOp::StoreU64,
            ][k];
            assert!(run(Instr::RegImm(op, Reg::R3, a), &mut regs, &mut m) == (Status::Cont, 4));
            assert_eq!(
                m.load(a as u32, *n),
                if *n == 8 { v } else { v % (1u64 << (8 * n)) }
            );
            assert_eq!(m.read(a as u32 + *n as u32), if *n == 8 { 0 } else { 0xff });
        }
        // store_imm, store_imm_ind, store_ind
        let mut m = mem();
        let mut regs = [0u64; 13];
        regs[2] = RW + 100;
        regs[4] = 0xabcd;
        run(
            Instr::TwoImm(TwoImmOp::StoreImmU16, RW, 0x1234_5678),
            &mut regs,
            &mut m,
        );
        assert_eq!(m.load(RW as u32, 4), 0x5678);
        run(
            Instr::RegTwoImm(RegTwoImmOp::StoreImmIndU32, Reg::R2, 8, 0xdead_beef_cafe),
            &mut regs,
            &mut m,
        );
        assert_eq!(m.load(RW as u32 + 108, 8), 0xbeef_cafe);
        run(
            Instr::TwoRegImm(TwoRegImmOp::StoreIndU8, Reg::R4, Reg::R2, 20),
            &mut regs,
            &mut m,
        );
        assert_eq!(m.load(RW as u32 + 120, 2), 0xcd);
    }

    #[test]
    fn indirect_address_wraps_mod_2_64() {
        // r2 + ν_X = 2^64 + RW: the raw index is beyond 2^64, its address RW.
        let mut m = mem();
        m.store(RW as u32, 1, 0x5a);
        let mut regs = [0u64; 13];
        regs[2] = u64::MAX;
        let ins = Instr::TwoRegImm(TwoRegImmOp::LoadIndU8, Reg::R1, Reg::R2, RW + 1);
        assert!(run(ins, &mut regs, &mut m) == (Status::Cont, 4));
        assert_eq!(regs[1], 0x5a);
    }

    #[test]
    fn address_wraps_mod_2_32() {
        // ν_X = 2^32 + RW addresses RW.
        let mut m = mem();
        m.store(RW as u32, 1, 0x33);
        let mut regs = [0u64; 13];
        let ins = Instr::RegImm(RegImmOp::LoadU8, Reg::R1, (1u64 << 32) + RW);
        assert!(run(ins, &mut regs, &mut m) == (Status::Cont, 4));
        assert_eq!(regs[1], 0x33);
    }

    // Each rejection path alone, with registers and memory unchanged and the index kept.

    fn assert_rejected(ins: Instr, regs0: Regs, want: Status) {
        let mut regs = regs0;
        let mut m = mem();
        m.store(RW as u32, 8, 0x0102_0304_0506_0708);
        let mut m0 = mem();
        m0.store(RW as u32, 8, 0x0102_0304_0506_0708);
        assert!(run(ins, &mut regs, &mut m) == (want, 3));
        assert_eq!(regs, regs0);
        assert!(mem_eq(&m, &m0));
    }

    #[test]
    fn load_panics_below_2_16() {
        assert_rejected(
            Instr::RegImm(RegImmOp::LoadU8, Reg::R1, 0xffff),
            [0; 13],
            Status::Panic,
        );
    }

    #[test]
    fn load_faults_on_inaccessible_page() {
        // Page 18 is inaccessible: fault at its address.
        assert_rejected(
            Instr::RegImm(RegImmOp::LoadU8, Reg::R1, 18 * PAGE + 5),
            [0; 13],
            Status::Fault(18 * PAGE),
        );
    }

    #[test]
    fn load_faults_on_straddle() {
        // The first octets are readable (page 17), the last is in page 18.
        assert_rejected(
            Instr::RegImm(RegImmOp::LoadU64, Reg::R1, 18 * PAGE - 4),
            [0; 13],
            Status::Fault(18 * PAGE),
        );
    }

    #[test]
    fn store_faults_on_read_only_page() {
        // Readable but not writable: only the write check rejects it.
        let mut regs = [0u64; 13];
        regs[2] = RO;
        regs[1] = 0xee;
        assert_rejected(
            Instr::TwoRegImm(TwoRegImmOp::StoreIndU8, Reg::R1, Reg::R2, 0),
            regs,
            Status::Fault(RO),
        );
        // The same address is fine for a load.
        let mut m = mem();
        assert!(
            run(
                Instr::TwoRegImm(TwoRegImmOp::LoadIndU8, Reg::R1, Reg::R2, 0),
                &mut regs.clone(),
                &mut m
            )
            .0 == Status::Cont
        );
    }

    #[test]
    fn store_panics_below_2_16() {
        assert_rejected(
            Instr::TwoImm(TwoImmOp::StoreImmU32, 0x10, 1),
            [0; 13],
            Status::Panic,
        );
    }

    #[test]
    fn store_faults_on_straddle() {
        // The last octet of the read-write page then the read-only page.
        assert_rejected(
            Instr::RegTwoImm(RegTwoImmOp::StoreImmIndU16, Reg::R2, RO - 1, 9),
            [0; 13],
            Status::Fault(RO),
        );
    }

    #[test]
    fn non_memory_instruction_changes_nothing() {
        assert_rejected(
            Instr::RegImm(RegImmOp::LoadImm, Reg::R1, 5),
            [0; 13],
            Status::Panic,
        );
    }
}
