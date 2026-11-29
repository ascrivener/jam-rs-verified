//! Differential cases for `crates/jam-pvm/src/exec_mem.rs`, checked by `lean/DiffTest/JamPvmExecMem.lean`.
//!
//! Each case builds a memory (page modes `a:r`/`a:w` by page address, at most two octet writes
//! `addr:value` near the accessed window),
//! a register file and an instruction, runs `exec_mem`, and records the status, the next index, the
//! registers and a window of 12 octets of memory:
//!
//! `pvm_xmem <pages> <writes> <regs> <kind> <opcode> <ra> <rb> <x> <y> <mask> <i> <win> <status> <pc> <regs'> <hex>`
//!
//! `kind` is the format (0 §A.5.4, 1 §A.5.6, 2 §A.5.7, 3 §A.5.10); the instruction is built with the
//! opcode tables (`*_op_of`) and `reg_idx`. Registers are comma-separated. The code is 8 zero
//! octets with opcode bitmask `mask`. Some opcodes are not memory instructions (`jump_ind`,
//! `load_imm`, ALU rows), which exercise `exec_mem`'s `None` path.

use crate::{hex, Lcg};
use jam_pvm::exec::Status;
use jam_pvm::exec_mem::exec_mem;
use jam_pvm::instr::{reg_idx, reg_imm_op_of, reg_two_imm_op_of, two_imm_op_of, two_reg_imm_op_of, Instr};
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::program::Program;
use std::io::{self, Write};

fn build(pages: &[(u32, Perm)], writes: &[(u32, u8)]) -> Memory {
    let mut m = Memory::empty();
    for &(p, a) in pages {
        m.set_page(p * 4096, a);
    }
    for &(a, v) in writes {
        m.write(a, v);
    }
    m
}

fn join<T: ToString>(xs: &[T]) -> String {
    if xs.is_empty() {
        return "-".into();
    }
    xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn status_str(s: Status) -> String {
    match s {
        Status::Cont => "cont".into(),
        Status::Halt => "halt".into(),
        Status::Panic => "panic".into(),
        Status::Oog => "oog".into(),
        Status::Fault(a) => format!("fault:{a}"),
        Status::Host(h) => format!("host:{h}"),
    }
}

fn instr(kind: u64, op: u8, ra: u8, rb: u8, x: u64, y: u64) -> Instr {
    match kind {
        0 => Instr::TwoImm(two_imm_op_of(op).unwrap(), x, y),
        1 => Instr::RegImm(reg_imm_op_of(op).unwrap(), reg_idx(ra), x),
        2 => Instr::RegTwoImm(reg_two_imm_op_of(op).unwrap(), reg_idx(ra), x, y),
        _ => Instr::TwoRegImm(two_reg_imm_op_of(op).unwrap(), reg_idx(ra), reg_idx(rb), x),
    }
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let count = if crate::full_scale() { n / 4 } else { n / 20 };
    for _ in 0..count {
        // A window of pages: near the bottom (panics), the middle, or the top (wrapping).
        let base: u32 = match (rng.next() >> 32) % 3 {
            0 => ((rng.next() >> 32) % 24) as u32,
            1 => ((rng.next() >> 32) % (1 << 20)) as u32,
            _ => (1 << 20) - 1 - ((rng.next() >> 32) % 4) as u32,
        };
        let mut pages = Vec::new();
        for k in 0..4u32 {
            match (rng.next() >> 32) % 4 {
                0 => {}
                1 => pages.push((base.wrapping_add(k) % (1 << 20), Perm::Read)),
                _ => pages.push((base.wrapping_add(k) % (1 << 20), Perm::Write)),
            }
        }
        // Addresses often near a page boundary, so accesses straddle pages.
        let addr = |rng: &mut Lcg| -> u32 {
            let page = base.wrapping_add(((rng.next() >> 32) % 4) as u32).wrapping_mul(4096);
            if (rng.next() >> 32) % 2 == 0 {
                page.wrapping_sub(((rng.next() >> 32) % 8) as u32)
            } else {
                page.wrapping_add(((rng.next() >> 32) % 4096) as u32)
            }
        };
        let mut writes = Vec::new();

        let kind = (rng.next() >> 32) % 4;
        let op: u8 = match kind {
            0 => 30 + ((rng.next() >> 32) % 4) as u8,
            1 => 50 + ((rng.next() >> 32) % 13) as u8,
            2 => 70 + ((rng.next() >> 32) % 4) as u8,
            _ => {
                if (rng.next() >> 32) % 8 == 0 {
                    120 + ((rng.next() >> 32) % 42) as u8 // occasionally an ALU row
                } else {
                    120 + ((rng.next() >> 32) % 11) as u8
                }
            }
        };
        let ra = ((rng.next() >> 32) % 16) as u8;
        let rb = ((rng.next() >> 32) % 16) as u8;
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = rng.spread();
        }
        // The raw index: ν_X (direct) or φ_B + ν_X / φ_A + ν_X (indirect), with high bits that the
        // address drops (mod 2^32) or the raw index wraps (mod 2^64).
        let target = addr(rng) as u64;
        // Up to two octets in the window around the target, so loads read data and stores overwrite
        // it. (Few: each write rebuilds a 4096-entry page in the generated Lean, which is a list.)
        for _ in 0..((rng.next() >> 32) % 3) {
            let k = ((rng.next() >> 32) % 12) as u32;
            writes.push(((target as u32).wrapping_sub(2).wrapping_add(k), ((rng.next() >> 32) % 256) as u8));
        }
        let high = match (rng.next() >> 32) % 4 {
            0 => ((rng.next() >> 32) % 4) << 32,
            1 => 0xffff_ffff_0000_0000,
            _ => 0,
        };
        let x;
        match kind {
            0 | 1 => x = target | high,
            _ => {
                x = rng.spread();
                let breg = if kind == 2 { ra } else { rb };
                regs[reg_idx(breg).index()] = (target | high).wrapping_sub(x);
            }
        }
        let y = rng.spread();
        let mask: Vec<bool> = (0..8).map(|_| (rng.next() >> 32) % 3 != 0).collect();
        let i = ((rng.next() >> 32) % 4) as usize;

        let ins = instr(kind, op, ra, rb, x, y);
        let mut m = build(&pages, &writes);
        let mut regs2 = regs;
        let code = [0u8; 8];
        let prog = Program { code: &code, mask: &mask, jump_table: &[] };
        let (s, pc) = exec_mem(prog, i, ins, &mut regs2, &mut m);
        let win = (target as u32).wrapping_sub(2);
        let mut out = Vec::new();
        m.read_n(win, 12, &mut out);
        let ps: Vec<String> = pages
            .iter()
            .map(|&(p, a)| format!("{}:{}", p * 4096, if a == Perm::Write { "w" } else { "r" }))
            .collect();
        let wsv: Vec<String> = writes.iter().map(|&(a, v)| format!("{a}:{v}")).collect();
        let mask_s: String = mask.iter().map(|&b| if b { '1' } else { '0' }).collect();
        writeln!(
            w,
            "pvm_xmem {} {} {} {kind} {op} {ra} {rb} {x} {y} {mask_s} {i} {win} {} {pc} {} {}",
            join(&ps),
            join(&wsv),
            join(&regs),
            status_str(s),
            join(&regs2),
            hex(&out)
        )?;
    }
    Ok(())
}
