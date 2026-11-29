//! Differential cases for `jam_pvm::gas` (checked by `lean/DiffTest/JamPvmGas.lean`).
//!
//! Lines: `cost_row op out`, where `out` is `-` for none, else the seven cells comma-separated, a
//! cell being `C<n>`, `O<a>:<b>`, `S<a>:<b>`, `M` or `B`; and `instr_cost code mask i out`, where
//! `code` is hex and `mask` a string of `0`/`1` (`-` for empty), and `out` is `-` for none, else
//! cycles, decode slots and the five unit counts, comma-separated; `block_cost code mask i out`, where
//! `out` is `block_cost_opt` (`-` for none) then `block_cost`, comma-separated.

use super::{hex, Lcg};
use jam_pvm::gas::{block_cost, block_cost_opt, cost_row, instr_cost, CostExpr};
use jam_pvm::program::Program;
use std::io::{self, Write};

fn cell(e: CostExpr) -> String {
    match e {
        CostExpr::Const(n) => format!("C{n}"),
        CostExpr::Overlap(a, b) => format!("O{a}:{b}"),
        CostExpr::OverlapShift(a, b) => format!("S{a}:{b}"),
        CostExpr::Memory => "M".to_string(),
        CostExpr::Branch => "B".to_string(),
    }
}

fn bits(mask: &[bool]) -> String {
    if mask.is_empty() {
        return "-".to_string();
    }
    mask.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let ops: Vec<u8> = (0..=255u8).filter(|&op| cost_row(op).is_some()).collect();
    for op in 0..=255u8 {
        let out = match cost_row(op) {
            None => "-".to_string(),
            Some(r) => [r.cycles, r.decode_slots, r.alu, r.load, r.store, r.mul, r.div]
                .map(cell)
                .join(","),
        };
        writeln!(w, "cost_row {op} {out}")?;
    }
    for _ in 0..n {
        // Short programs, mostly of valid opcodes (and often `trap`/`unlikely`, which branch costs
        // look at), with small offsets so branch targets land inside the code.
        let len = 1 + (rng.next() % 24) as usize;
        let code: Vec<u8> = (0..len)
            .map(|_| match rng.next() % 8 {
                0 => 0,
                1 => 2,
                2 => rng.next() as u8,
                3 => (rng.next() % 32) as u8,
                _ => ops[(rng.next() % ops.len() as u64) as usize],
            })
            .collect();
        let density = 1 + rng.next() % 7;
        let mask: Vec<bool> = (0..len).map(|_| rng.next() % 8 < density).collect();
        let i = match rng.next() % 16 {
            0 => usize::MAX - (rng.next() % 4) as usize,
            _ => (rng.next() % (len as u64 + 4)) as usize,
        };
        let prog = Program { code: &code, mask: &mask, jump_table: &[] };
        let out = match instr_cost(&prog, i) {
            None => "-".to_string(),
            Some((_, c)) => {
                let u = c.units;
                format!("{},{},{},{},{},{},{}", c.cycles, c.decode_slots, u.alu, u.load, u.store, u.mul, u.div)
            }
        };
        writeln!(w, "instr_cost {} {} {i} {out}", hex(&code), bits(&mask))?;
        if rng.next() % 8 == 0 {
            let opt = block_cost_opt(&prog, i).map_or("-".to_string(), |c| c.to_string());
            writeln!(w, "block_cost {} {} {i} {opt},{}", hex(&code), bits(&mask), block_cost(&prog, i))?;
        }
    }
    Ok(())
}
