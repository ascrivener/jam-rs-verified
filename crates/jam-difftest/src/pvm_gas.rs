//! Differential cases for `jam_pvm::gas` (checked by `lean/DiffTest/JamPvmGas.lean`).
//!
//! Lines: `cost_row op out`, where `out` is `-` for none, else the seven cells comma-separated, a
//! cell being `C<n>`, `O<a>:<b>`, `S<a>:<b>`, `M` or `B`; and `instr_cost code mask i out`, where
//! `code` is hex and `mask` a string of `0`/`1` (`-` for empty), and `out` is `-` for none, else
//! cycles, decode slots and the five unit counts, comma-separated; `block_cost code mask i out`, where
//! `out` is `block_cost_opt` (`-` for none) then `block_cost`, comma-separated; `charge_gas code
//! mask i gas charged out`, where `out` is the status (`cont`/`oog`), the gas and the flag (`0`/`1`);
//! `charge_gas_cached code mask i gas charged cache out`, where `cache` is the cache before (u64s
//! comma-separated, `-` if empty) and `out` is as for `charge_gas` then `;` and the cache after.

use super::{hex, Lcg};
use jam_pvm::gas::{block_cost, block_cost_opt, cost_row, instr_cost, CostExpr};
use jam_pvm::exec::Status;
use jam_pvm::gas_charge::{charge_gas, charge_gas_cached};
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

/// u64s comma-separated, `-` if empty.
fn list(xs: &[u64]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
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
            let bc = block_cost(&prog, i);
            writeln!(w, "block_cost {} {} {i} {opt},{bc}", hex(&code), bits(&mask))?;
            // Gas around the block cost of index i's block, and the charged flag.
            let g = match rng.next() % 4 {
                0 => rng.next() % 4,
                1 => rng.next(),
                _ => (rng.next() % 64).wrapping_add(bc.saturating_sub(32)),
            };
            let ch = rng.next() % 4 == 0;
            let (st, g2, ch2) = charge_gas(prog, i, g, ch);
            let st = match st {
                Status::Cont => "cont",
                Status::Oog => "oog",
                _ => "other",
            };
            writeln!(w, "charge_gas {} {} {i} {g} {} {st},{g2},{}", hex(&code), bits(&mask), ch as u8, ch2 as u8)?;
            // The cached gas stage from an empty cache, a cache it filled, an over-long one and a
            // short one (so the out-of-range path runs too).
            let caches = [vec![0u64; code.len()], charge_gas_cached(prog, vec![0u64; code.len()], i, g, false).1, vec![0u64; code.len() + 2], Vec::new()];
            for pre in caches {
                let pre_s = list(&pre);
                let ((st, g2, ch2), post) = charge_gas_cached(prog, pre, i, g, ch);
                let st = match st {
                    Status::Cont => "cont",
                    Status::Oog => "oog",
                    _ => "other",
                };
                writeln!(w, "charge_gas_cached {} {} {i} {g} {} {pre_s} {st},{g2},{};{}", hex(&code), bits(&mask), ch as u8, ch2 as u8, list(&post))?;
            }
        }
    }
    Ok(())
}
