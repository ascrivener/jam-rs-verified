//! Differential cases for `jam-pvm` (checked by `lean/DiffTest.lean`).
//!
//! Lines: `sext n x out`, `zeta code i off out`, `mask_ext mask i off out`, `skip mask i out`,
//! `read_le code i off n out`, `imm_at code i off n out`. `code` is hex (`-` for empty), `mask` a
//! string of `0`/`1` (`-` for empty), booleans `0`/`1`. `offset_at code i off n out` and
//! `decode code mask i out`, where a decoded instruction is `-` for none, else its opcode then its
//! operands in order, comma-separated.

use super::{hex, Lcg};
use jam_pvm::instr::{self, Instr};
use std::io::{self, Write};

fn bits(mask: &[bool]) -> String {
    if mask.is_empty() {
        return "-".to_string();
    }
    mask.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn random_program(rng: &mut Lcg) -> (Vec<u8>, Vec<bool>) {
    let len = (rng.next() % 48) as usize;
    let code: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
    // Sparse masks too, so skip reaches its cap of 24.
    let density = rng.next() % 8;
    let mlen = if rng.next() % 4 == 0 { (rng.next() % 48) as usize } else { len };
    let mask: Vec<bool> = (0..mlen).map(|_| rng.next() % 8 < density).collect();
    (code, mask)
}

/// An index: mostly near the program, sometimes huge (to exercise the overflow-free reads).
fn index(rng: &mut Lcg, len: usize) -> usize {
    match rng.next() % 16 {
        0 => usize::MAX - (rng.next() % 4) as usize,
        1 => rng.next() as usize,
        _ => (rng.next() % (len as u64 + 30)) as usize,
    }
}

fn render(r: Option<Instr>) -> String {
    let Some(ins) = r else { return "-".to_string() };
    let f: Vec<String> = match ins {
        Instr::NoArgs(o) => vec![(o as u8).to_string()],
        Instr::OneImm(o, x) => vec![(o as u8).to_string(), x.to_string()],
        Instr::RegExtImm(o, a, x) => vec![(o as u8).to_string(), a.index().to_string(), x.to_string()],
        Instr::TwoImm(o, x, y) => vec![(o as u8).to_string(), x.to_string(), y.to_string()],
        Instr::OneOffset(o, x) => vec![(o as u8).to_string(), x.to_string()],
        Instr::RegImm(o, a, x) => vec![(o as u8).to_string(), a.index().to_string(), x.to_string()],
        Instr::RegTwoImm(o, a, x, y) => {
            vec![(o as u8).to_string(), a.index().to_string(), x.to_string(), y.to_string()]
        }
        Instr::RegImmOffset(o, a, x, y) => {
            vec![(o as u8).to_string(), a.index().to_string(), x.to_string(), y.to_string()]
        }
        Instr::TwoReg(o, d, a) => vec![(o as u8).to_string(), d.index().to_string(), a.index().to_string()],
        Instr::TwoRegImm(o, a, b, x) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), x.to_string()]
        }
        Instr::TwoRegOffset(o, a, b, x) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), x.to_string()]
        }
        Instr::TwoRegTwoImm(o, a, b, x, y) => vec![
            (o as u8).to_string(),
            a.index().to_string(),
            b.index().to_string(),
            x.to_string(),
            y.to_string(),
        ],
        Instr::ThreeReg(o, a, b, d) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), d.index().to_string()]
        }
    };
    f.join(",")
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let mut xs = vec![0u64, 1, u64::MAX];
    for k in 1..64 {
        xs.extend([(1u64 << k) - 1, 1u64 << k, (1u64 << k) + 1]);
    }
    for sn in 0..=9usize {
        for &x in &xs {
            writeln!(w, "sext {sn} {x} {}", jam_pvm::sext(sn, x))?;
        }
    }
    for _ in 0..n {
        let sn = (rng.next() % 10) as usize;
        let x = rng.spread();
        writeln!(w, "sext {sn} {x} {}", jam_pvm::sext(sn, x))?;

        let (code, mask) = random_program(rng);
        let (c, k) = (hex(&code), bits(&mask));
        let i = index(rng, code.len());
        let off = (rng.next() % 16) as usize;
        writeln!(w, "zeta {c} {i} {off} {}", jam_pvm::zeta(&code, i, off))?;
        let b = jam_pvm::mask_ext(&mask, i, off) as u8;
        writeln!(w, "mask_ext {k} {i} {off} {b}")?;
        writeln!(w, "skip {k} {i} {}", jam_pvm::skip(&mask, i))?;
        let ln = (rng.next() % 9) as usize;
        writeln!(w, "read_le {c} {i} {off} {ln} {}", jam_pvm::read_le(&code, i, off, ln))?;
        writeln!(w, "imm_at {c} {i} {off} {ln} {}", jam_pvm::imm_at(&code, i, off, ln))?;
        let on = (rng.next() % 5) as usize;
        writeln!(w, "offset_at {c} {i} {off} {on} {}", instr::offset_at(&code, i, off, on))?;
        writeln!(w, "decode {c} {k} {i} {}", render(instr::decode(&code, &mask, i)))?;
    }
    // Every opcode octet at index 0, with random operands and skip.
    for op in 0..=255u8 {
        for _ in 0..(n / 200).max(4) {
            let (mut code, mask) = random_program(rng);
            if code.is_empty() {
                code.push(0);
            }
            code[0] = op;
            let (c, k) = (hex(&code), bits(&mask));
            writeln!(w, "decode {c} {k} 0 {}", render(instr::decode(&code, &mask, 0)))?;
        }
    }
    Ok(())
}
