//! Differential cases for `crates/jam-pvm/src/memory.rs`, checked by `lean/DiffTest/JamPvmMemory.lean`.
//!
//! Each case builds a memory from page modes and octet writes, then runs one operation:
//! `pvm_mem <pages> <writes> exc <start> <n> <w> <result>`, `pvm_mem <pages> <writes> load <a> <n> <x>`,
//! `pvm_mem <pages> <writes> readn <a> <n> <hex>`, and `pvm_mem <pages> <writes> store <a> <n> <v> <hex>`
//! (the octets `a - 1 … a + n` after the store). Pages are `p:r` or `p:w`, writes `addr:value`; `-` is
//! none.

use crate::{hex, Lcg};
use jam_pvm::memory::{Access, MemCheck, Memory};
use std::io::{self, Write};

fn build(pages: &[(u32, Access)], writes: &[(u32, u8)]) -> Memory {
    let mut m = Memory::empty();
    for &(p, a) in pages {
        m.set_page(p, a);
    }
    for &(a, v) in writes {
        m.write(a, v);
    }
    m
}

fn fmt_pages(pages: &[(u32, Access)]) -> String {
    if pages.is_empty() {
        return "-".into();
    }
    let parts: Vec<String> = pages
        .iter()
        .map(|&(p, a)| format!("{p}:{}", if a == Access::Write { "w" } else { "r" }))
        .collect();
    parts.join(",")
}

fn fmt_writes(writes: &[(u32, u8)]) -> String {
    if writes.is_empty() {
        return "-".into();
    }
    let parts: Vec<String> = writes.iter().map(|&(a, v)| format!("{a}:{v}")).collect();
    parts.join(",")
}

fn fmt_check(c: MemCheck) -> String {
    match c {
        MemCheck::Ok => "ok".into(),
        MemCheck::Panic => "panic".into(),
        MemCheck::Fault(a) => format!("fault:{a}"),
    }
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 4 {
        // A window of pages: near the bottom (panics), the middle, or the top (wrapping).
        let base: u32 = match rng.next() % 3 {
            0 => (rng.next() % 24) as u32,
            1 => (rng.next() % (1 << 20)) as u32,
            _ => (1 << 20) - 1 - (rng.next() % 8) as u32,
        };
        let mut pages = Vec::new();
        for k in 0..6u32 {
            match rng.next() % 3 {
                0 => {}
                1 => pages.push((base.wrapping_add(k) % (1 << 20), Access::Read)),
                _ => pages.push((base.wrapping_add(k) % (1 << 20), Access::Write)),
            }
        }
        let addr = |rng: &mut Lcg| base.wrapping_mul(4096).wrapping_add((rng.next() % (6 * 4096)) as u32);
        let mut writes = Vec::new();
        for _ in 0..(rng.next() % 6) {
            writes.push((addr(rng), (rng.next() % 256) as u8));
        }
        let m = build(&pages, &writes);
        let (ps, ws) = (fmt_pages(&pages), fmt_writes(&writes));

        // ε^μ, sometimes with a start near 2^64 so the raw indices wrap.
        let start: u64 = if rng.next() % 5 == 0 {
            u64::MAX - (rng.next() % 16)
        } else {
            addr(rng) as u64 + ((rng.next() % 3) << 32)
        };
        let len: u64 = match rng.next() % 4 {
            0 => rng.next() % 9,
            1 => rng.next() % (3 * 4096),
            2 => rng.next() % (1 << 33),
            _ => u64::MAX - (rng.next() % 4),
        };
        let wr = rng.next() % 2 == 0;
        let c = m.memory_exception(start, len, wr);
        writeln!(w, "pvm_mem {ps} {ws} exc {start} {len} {} {}", wr as u8, fmt_check(c))?;

        let a = addr(rng);
        let ln = (rng.next() % 9) as usize;
        writeln!(w, "pvm_mem {ps} {ws} load {a} {ln} {}", m.load(a, ln))?;

        let mut out = Vec::new();
        let rn = (rng.next() % 12) as usize;
        m.read_n(a, rn, &mut out);
        writeln!(w, "pvm_mem {ps} {ws} readn {a} {rn} {}", hex(&out))?;

        let mut m2 = build(&pages, &writes);
        let v = rng.spread();
        let sn = (rng.next() % 11) as usize;
        m2.store(a, sn, v);
        let mut win = Vec::new();
        m2.read_n(a.wrapping_sub(1), sn + 2, &mut win);
        writeln!(w, "pvm_mem {ps} {ws} store {a} {sn} {v} {}", hex(&win))?;
    }
    Ok(())
}
