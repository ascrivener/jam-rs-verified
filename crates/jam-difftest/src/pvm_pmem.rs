//! Differential cases for `crates/jam-pvm/src/pmem.rs`, checked by `lean/DiffTest/JamPvmPMem.lean`.
//!
//! As `pvm_memory.rs`, but for the page-based memory: each case builds a memory from page modes and
//! octet writes, then runs one operation:
//! `pvm_pmem <pages> <writes> exc <start> <n> <w> <result>`, `pvm_pmem <pages> <writes> load <a> <n> <x>`,
//! `pvm_pmem <pages> <writes> readn <a> <n> <hex>`, `pvm_pmem <pages> <writes> store <a> <n> <v> <hex>`
//! (the octets `a - 1 … a + n` after the store). Pages are `addr:r`, `addr:w` or `addr:n` (`set_page`
//! with an address in the page; `n` is `Perm::None`, which erases), writes `addr:value`; `-` is none.
//!
//! Every `PMem` holds a $2^{20}$-entry permission table, which the generated Lean evaluates as a list,
//! so there are fewer cases than for `memory.rs`, and exception ranges span a few pages. Loads and
//! stores land inside written pages (the in-page paths), across page boundaries and past $2^{32}$ (the
//! octet-by-octet paths), and in unwritten pages.

use crate::{hex, Lcg};
use jam_pvm::memory::MemCheck;
use jam_pvm::pmem::{PMem, Perm};
use std::io::{self, Write};

fn build(pages: &[(u32, Perm)], writes: &[(u32, u8)]) -> PMem {
    let mut m = PMem::empty();
    for &(a, p) in pages {
        m.set_page(a, p);
    }
    for &(a, v) in writes {
        m.write(a, v);
    }
    m
}

fn fmt_pages(pages: &[(u32, Perm)]) -> String {
    if pages.is_empty() {
        return "-".into();
    }
    let parts: Vec<String> = pages
        .iter()
        .map(|&(a, p)| {
            let c = match p {
                Perm::None => "n",
                Perm::Read => "r",
                Perm::Write => "w",
            };
            format!("{a}:{c}")
        })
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
    for _ in 0..n / 250 {
        // A window of four pages: near the bottom (panics), the middle, or the top (wrapping).
        let base: u32 = match rng.next() % 3 {
            0 => (rng.next() % 24) as u32,
            1 => (rng.next() % (1 << 20)) as u32,
            _ => (1 << 20) - 1 - (rng.next() % 3) as u32,
        };
        let page_addr = |k: u32, off: u32| base.wrapping_add(k).wrapping_mul(4096).wrapping_add(off);
        let mut pages = Vec::new();
        for k in 0..4u32 {
            let off = (rng.next() % 4096) as u32;
            match rng.next() % 4 {
                0 => {}
                1 => pages.push((page_addr(k, off), Perm::Read)),
                2 => pages.push((page_addr(k, off), Perm::Write)),
                _ => {
                    pages.push((page_addr(k, off), Perm::Write));
                    pages.push((page_addr(k, 0), Perm::None));
                }
            }
        }
        let addr = |rng: &mut Lcg| base.wrapping_mul(4096).wrapping_add((rng.next() % (4 * 4096)) as u32);
        let mut writes = Vec::new();
        for _ in 0..(rng.next() % 6) {
            writes.push((addr(rng), (rng.next() % 3) as u8 * 127)); // zeros included
        }
        let m = build(&pages, &writes);
        let (ps, ws) = (fmt_pages(&pages), fmt_writes(&writes));

        // ε^μ over at most a few pages, sometimes with a start near 2^64 so the raw indices wrap.
        let start: u64 = if rng.next() % 5 == 0 {
            u64::MAX - (rng.next() % 16)
        } else {
            addr(rng) as u64 + ((rng.next() % 3) << 32)
        };
        let len: u64 = match rng.next() % 3 {
            0 => rng.next() % 9,
            _ => rng.next() % (4 * 4096),
        };
        let wr = rng.next() % 2 == 0;
        let c = m.memory_exception(start, len, wr);
        writeln!(w, "pvm_pmem {ps} {ws} exc {start} {len} {} {}", wr as u8, fmt_check(c))?;

        // An address next to a written octet half the time, so the in-page paths run on allocated pages.
        let a = if !writes.is_empty() && rng.next() % 2 == 0 {
            writes[(rng.next() % writes.len() as u64) as usize].0.wrapping_add((rng.next() % 16) as u32).wrapping_sub(8)
        } else {
            addr(rng)
        };
        let ln = (rng.next() % 9) as usize;
        writeln!(w, "pvm_pmem {ps} {ws} load {a} {ln} {}", m.load(a, ln))?;

        let mut out = Vec::new();
        let rn = (rng.next() % 12) as usize;
        m.read_n(a, rn, &mut out);
        writeln!(w, "pvm_pmem {ps} {ws} readn {a} {rn} {}", hex(&out))?;

        let mut m2 = build(&pages, &writes);
        let v = rng.spread();
        let sn = (rng.next() % 11) as usize;
        m2.store(a, sn, v);
        let mut win = Vec::new();
        m2.read_n(a.wrapping_sub(1), sn + 2, &mut win);
        writeln!(w, "pvm_pmem {ps} {ws} store {a} {sn} {v} {}", hex(&win))?;
    }
    Ok(())
}
