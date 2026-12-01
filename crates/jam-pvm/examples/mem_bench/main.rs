//! Compares the PVM memory (`memory::Memory`, page-based) with the sorted-map memory it replaced
//! (`sorted.rs`, a copy of the old `memory.rs`) on a multi-megabyte image. Run with `cargo run --release -p jam-pvm --example mem_bench [MiB]`.
//!
//! `empty()` (the cost of a fresh memory per invocation), then three workloads, each reported in ns
//! per operation:
//! - `init`: write an image of the given size octet by octet, in ascending order, as `standard_init`
//!   writes the program's data sections;
//! - `load`: 8-octet loads at random addresses inside the image;
//! - `store`: 8-octet stores at random addresses in a fresh (never written) region, as a program's
//!   stack and heap are written. Each sorted-map store to a fresh address shifts the entries above it;
//! - `check`: the access check (`memory_exception`) of an 8-octet read at a random address in the
//!   image, whose pages are writable.
//!
//! The sorted-map memory runs fewer operations where it is slow; the per-operation figures compare.

mod sorted;

use jam_pvm::memory::{MemCheck, Memory as Paged, Perm};
use sorted::{Access, Memory};
use std::hint::black_box;
use std::time::Instant;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        z >> 16
    }
}

const BASE: u32 = 0x1_0000; // image start
const FRESH: u32 = 0x8000_0000; // fresh region start
const FRESH_LEN: u32 = 1 << 20;

fn ns_per(start: Instant, ops: usize) -> f64 {
    start.elapsed().as_nanos() as f64 / ops as f64
}

fn main() {
    let mib: u32 = std::env::args().nth(1).map_or(4, |s| s.parse().expect("MiB"));
    let len = mib << 20;
    let loads = 1_000_000;
    let fast_stores = 1_000_000;
    let slow_stores = 2_000;

    // empty(): the per-invocation cost.
    let empties = 1000;
    let t = Instant::now();
    for _ in 0..empties {
        black_box(Paged::empty());
    }
    let p_empty = ns_per(t, empties);
    let t = Instant::now();
    for _ in 0..empties {
        black_box(Memory::empty());
    }
    let m_empty = ns_per(t, empties);

    // Page memory
    let mut p = Paged::empty();
    let t = Instant::now();
    for k in 0..len {
        p.write(BASE + k, k as u8);
    }
    for k in 0..(len / 4096) {
        p.set_page(BASE + 4096 * k, Perm::Write);
    }
    let p_init = ns_per(t, len as usize);
    let mut rng = Lcg(1);
    let t = Instant::now();
    let mut acc = 0u64;
    for _ in 0..loads {
        acc = acc.wrapping_add(p.load(BASE + (rng.next() % (len as u64 - 8)) as u32, 8));
    }
    let p_load = ns_per(t, loads);
    black_box(acc);
    let t = Instant::now();
    for _ in 0..fast_stores {
        p.store(FRESH + (rng.next() % (FRESH_LEN as u64 - 8)) as u32, 8, rng.next());
    }
    let p_store = ns_per(t, fast_stores);
    // Permission checks: `memory_exception` for 8-octet reads at random addresses in the image.
    let mut p_ok = 0u32;
    let t = Instant::now();
    for _ in 0..loads {
        let a = BASE as u64 + rng.next() % (len as u64 - 8);
        if p.memory_exception(a, 8, false) == MemCheck::Ok {
            p_ok += 1;
        }
    }
    let p_check = ns_per(t, loads);

    // Sorted-map Memory
    let mut m = Memory::empty();
    let t = Instant::now();
    for k in 0..len {
        m.write(BASE + k, k as u8);
    }
    for k in 0..(len / 4096) {
        m.set_page((BASE + 4096 * k) / 4096, Access::Write);
    }
    let m_init = ns_per(t, len as usize);
    let mut rng = Lcg(1);
    let t = Instant::now();
    let mut acc = 0u64;
    for _ in 0..loads {
        acc = acc.wrapping_add(m.load(BASE + (rng.next() % (len as u64 - 8)) as u32, 8));
    }
    let m_load = ns_per(t, loads);
    black_box(acc);
    let t = Instant::now();
    for _ in 0..slow_stores {
        m.store(FRESH + (rng.next() % (FRESH_LEN as u64 - 8)) as u32, 8, rng.next());
    }
    let m_store = ns_per(t, slow_stores);
    let mut m_ok = 0u32;
    let t = Instant::now();
    for _ in 0..loads {
        let a = BASE as u64 + rng.next() % (len as u64 - 8);
        if m.memory_exception(a, 8, false) == MemCheck::Ok {
            m_ok += 1;
        }
    }
    let m_check = ns_per(t, loads);
    assert_eq!(p_ok, m_ok);

    // The two agree on what they hold.
    for k in (0..len).step_by(4093) {
        assert_eq!(p.read(BASE + k), m.read(BASE + k));
    }

    println!("image {mib} MiB");
    println!("{:<8} {:>14} {:>14} {:>9}", "op", "sorted ns/op", "paged ns/op", "speed-up");
    for (name, a, b) in [("empty", m_empty, p_empty), ("init", m_init, p_init), ("load", m_load, p_load), ("store", m_store, p_store), ("check", m_check, p_check)] {
        println!("{name:<8} {a:>14.1} {b:>14.1} {:>8.1}x", a / b);
    }
}
