//! Differential tests of the Rust crates against the executable Lean that Aeneas generates from
//! them (`lean/DiffTest.lean`).
//!
//! This binary runs the Rust functions on boundary and pseudo-random inputs and writes one line per
//! case: the function, its inputs and the Rust output, octets in hex (`-` for none). The Lean side
//! runs the generated function on the same inputs and fails on any difference. The proofs relate
//! the generated Lean to jam-lean; these tests check, empirically, that the generated Lean behaves
//! like the compiled Rust, i.e. they exercise the trusted base (rustc, Charon, Aeneas and its
//! standard-library models).
//!
//! Usage: `cargo run -p jam-difftest -- [N]` (N random cases per function, default 20000).
//!
//! The memory-heavy PVM tags (`psi`, `psim`, `pvm_std`, `pvm_xmem`) run fewer cases than N suggests,
//! because each memory write rebuilds a 4096-entry page in the generated Lean, which is a list (see
//! `docs/jam-pvm.md`). `DIFFTEST_SCALE=full` restores their full counts; the nightly
//! `difftest-full` workflow runs that way. `DIFFTEST_TAGS` / `DIFFTEST_SKIP_TAGS` (comma-separated)
//! keep or drop tags, so CI can split the cases across parallel jobs.

//!
//! Each crate's cases live in their own module (`src/<crate>.rs`, checked by
//! `lean/DiffTest/<Crate>.lean`); a new crate adds one `mod` line and one call in `main`.

mod assurances;
mod accumulate;
mod accseq;
mod authorization;
mod blocks;
mod account;
mod bandersnatch;
mod block;
mod codec;
mod collections;
mod crypto_field;
mod ed25519;
mod hash;
mod disputes;
mod history;
mod preimages;
mod pvm;
mod pvm_blob;
mod pvm_memory;
mod pvm_gas;
mod pvm_exec_mem;
mod ring;
mod reports;
mod safrole;
mod shuffle;
mod statistics;
mod trie;
mod work;

use std::fmt::Write as _;
use std::io::{self, BufWriter, Write};

/// Whether `DIFFTEST_SCALE=full` is set: the memory-heavy tags run their full case counts.
fn full_scale() -> bool {
    std::env::var("DIFFTEST_SCALE").map_or(false, |v| v == "full")
}

/// A fixed-seed 64-bit LCG (Knuth's MMIX constants), so the cases are reproducible.
///
/// `next` returns the state through splitmix64's finaliser. The raw state is not usable directly:
/// its bit k repeats with period 2^(k+1), so `next() % 2` would alternate, and a generator that draws
/// a fixed number of values between two `% 2` choices would always take the same branch.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    /// A value whose bit length is spread over 0..=64, so small and large values both occur.
    fn spread(&mut self) -> u64 {
        let x = self.next();
        match self.next() % 65 {
            64 => 0,
            s => x >> s,
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    let mut s = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

/// Writes only the case lines whose tag (first word) passes the `DIFFTEST_TAGS` /
/// `DIFFTEST_SKIP_TAGS` filters (comma-separated tags). CI runs the memory-heavy tags in a job of
/// their own (`DIFFTEST_TAGS`) and the rest in another (`DIFFTEST_SKIP_TAGS`); the cases are the
/// same either way, since every module still runs and draws from the one generator.
struct TagFilter<W: Write> {
    out: W,
    only: Option<Vec<String>>,
    skip: Vec<String>,
    line: Vec<u8>,
}

impl<W: Write> TagFilter<W> {
    fn keep(&self) -> bool {
        let tag = self.line.split(|&b| b == b' ').next().unwrap_or(&[]);
        let tag = std::str::from_utf8(tag).unwrap_or("");
        self.only.as_ref().map_or(true, |o| o.iter().any(|t| t == tag)) && !self.skip.iter().any(|t| t == tag)
    }
}

impl<W: Write> Write for TagFilter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        for &b in buf {
            self.line.push(b);
            if b == b'\n' {
                if self.keep() {
                    self.out.write_all(&self.line)?;
                }
                self.line.clear();
            }
        }
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}

fn tag_list(var: &str) -> Option<Vec<String>> {
    std::env::var(var).ok().map(|v| v.split(',').map(|t| t.trim().to_string()).filter(|t| !t.is_empty()).collect())
}

fn main() -> io::Result<()> {
    let n: usize = std::env::args().nth(1).map_or(20_000, |s| s.parse().expect("N"));
    let mut w = TagFilter {
        out: BufWriter::new(io::stdout().lock()),
        only: tag_list("DIFFTEST_TAGS"),
        skip: tag_list("DIFFTEST_SKIP_TAGS").unwrap_or_default(),
        line: Vec::new(),
    };
    let mut rng = Lcg(0x6a61_6d2d_7273_2d76); // "jam-rs-v"
    codec::cases(&mut w, &mut rng, n)?;
    shuffle::cases(&mut w, &mut rng, n)?;
    pvm::cases(&mut w, &mut rng, n)?;
    pvm_blob::cases(&mut w, &mut rng, n)?;
    pvm_gas::cases(&mut w, &mut rng, n)?;
    pvm_exec_mem::cases(&mut w, &mut rng, n)?;
    trie::cases(&mut w, &mut rng, n)?;
    collections::cases(&mut w, &mut rng, n)?;
    work::cases(&mut w, &mut rng, n)?;
    pvm_memory::cases(&mut w, &mut rng, n)?;
    crypto_field::cases(&mut w, &mut rng, n)?;
    bandersnatch::cases(&mut w, &mut rng, n)?;
    authorization::cases(&mut w, &mut rng, n)?;
    account::cases(&mut w, &mut rng, n)?;
    ring::cases(&mut w, &mut rng)?;
    statistics::cases(&mut w, &mut rng, n)?;
    hash::cases(&mut w, &mut rng, n)?;
    ed25519::cases(&mut w, &mut rng, n)?;
    blocks::cases(&mut w, &mut rng, n)?;
    assurances::cases(&mut w, &mut rng, n)?;
    reports::cases(&mut w, &mut rng, n)?;
    accumulate::cases(&mut w, &mut rng, n)?;
    accumulate::ctx_cases(&mut w, &mut rng, n)?;
    accumulate::priv_cases(&mut w, &mut rng, n)?;
    accumulate::acct_cases(&mut w, &mut rng, n)?;
    accumulate::rest_cases(&mut w, &mut rng, n)?;
    accseq::cases(&mut w, &mut rng, n)?;
    block::cases(&mut w, &mut rng, n)?;
    disputes::cases(&mut w, &mut rng, n)?;
    history::cases(&mut w, &mut rng, n)?;
    safrole::cases(&mut w, &mut rng, n)?;
    preimages::cases(&mut w, &mut rng, n)?;
    w.flush()
}
