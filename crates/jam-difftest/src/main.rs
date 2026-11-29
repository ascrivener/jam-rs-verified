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
//! `difftest-full` workflow runs that way.

//!
//! Each crate's cases live in their own module (`src/<crate>.rs`, checked by
//! `lean/DiffTest/<Crate>.lean`); a new crate adds one `mod` line and one call in `main`.

mod codec;
mod collections;
mod pvm;
mod pvm_blob;
mod pvm_memory;
mod pvm_gas;
mod pvm_exec_mem;
mod shuffle;
mod trie;

use std::fmt::Write as _;
use std::io::{self, BufWriter, Write};

/// Whether `DIFFTEST_SCALE=full` is set: the memory-heavy tags run their full case counts.
fn full_scale() -> bool {
    std::env::var("DIFFTEST_SCALE").map_or(false, |v| v == "full")
}

/// A fixed-seed 64-bit LCG (Knuth's MMIX constants), so the cases are reproducible.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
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

fn main() -> io::Result<()> {
    let n: usize = std::env::args().nth(1).map_or(20_000, |s| s.parse().expect("N"));
    let mut w = BufWriter::new(io::stdout().lock());
    let mut rng = Lcg(0x6a61_6d2d_7273_2d76); // "jam-rs-v"
    codec::cases(&mut w, &mut rng, n)?;
    shuffle::cases(&mut w, &mut rng, n)?;
    pvm::cases(&mut w, &mut rng, n)?;
    pvm_blob::cases(&mut w, &mut rng, n)?;
    pvm_gas::cases(&mut w, &mut rng, n)?;
    pvm_exec_mem::cases(&mut w, &mut rng, n)?;
    trie::cases(&mut w, &mut rng, n)?;
    collections::cases(&mut w, &mut rng, n)?;
    pvm_memory::cases(&mut w, &mut rng, n)?;
    w.flush()
}
