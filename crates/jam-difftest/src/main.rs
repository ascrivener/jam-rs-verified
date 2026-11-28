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
//! Each crate's cases live in their own module (and `lean/DiffTest/<Crate>.lean` on the Lean side);
//! a new crate adds one `mod` line and one call below.

mod codec;
mod common;
mod shuffle;

use common::Lcg;
use std::io::{self, BufWriter, Write};

fn main() -> io::Result<()> {
    let n: usize = std::env::args().nth(1).map_or(20_000, |s| s.parse().expect("N"));
    let mut w = BufWriter::new(io::stdout().lock());
    let mut rng = Lcg(0x6a61_6d2d_7273_2d76); // "jam-rs-v"
    codec::cases(&mut w, &mut rng, n)?;
    shuffle::cases(&mut w, &mut rng, n)?;
    w.flush()
}
