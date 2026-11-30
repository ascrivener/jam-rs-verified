//! Differential cases for `jam_block`. Each line is checked by `lean/DiffTest/JamBlock.lean`.

use std::io::{self, Write};

use crate::codec::gen_header;
use crate::{hex, Lcg};

/// `header_hash <ten header fields> <hash>`: the fields as `codec::gen_header` writes them, and
/// `jam_block::encode::header_hash` with the proved Blake2b.
fn header_hash_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (h, fields) = gen_header(rng);
    let r = jam_block::encode::header_hash::<jam_hash::Blake2b>(&h);
    writeln!(w, "header_hash {fields} {}", hex(&r))
}

/// Writes every `jam-block` case.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 10 {
        header_hash_case(w, rng)?;
    }
    Ok(())
}
