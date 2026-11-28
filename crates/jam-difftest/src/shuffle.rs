//! Differential cases for `crates/jam-shuffle`; checked by `lean/DiffTest/JamShuffle.lean`.

use crate::common::{nums, Lcg};
use std::io::{self, Write};

/// `shuffle <s> <r> <output>`: `output` is `jam_shuffle::shuffle(s, r)`, all `u32` lists.
fn shuffle_case(w: &mut impl Write, s: &[u32], r: &[u32]) -> io::Result<()> {
    let out = jam_shuffle::shuffle(s.to_vec(), r);
    writeln!(w, "shuffle {} {} {}", nums(s), nums(r), nums(&out))
}

/// Writes every `jam-shuffle` case.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // shuffle: lengths 0..=40 over [0, 1, ...]; entropy that is short, exact or long, with values
    // near 0, near the lengths and near u32::MAX.
    for _ in 0..n / 10 {
        let len = (rng.next() % 41) as usize;
        let s: Vec<u32> = (0..len as u32).collect();
        let rlen = match rng.next() % 4 {
            0 => (rng.next() % (len as u64 + 1)) as usize,
            1 => len,
            _ => len + (rng.next() % 5) as usize,
        };
        let r: Vec<u32> = (0..rlen)
            .map(|_| match rng.next() % 3 {
                0 => (rng.next() % 50) as u32,
                1 => u32::MAX - (rng.next() % 50) as u32,
                _ => rng.next() as u32,
            })
            .collect();
        shuffle_case(w, &s, &r)?;
    }
    Ok(())
}
