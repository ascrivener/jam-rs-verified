//! Differential cases for `jam_shuffle` (GP Appendix F). Each line is checked by the `shuffle`,
//! `seq_from_hash` and `shuffle_hash` arms of `lean/DiffTest.lean`.

use std::io::{self, Write};

use crate::{hex, Lcg};

/// Comma-separated decimals; `-` for none.
fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    let v: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    v.join(",")
}

/// Blake2b-256 from the `blake2` crate, as the hash parameter of `jam_shuffle`. The Lean side
/// uses jam-lean's own `JAM.Blake2b.hash256`, so these cases also check one against the other.
struct Blake2b256;
impl jam_shuffle::Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

/// `shuffle <s> <r> <output>`: `output` is `jam_shuffle::shuffle(s, r)`, all `u32` lists.
fn shuffle_case(w: &mut impl Write, s: &[u32], r: &[u32]) -> io::Result<()> {
    let out = jam_shuffle::shuffle(s.to_vec(), r);
    writeln!(w, "shuffle {} {} {}", nums(s), nums(r), nums(&out))
}

/// `seq_from_hash <l> <h> <output>`: `output` is `seq_from_hash::<Blake2b256>(l, h)`.
fn seq_from_hash_case(w: &mut impl Write, l: usize, h: &[u8]) -> io::Result<()> {
    let out = jam_shuffle::seq_from_hash::<Blake2b256>(l, h);
    writeln!(w, "seq_from_hash {l} {} {}", hex(h), nums(&out))
}

/// `shuffle_hash <n> <h> <output>`: `output` is `shuffle_hash::<_, Blake2b256>([0, …, n−1], h)`.
fn shuffle_hash_case(w: &mut impl Write, n: usize, h: &[u8]) -> io::Result<()> {
    let s: Vec<u32> = (0..n as u32).collect();
    let out = jam_shuffle::shuffle_hash::<u32, Blake2b256>(s, h);
    writeln!(w, "shuffle_hash {n} {} {}", hex(h), nums(&out))
}

/// All shuffle cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // ℱ: lengths 0..=40 over [0, 1, ...]; entropy that is short, exact or long, with values near
    // 0, near the lengths and near u32::MAX.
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
    // F.3 with Blake2b-256: hashes of length 0..=40 (32 is the paper's), sequence lengths across
    // several 8-element blocks.
    for _ in 0..n / 100 {
        let hlen = match rng.next() % 3 {
            0 => 32,
            _ => (rng.next() % 41) as usize,
        };
        let h: Vec<u8> = (0..hlen).map(|_| rng.next() as u8).collect();
        let len = (rng.next() % 50) as usize;
        seq_from_hash_case(w, len, &h)?;
        shuffle_hash_case(w, len, &h)?;
    }
    Ok(())
}
