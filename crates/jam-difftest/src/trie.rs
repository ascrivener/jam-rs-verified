//! Differential cases for `jam_trie` (GP Appendix D). Each line is checked by the `trie_*` arms of
//! `lean/DiffTest.lean`.

use std::io::{self, Write};

use crate::{hex, Lcg};

/// Blake2b-256 from the `blake2` crate, as the hash parameter of `jam_trie`. The Lean side uses
/// jam-lean's own `JAM.Blake2b.hash256`, so the hashing cases also check one against the other.
struct Blake2b256;
impl jam_trie::Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

/// `trie_branch <l> <r> <node>`.
fn branch_case(w: &mut impl Write, l: &[u8; 32], r: &[u8; 32]) -> io::Result<()> {
    let n = jam_trie::branch(l, r);
    writeln!(w, "trie_branch {} {} {}", hex(l), hex(r), hex(&n))
}

/// `trie_leaf <k> <v> <node>`, hashing with Blake2b-256.
fn leaf_case(w: &mut impl Write, k: &[u8; 31], v: &[u8]) -> io::Result<()> {
    let n = jam_trie::leaf::<Blake2b256>(k, v);
    writeln!(w, "trie_leaf {} {} {}", hex(k), hex(v), hex(&n))
}

/// `trie_bit <k> <i> <0|1>`.
fn bit_case(w: &mut impl Write, k: &[u8; 31], i: usize) -> io::Result<()> {
    let b = jam_trie::bit(k, i);
    writeln!(w, "trie_bit {} {i} {}", hex(k), b as u8)
}

fn bytes(rng: &mut Lcg, len: usize) -> Vec<u8> {
    (0..len).map(|_| rng.next() as u8).collect()
}

/// The trie cases: every value length up to 70 and every bit index up to 300 on one key, both
/// all-zero/all-one branches, then `n / 20` random branches, leaves and bits.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let k: [u8; 31] = bytes(rng, 31).try_into().unwrap();
    for len in 0..=70 {
        leaf_case(w, &k, &bytes(rng, len))?;
    }
    for i in 0..=300 {
        bit_case(w, &k, i)?;
    }
    branch_case(w, &[0; 32], &[0xff; 32])?;
    branch_case(w, &[0xff; 32], &[0; 32])?;
    for c in 0..n / 20 {
        let l: [u8; 32] = bytes(rng, 32).try_into().unwrap();
        let r: [u8; 32] = bytes(rng, 32).try_into().unwrap();
        branch_case(w, &l, &r)?;
        let k: [u8; 31] = bytes(rng, 31).try_into().unwrap();
        let v = bytes(rng, c % 80);
        leaf_case(w, &k, &v)?;
        bit_case(w, &k, c % 260)?;
    }
    Ok(())
}
