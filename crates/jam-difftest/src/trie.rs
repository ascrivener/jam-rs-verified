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

/// Entries as `key:value` in hex, joined by `,` (`-` for none).
fn entries(d: &[jam_trie::Entry]) -> String {
    let es: Vec<String> = d.iter().map(|(k, v)| format!("{}:{}", hex(k), hex(v))).collect();
    if es.is_empty() {
        "-".to_string()
    } else {
        es.join(",")
    }
}

/// `trie_root <entries> <root>`, hashing with Blake2b-256.
fn root_case(w: &mut impl Write, d: &[jam_trie::Entry]) -> io::Result<()> {
    let r = jam_trie::root::<Blake2b256>(d);
    writeln!(w, "trie_root {} {}", entries(d), hex(&r))
}

/// `trie_from_sorted <entries> <0|1>`: whether `SortedEntries::from_sorted` accepts them.
fn from_sorted_case(w: &mut impl Write, d: &[jam_trie::Entry]) -> io::Result<()> {
    let ok = jam_trie::SortedEntries::from_sorted(d.to_vec()).is_some();
    writeln!(w, "trie_from_sorted {} {}", entries(d), ok as u8)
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
    // Roots and the order check: up to 12 entries, keys that often share long prefixes (and
    // sometimes coincide, exercising the fuel bound), sorted, as drawn, and reversed. Few roots:
    // the interpreted Lean is slow on them.
    for c in 0..n / 200 {
        let m = c % 13;
        let base: [u8; 31] = bytes(rng, 31).try_into().unwrap();
        let mut d: Vec<jam_trie::Entry> = (0..m)
            .map(|_| {
                let mut k = base;
                let flip = (rng.next() % 260) as usize;
                if flip < 248 {
                    k[flip / 8] ^= 0x80 >> (flip % 8);
                }
                let vl = (rng.next() % 40) as usize;
                (k, bytes(rng, vl))
            })
            .collect();
        root_case(w, &d)?;
        from_sorted_case(w, &d)?;
        d.sort();
        from_sorted_case(w, &d)?;
        d.reverse();
        from_sorted_case(w, &d)?;
    }
    Ok(())
}
