//! Differential cases for `jam_history` (GP §7, Appendix E). Each line is checked by the `hist_*`
//! arms of `lean/DiffTest/JamHistory.lean`.
//!
//! The Keccak parameter here is a toy hash defined identically on both sides (`toy` below and
//! `DiffTest.JamHistory.toy`): these cases check the generated Lean against the compiled Rust, not
//! Keccak itself, which is a parameter of the theorems.

use std::io::{self, Write};

use jam_codec::Hash;
use jam_history::{
    acc_out_root, encode_mmr, merkle_root, mmr_append, super_peak, AccOutput, Keccak256,
};

use crate::{hex, Lcg};

/// The toy hash: position-weighted wrapping sums, then the length into octet 0.
pub fn toy(m: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    for (i, &b) in m.iter().enumerate() {
        let k = i % 32;
        h[k] = h[k].wrapping_mul(31).wrapping_add(b).wrapping_add(i as u8);
    }
    h[0] ^= m.len() as u8;
    h
}

struct Toy;
impl Keccak256 for Toy {
    fn keccak256(m: &[u8]) -> [u8; 32] {
        toy(m)
    }
}

fn hash(rng: &mut Lcg, alphabet: &[Hash]) -> Hash {
    alphabet[(rng.next() % alphabet.len() as u64) as usize]
}

/// A belt: peaks as hex or `_` for none, comma-separated, `-` for none at all.
fn belt_s(b: &[Option<Hash>]) -> String {
    if b.is_empty() {
        "-".to_string()
    } else {
        b.iter()
            .map(|p| p.map_or("_".to_string(), |h| hex(&h)))
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn gen_belt(rng: &mut Lcg, alphabet: &[Hash]) -> Vec<Option<Hash>> {
    (0..rng.next() % 7)
        .map(|_| {
            if rng.next() % 2 == 0 {
                Some(hash(rng, alphabet))
            } else {
                None
            }
        })
        .collect()
}

/// `hist_append <belt> <l> <out>`.
fn append_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let b = gen_belt(rng, alphabet);
    let l = hash(rng, alphabet);
    let out = mmr_append::<Toy>(b.clone(), l);
    writeln!(w, "hist_append {} {} {}", belt_s(&b), hex(&l), belt_s(&out))
}

/// `hist_super <belt> <out>`.
fn super_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let b = gen_belt(rng, alphabet);
    writeln!(
        w,
        "hist_super {} {}",
        belt_s(&b),
        hex(&super_peak::<Toy>(&b))
    )
}

/// `hist_root <items> <out>`: items as hex (`.` for an empty item), comma-separated, `-` for none.
fn root_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let items: Vec<Vec<u8>> = (0..rng.next() % 12)
        .map(|_| (0..rng.next() % 40).map(|_| rng.next() as u8).collect())
        .collect();
    let s = if items.is_empty() {
        "-".to_string()
    } else {
        items
            .iter()
            .map(|x| {
                if x.is_empty() {
                    ".".to_string()
                } else {
                    hex(x)
                }
            })
            .collect::<Vec<_>>()
            .join(",")
    };
    writeln!(w, "hist_root {s} {}", hex(&merkle_root::<Toy>(&items)))
}

/// `hist_acc <theta> <out>`: outputs as `service:hash`, comma-separated, `-` for none.
fn acc_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let theta: Vec<AccOutput> = (0..rng.next() % 9)
        .map(|_| AccOutput {
            service: if rng.next() % 4 == 0 {
                u32::MAX
            } else {
                rng.next() as u32
            },
            hash: hash(rng, alphabet),
        })
        .collect();
    let s = if theta.is_empty() {
        "-".to_string()
    } else {
        theta
            .iter()
            .map(|o| format!("{}:{}", o.service, hex(&o.hash)))
            .collect::<Vec<_>>()
            .join(",")
    };
    writeln!(w, "hist_acc {s} {}", hex(&acc_out_root::<Toy>(&theta)))
}

/// `hist_mmr_enc <belt> <out>`: $\mathcal{E}_M$ of the belt, appended to one prefix octet.
fn mmr_enc_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let b = gen_belt(rng, alphabet);
    let mut out = vec![7u8];
    encode_mmr(&b, &mut out);
    writeln!(w, "hist_mmr_enc {} {}", belt_s(&b), hex(&out))
}

/// All history cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let alphabet: Vec<Hash> = (0..4)
        .map(|_| {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = rng.next() as u8;
            }
            h
        })
        .collect();
    for _ in 0..n / 20 {
        append_case(w, rng, &alphabet)?;
        super_case(w, rng, &alphabet)?;
        root_case(w, rng)?;
        acc_case(w, rng, &alphabet)?;
    }
    for _ in 0..n / 20 {
        mmr_enc_case(w, rng, &alphabet)?;
    }
    Ok(())
}
