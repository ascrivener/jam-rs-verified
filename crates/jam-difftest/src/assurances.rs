//! Differential cases for `jam_assurances` (GP §11.2). Each line is checked by
//! `lean/DiffTest/JamAssurances.lean`.
//!
//! Crypto: Blake2b-256 from the `blake2` crate (jam-lean's `JAM.Blake2b.hash256` on the Lean side)
//! and a stub `EdVerify` that accepts exactly when the signature's first octet is the key's (the same
//! stub on both sides). Ed25519 itself has its own cases (`ed25519.rs`). Inputs are biased towards
//! passing the checks, so the availability and ρ′ computations run.

use std::io::{self, Write};

use jam_assurances::{assurances, AssurancesInput};
use jam_codec::{Assurance, AvailAssignment, Encode};

use crate::blocks::{bits_text, rr, gen_guarantee, hash, join, rho_encoding, rho_text, sig};
use crate::{hex, Lcg};

pub struct Blake2b256;
impl jam_shuffle::Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

/// Accepts exactly when the signature's first octet equals the key's.
pub struct StubEd;
impl jam_ed25519::EdVerify for StubEd {
    fn ed_verify(key: &[u8], _msg: &[u8], sig: &[u8]) -> bool {
        !key.is_empty() && !sig.is_empty() && sig[0] == key[0]
    }
}

/// `assurances <timeout> <slot> <parent> <keys> <post_count> <rho> <xs> <out>`: `keys` comma-separated
/// hex, `rho` as in `blocks.rs`, `xs` comma-separated `bits:v:sig`; `out` is `err:<index>` or
/// `ok:<R>;<rho′>`, `R` the reports' encodings comma-separated (`.` if none) and `rho′` as
/// `blocks::rho_encoding`.
fn assurances_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let v = 1 + (rr(rng, 6)) as usize;
    let keys: Vec<[u8; 32]> = (0..v).map(|_| hash(rng)).collect();
    let cores = (rr(rng, 4)) as usize;
    let slot = 10 + (rr(rng, 10)) as u32;
    let timeout = (rr(rng, 6)) as u32;
    let rho: Vec<Option<AvailAssignment>> = (0..cores)
        .map(|_| {
            if rr(rng, 3) == 0 {
                None
            } else {
                Some(AvailAssignment { guarantee: gen_guarantee(rng), time: slot - (rr(rng, 8)) as u32 })
            }
        })
        .collect();
    let parent = hash(rng);
    let mut assurers: Vec<u16> = (0..v as u16).filter(|_| rr(rng, 2) == 0).collect();
    match rr(rng, 8) {
        0 => assurers.reverse(),
        1 => assurers.push(v as u16 + (rr(rng, 3)) as u16),
        _ => {}
    }
    let xs: Vec<Assurance> = assurers
        .iter()
        .map(|&a| {
            let bitfield: Vec<bool> = (0..cores)
                .map(|c| rho[c].is_some() && rr(rng, 4) != 0 || rr(rng, 16) == 0)
                .collect();
            let mut s = sig(rng);
            if (a as usize) < v && rr(rng, 10) != 0 {
                s[0] = keys[a as usize][0];
            }
            Assurance { bitfield, assurer: a, signature: s }
        })
        .collect();
    let post = match rr(rng, 6) {
        0 => v as u32 + 1,
        _ => v as u32,
    };
    let i = AssurancesInput { slot, parent, active_ed: keys, post_active_count: post };
    let rho_s = rho_text(&rho);
    let xs_s = join(
        xs.iter().map(|a| format!("{}:{}:{}", bits_text(&a.bitfield), a.assurer, hex(&a.signature))).collect(),
        ",",
    );
    let keys_s = join(i.active_ed.iter().map(|k| hex(k)).collect(), ",");
    let out = match assurances::<Blake2b256, StubEd>(timeout, &i, rho, &xs) {
        Err(e) => format!("err:{}", e as u8),
        Ok((rs, rho2)) => {
            let r = if rs.is_empty() {
                ".".to_string()
            } else {
                rs.iter()
                    .map(|r| {
                        let mut e = Vec::new();
                        r.encode(&mut e);
                        hex(&e)
                    })
                    .collect::<Vec<_>>()
                    .join(",")
            };
            format!("ok:{};{}", r, rho_encoding(&rho2))
        }
    };
    writeln!(w, "assurances {timeout} {} {} {keys_s} {} {rho_s} {xs_s} {out}", i.slot, hex(&i.parent), i.post_active_count)
}

/// All assurances cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 200 {
        assurances_case(w, rng)?;
    }
    Ok(())
}
