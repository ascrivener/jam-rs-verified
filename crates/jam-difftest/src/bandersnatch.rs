//! Differential cases for `jam_bandersnatch` (the Thin VRF). Each line is checked by
//! `lean/DiffTest/JamBandersnatch.lean`, which runs the generated Lean on the same octets with
//! jam-lean's SHA-512 as the hash (`Bridge.sha512Inst`); here the hash is the crate tests' FIPS
//! 180-4 SHA-512. Empty octet strings are written `-`.
//!
//! * `bs_h2c <data> <point>`: hash_to_curve, its encoding (or `-` if none).
//! * `bs_verify <key> <ctx> <msg> <sig> <0|1>`: Thin VRF verification.
//! * `bs_output <sig> <out>`: the VRF output.
//!
//! The 7 Draft 35 vectors, then cases with one octet of the key, context, message or signature
//! changed (each reaches a different rejection path or the final equation) and random octets.
//! The generated Lean runs interpreted, about a minute per full verification, so by default only
//! the first vector is verified and hashed to the curve, plus three changed cases (random octets as
//! the signature, a changed key, a changed message); `DIFFTEST_SCALE=full` (the nightly) runs all 7
//! vectors and 24 changed cases. `DIFFTEST_SCALE=oracle` runs all 7 vectors and 1000 changed cases,
//! for the compiled oracle (`oracle/`), which checks them against jam-lean in seconds.

use std::io::{self, Write};

use crate::{full_scale, hex, Lcg};
use jam_bandersnatch::{codec, h2c, thin};

#[allow(dead_code)]
#[path = "../../jam-bandersnatch/tests/common/mod.rs"]
mod sha;
use sha::{unhex, TestSha};

const VECTORS: &str = include_str!("../../jam-bandersnatch/tests/vectors/bandersnatch_thin.txt");

/// Octets as hex, `-` if empty.
fn hx(b: &[u8]) -> String {
    if b.is_empty() {
        "-".to_string()
    } else {
        hex(b)
    }
}

fn verify_case(w: &mut impl Write, k: &[u8], c: &[u8], m: &[u8], s: &[u8]) -> io::Result<()> {
    let b = thin::verify::<TestSha>(k, c, m, s);
    writeln!(w, "bs_verify {} {} {} {} {}", hx(k), hx(c), hx(m), hx(s), b as u8)
}

fn output_case(w: &mut impl Write, s: &[u8]) -> io::Result<()> {
    writeln!(w, "bs_output {} {}", hx(s), hex(&thin::output::<TestSha>(s)))
}

fn h2c_case(w: &mut impl Write, d: &[u8]) -> io::Result<()> {
    match h2c::hash_to_curve::<TestSha>(d) {
        Some(p) => writeln!(w, "bs_h2c {} {}", hx(d), hex(&codec::encode(&p))),
        None => writeln!(w, "bs_h2c {} -", hx(d)),
    }
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let vs: Vec<Vec<&str>> = VECTORS
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split(' ').collect())
        .collect();
    let oracle = std::env::var("DIFFTEST_SCALE").map_or(false, |v| v == "oracle");
    let full = full_scale() || oracle;
    let mut parts = Vec::new();
    for (idx, f) in vs.iter().enumerate() {
        let (pk, alpha, ad) = (unhex(f[2]), unhex(f[3]), unhex(f[4]));
        let mut sig = unhex(f[6]);
        sig.extend(unhex(f[8]));
        sig.extend(unhex(f[9]));
        if full || idx == 0 {
            h2c_case(w, &alpha)?;
            verify_case(w, &pk, &alpha, &ad, &sig)?;
        }
        output_case(w, &sig)?;
        parts.push((pk, alpha, ad, sig));
    }
    let count = if oracle { n.min(1000) } else if full { n.min(24) } else { n.min(3) };
    for t in 0..count {
        let pick = if full { (rng.next() as usize) % parts.len() } else { 0 };
        let (pk, alpha, ad, sig) = parts[pick].clone();
        let (mut k, mut c, mut m, mut s) = (pk, alpha, ad, sig);
        // reduced: random signature octets, a changed key, a changed message
        let which = if full { rng.next() % 5 } else { [4, 0, 2][t] };
        let flip = |v: &mut Vec<u8>, rng: &mut Lcg| {
            if v.is_empty() {
                v.push(rng.next() as u8);
            } else {
                let i = (rng.next() as usize) % v.len();
                v[i] ^= 1 << (rng.next() % 8);
            }
        };
        match which {
            0 => flip(&mut k, rng),
            1 => flip(&mut c, rng),
            2 => flip(&mut m, rng),
            3 => flip(&mut s, rng),
            _ => {
                let len = (rng.next() as usize) % 100;
                s = (0..len).map(|_| rng.next() as u8).collect();
            }
        }
        verify_case(w, &k, &c, &m, &s)?;
        output_case(w, &s)?;
        if full {
            h2c_case(w, &c)?;
        }
    }
    Ok(())
}
