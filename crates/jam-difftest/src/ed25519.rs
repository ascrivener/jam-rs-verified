//! Differential cases for `jam_ed25519` (Ed25519 under ZIP 215). Each line is checked by the
//! `ed_verify` arm of `lean/DiffTest/JamEd25519.lean`.
//!
//! SHA-512 is the test implementation of `crates/jam-ed25519/tests/common` on the Rust side and
//! jam-lean's own SHA-512 (`Bridge.sha512Inst`) on the Lean side, so these cases also check one
//! against the other. A full verification takes about 15 s in the Lean interpreter, so only 6 of
//! jam-lean's 332 vectors run by default and 40 under `DIFFTEST_SCALE=full` (spread over the file);
//! the cheap rejection paths (wrong lengths, a non-canonical $S$) run at the usual rate.

use std::io::{self, Write};

use crate::blocks::rr;
use crate::{full_scale, hex, Lcg};

#[allow(dead_code)]
#[path = "../../jam-ed25519/tests/common/mod.rs"]
mod test_sha;

const VECTORS: &str = include_str!("../../jam-ed25519/tests/vectors/ed25519.txt");

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// `ed_verify <key> <msg> <sig> <0|1>`: the result of `verify::<TestSha>(key, msg, sig)`.
fn verify_case(w: &mut impl Write, key: &[u8], msg: &[u8], sig: &[u8]) -> io::Result<()> {
    let b = jam_ed25519::verify::<test_sha::TestSha>(key, msg, sig);
    writeln!(w, "ed_verify {} {} {} {}", hex(key), hex(msg), hex(sig), b as u8)
}

/// The group order $\ell$, little-endian.
const ELL: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10,
];

/// All Ed25519 cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // Vectors (jam-lean's file, zip215 column): a few spread over the file, more at full scale.
    let lines: Vec<&str> = VECTORS.lines().filter(|l| !l.trim().is_empty()).collect();
    let k = if full_scale() { 40 } else { 6 };
    for j in 0..k.min(lines.len()) {
        let f: Vec<&str> = lines[j * lines.len() / k].split_whitespace().collect();
        verify_case(w, &unhex(f[4]), &unhex(f[5]), &unhex(f[6]))?;
    }
    // Rejections before any curve arithmetic: a key or signature of the wrong length, or
    // $S \ge \ell$ (non-canonical).
    for _ in 0..n / 200 {
        let msg: Vec<u8> = (0..(rr(rng, 40)) as usize).map(|_| rng.next() as u8).collect();
        let klen = match rr(rng, 3) {
            0 => (rr(rng, 40)) as usize,
            _ => 32,
        };
        let key: Vec<u8> = (0..klen).map(|_| rng.next() as u8).collect();
        let mut sig: Vec<u8> = (0..64).map(|_| rng.next() as u8).collect();
        match rr(rng, 3) {
            0 => sig.truncate((rr(rng, 64)) as usize),
            _ => {
                // S = ℓ + small, or with the top octet set.
                let mut s = ELL;
                s[0] = s[0].wrapping_add((rr(rng, 3)) as u8);
                if rr(rng, 2) == 0 {
                    s[31] |= 0x80;
                }
                sig[32..].copy_from_slice(&s);
            }
        }
        verify_case(w, &key, &msg, &sig)?;
    }
    Ok(())
}
