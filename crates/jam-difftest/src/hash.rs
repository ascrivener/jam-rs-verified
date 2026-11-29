//! Differential cases for `jam_hash` (GP §3.8). Each line is checked by the `blake2b256`, `keccak256` or
//! `sha512` arm of `lean/DiffTest/JamHash.lean`, against both the generated Lean and jam-lean's
//! own `JAM.Blake2b.hash256` / `JAM.Keccak.keccak256` / `JAM.Sha512.hash`.

use std::io::{self, Write};

use crate::{hex, Lcg};

/// `blake2b256 <msg> <digest>`: `digest` is `jam_hash::blake2b::hash256(msg)`. The Rust side also
/// checks it against the `blake2` crate, an independent implementation used only as a test oracle.
fn blake2b256_case(w: &mut impl Write, msg: &[u8]) -> io::Result<()> {
    let out = jam_hash::blake2b::hash256(msg);
    let oracle: [u8; 32] = {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(msg).into()
    };
    assert_eq!(out, oracle, "jam_hash Blake2b-256 differs from the blake2 crate on {}", hex(msg));
    writeln!(w, "blake2b256 {} {}", hex(msg), hex(&out))
}

/// `keccak256 <msg> <digest>`: `digest` is `jam_hash::keccak::keccak256(msg)`.
fn keccak256_case(w: &mut impl Write, msg: &[u8]) -> io::Result<()> {
    let out = jam_hash::keccak::keccak256(msg);
    writeln!(w, "keccak256 {} {}", hex(msg), hex(&out))
}

/// `sha512 <msg> <digest>`: `digest` is `jam_hash::sha512::sha512(msg)`.
fn sha512_case(w: &mut impl Write, msg: &[u8]) -> io::Result<()> {
    let out = jam_hash::sha512::sha512(msg);
    writeln!(w, "sha512 {} {}", hex(msg), hex(&out))
}

/// All hash cases. The block boundaries (0, 1, 127, 128, 129, 255, 256, 257 octets) and a few
/// random lengths up to 600; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for len in [0usize, 1, 2, 63, 64, 127, 128, 129, 255, 256, 257, 384] {
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        blake2b256_case(w, &msg)?;
    }
    for _ in 0..n / 2000 {
        let len = (rng.next() % 601) as usize;
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        blake2b256_case(w, &msg)?;
    }
    // Keccak-256: the rate boundaries (135, 136, 137 octets and their doubles) and random lengths.
    for len in [0usize, 1, 2, 134, 135, 136, 137, 271, 272, 273, 408] {
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        keccak256_case(w, &msg)?;
    }
    for _ in 0..n / 2000 {
        let len = (rng.next() % 601) as usize;
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        keccak256_case(w, &msg)?;
    }
    // SHA-512: the padding boundaries (111/112 octets: one or two tail blocks; 127, 128, 129, 239,
    // 240, 256) and random lengths.
    for len in [0usize, 1, 110, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 257, 400] {
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        sha512_case(w, &msg)?;
    }
    for _ in 0..n / 2000 {
        let len = (rng.next() % 601) as usize;
        let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        sha512_case(w, &msg)?;
    }
    Ok(())
}
