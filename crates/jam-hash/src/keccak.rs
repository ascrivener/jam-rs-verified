//! Keccak-256 (FIPS 202's Keccak-f[1600] with the original Keccak padding), as jam-lean's
//! `JAM.Keccak.keccak256`.
//!
//! Each function mirrors one jam-lean definition: [`round`] is `round`, [`permute`] is
//! `permuteLanes`, [`absorb`] is `absorbLanes`, [`keccak256`] is `sponge256 0x01`.

use crate::Keccak256;

/// Round constants RC[i] (FIPS 202 §3.2.5); jam-lean `rc`.
const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// Rotation offsets r[x + 5y] (FIPS 202 §3.2.2); jam-lean `rotations`.
const ROTATIONS: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// The sponge rate in octets (capacity 512 bits).
const RATE: usize = 136;

/// Rotate left by `n < 64`; jam-lean `rotl`.
fn rotl(x: u64, n: u32) -> u64 {
    if n == 0 {
        x
    } else {
        (x << n) | (x >> (64 - n))
    }
}

/// θ: each lane XORed with the parities of two neighbouring columns.
fn theta(a: &mut [u64; 25]) {
    let mut c = [0u64; 5];
    let mut x: usize = 0;
    while x < 5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        x += 1;
    }
    let mut d = [0u64; 5];
    let mut x: usize = 0;
    while x < 5 {
        d[x] = c[(x + 4) % 5] ^ rotl(c[(x + 1) % 5], 1);
        x += 1;
    }
    let mut i: usize = 0;
    while i < 25 {
        a[i] ^= d[i % 5];
        i += 1;
    }
}

/// ρ and π: B[y, 2x + 3y] = rot(A[x, y], r[x, y]).
fn rho_pi(a: &[u64; 25]) -> [u64; 25] {
    let mut b = [0u64; 25];
    let mut x: usize = 0;
    while x < 5 {
        let mut y: usize = 0;
        while y < 5 {
            b[y + 5 * ((2 * x + 3 * y) % 5)] = rotl(a[x + 5 * y], ROTATIONS[x + 5 * y]);
            y += 1;
        }
        x += 1;
    }
    b
}

/// χ: each lane XORed with (NOT its right neighbour) AND its second right neighbour.
fn chi(b: &[u64; 25]) -> [u64; 25] {
    let mut a = [0u64; 25];
    let mut i: usize = 0;
    while i < 25 {
        let x = i % 5;
        let y = i / 5;
        a[i] = b[i] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        i += 1;
    }
    a
}

/// One round with round constant `r`: θ, ρ, π, χ, ι; jam-lean `round`.
fn round(a: &mut [u64; 25], r: u64) {
    theta(a);
    let b = rho_pi(a);
    *a = chi(&b);
    a[0] ^= r;
}

/// Keccak-f[1600]: the 24 rounds; jam-lean `permuteLanes`.
pub(crate) fn permute(a: &mut [u64; 25]) {
    let mut i: usize = 0;
    while i < 24 {
        round(a, RC[i]);
        i += 1;
    }
}

/// Lane `i` of a block: octets `8i .. 8i + 8` little-endian, assembled from the last octet down
/// as jam-lean's `absorbLanes` does (a right fold over `0..8`).
fn lane(block: &[u8; RATE], i: usize) -> u64 {
    let o = 8 * i;
    let w = block[o + 7] as u64;
    let w = (w << 8) | (block[o + 6] as u64);
    let w = (w << 8) | (block[o + 5] as u64);
    let w = (w << 8) | (block[o + 4] as u64);
    let w = (w << 8) | (block[o + 3] as u64);
    let w = (w << 8) | (block[o + 2] as u64);
    let w = (w << 8) | (block[o + 1] as u64);
    (w << 8) | (block[o] as u64)
}

/// XOR a rate-sized block into the first 17 lanes and permute; jam-lean `absorbLanes`.
fn absorb(a: &mut [u64; 25], block: &[u8; RATE]) {
    let mut i: usize = 0;
    while i < RATE / 8 {
        a[i] ^= lane(block, i);
        i += 1;
    }
    permute(a);
}

/// Octets `lo .. lo + RATE` of `msg`, which must lie inside it.
fn full_block(msg: &[u8], lo: usize) -> [u8; RATE] {
    let mut b = [0u8; RATE];
    let mut j: usize = 0;
    while j < RATE {
        b[j] = msg[lo + j];
        j += 1;
    }
    b
}

/// The last block: the `rest` octets from `lo` to the end of `msg` (fewer than `RATE`), then
/// `domain`, zeros, and `0x80` ORed into the final octet; jam-lean's `padded`.
fn last_block(msg: &[u8], lo: usize, domain: u8) -> [u8; RATE] {
    let mut b = [0u8; RATE];
    let rest = msg.len() - lo;
    let mut j: usize = 0;
    while j < rest {
        b[j] = msg[lo + j];
        j += 1;
    }
    b[rest] = domain;
    b[RATE - 1] |= 0x80;
    b
}

/// The sponge with rate 136, padding `domain ⌢ 0* ⌢ 0x80`, squeezing 32 octets; jam-lean
/// `sponge256 domain`.
fn sponge256(domain: u8, msg: &[u8]) -> [u8; 32] {
    let mut a = [0u64; 25];
    let full = msg.len() / RATE;
    let mut k: usize = 0;
    while k < full {
        let b = full_block(msg, RATE * k);
        absorb(&mut a, &b);
        k += 1;
    }
    let b = last_block(msg, RATE * full, domain);
    absorb(&mut a, &b);
    let mut out = [0u8; 32];
    let mut j: usize = 0;
    while j < 32 {
        out[j] = (a[j / 8] >> (8 * (j % 8))) as u8;
        j += 1;
    }
    out
}

/// $\mathcal{H}_K$: Keccak-256 with the original Keccak padding (domain octet 0x01).
pub fn keccak256(msg: &[u8]) -> [u8; 32] {
    sponge256(0x01, msg)
}

/// The proved Keccak-256.
pub struct Keccak;

impl Keccak256 for Keccak {
    fn keccak256(m: &[u8]) -> [u8; 32] {
        keccak256(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        let mut s = String::new();
        for x in b {
            s.push_str(&format!("{:02x}", x));
        }
        s
    }

    #[test]
    fn known_answers() {
        assert_eq!(
            hex(&keccak256(b"")),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        assert_eq!(
            hex(&keccak256(b"abc")),
            "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
        );
        assert_eq!(
            hex(&keccak256(b"The quick brown fox jumps over the lazy dog")),
            "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15"
        );
        // SHA3-256 (FIPS 202 padding 0x06) of "abc", from the FIPS 202 examples.
        assert_eq!(
            hex(&sponge256(0x06, b"abc")),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
    }

    /// Mutation triage (docs/audits/2026-12-mutation-triage.md): messages of one rate (136 octets)
    /// and more, so that full blocks are absorbed, checked through SHA3-256 (the same sponge with
    /// domain 0x06) against Python's `hashlib.sha3_256`; message octet i is (7i + 3) mod 251.
    #[test]
    fn sha3_multi_block() {
        let msg = |n: usize| -> Vec<u8> { (0..n).map(|i| ((i * 7 + 3) % 251) as u8).collect() };
        let want = [
            (135, "85e5237fae868d854727dc7198be474a9f936dac8667509dc5b9c9cb2d7e4b13"),
            (136, "6065e86eb159dde7a3398f681de6441718586bf27eeaefbd9c6071d5e5dab5a0"),
            (137, "be26448c730e9b8c4888991c350839af94d1c94c590fc1f8613af327b2436198"),
            (271, "03078c3be7cfabac88fefe92142d91005af48724e4e98664e0f6d620a1d4a6bf"),
            (272, "b7b78bd19936748e68e2adbabed1a893d08f47b1fade50b6948d360c43db5c3b"),
            (300, "d2ff68245a87c9302b0e23bc5a1d921f6e23326a3938de49a0bc8c91f931aa82"),
        ];
        for (n, h) in want {
            assert_eq!(hex(&sponge256(0x06, &msg(n))), h, "length {n}");
        }
    }

    /// The `Keccak256` instance is `keccak256`.
    #[test]
    fn trait_instance_is_keccak256() {
        assert_eq!(<Keccak as crate::Keccak256>::keccak256(b"abc"), keccak256(b"abc"));
        assert_eq!(
            hex(&<Keccak as crate::Keccak256>::keccak256(b"")),
            "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
    }
}
