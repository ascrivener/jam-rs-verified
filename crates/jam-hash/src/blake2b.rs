//! Blake2b-256 (RFC 7693), unkeyed, as jam-lean's `JAM.Blake2b.hash256`.
//!
//! Each function mirrors one jam-lean definition: [`mix`] is `mix`, [`words`] is `words`,
//! [`compress`] is `compress`, [`hash256`] is `hash 32` (with `blocks` inlined as its loop).

use crate::Blake2b256;

/// The initialisation vector (RFC 7693 §2.6); jam-lean `iv`.
const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// The message schedule σ (RFC 7693 §2.7); jam-lean `sigma`. Round `r` uses row `r % 10`.
const SIGMA: [[u8; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

/// Rotate right by `n`, `0 < n < 64`; jam-lean `rotr`.
fn rotr(x: u64, n: u32) -> u64 {
    (x >> n) | (x << (64 - n))
}

/// The mixing function G (RFC 7693 §3.1) on `v[a], v[b], v[c], v[d]`; jam-lean `mix`.
fn mix(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = rotr(v[d] ^ v[a], 32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = rotr(v[b] ^ v[c], 24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = rotr(v[d] ^ v[a], 16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = rotr(v[b] ^ v[c], 63);
}

/// Word `i` of a 128-octet block: octets `8i .. 8i + 8` little-endian, assembled from the last
/// octet down as jam-lean's `words` does (a right fold over `0..8`).
fn word(block: &[u8; 128], i: usize) -> u64 {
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

/// The sixteen message words of a block; jam-lean `words`.
fn words(block: &[u8; 128]) -> [u64; 16] {
    [
        word(block, 0),
        word(block, 1),
        word(block, 2),
        word(block, 3),
        word(block, 4),
        word(block, 5),
        word(block, 6),
        word(block, 7),
        word(block, 8),
        word(block, 9),
        word(block, 10),
        word(block, 11),
        word(block, 12),
        word(block, 13),
        word(block, 14),
        word(block, 15),
    ]
}

/// One round: the eight G applications with σ row `s`.
fn round(v: &mut [u64; 16], m: &[u64; 16], s: &[u8; 16]) {
    mix(v, 0, 4, 8, 12, m[s[0] as usize], m[s[1] as usize]);
    mix(v, 1, 5, 9, 13, m[s[2] as usize], m[s[3] as usize]);
    mix(v, 2, 6, 10, 14, m[s[4] as usize], m[s[5] as usize]);
    mix(v, 3, 7, 11, 15, m[s[6] as usize], m[s[7] as usize]);
    mix(v, 0, 5, 10, 15, m[s[8] as usize], m[s[9] as usize]);
    mix(v, 1, 6, 11, 12, m[s[10] as usize], m[s[11] as usize]);
    mix(v, 2, 7, 8, 13, m[s[12] as usize], m[s[13] as usize]);
    mix(v, 3, 4, 9, 14, m[s[14] as usize], m[s[15] as usize]);
}

/// The compression function F (RFC 7693 §3.2) with byte counter `t` (the counter's high word is
/// 0: a slice has fewer than 2^64 octets) and final-block flag `last`; jam-lean `compress`.
fn compress(h: &mut [u64; 8], block: &[u8; 128], t: u64, last: bool) {
    let m = words(block);
    let mut v = [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], IV[0], IV[1], IV[2], IV[3], IV[4], IV[5],
        IV[6], IV[7],
    ];
    v[12] ^= t;
    if last {
        v[14] ^= 0xFFFF_FFFF_FFFF_FFFF;
    }
    let mut r: usize = 0;
    while r < 12 {
        round(&mut v, &m, &SIGMA[r % 10]);
        r += 1;
    }
    *h = [
        h[0] ^ v[0] ^ v[8],
        h[1] ^ v[1] ^ v[9],
        h[2] ^ v[2] ^ v[10],
        h[3] ^ v[3] ^ v[11],
        h[4] ^ v[4] ^ v[12],
        h[5] ^ v[5] ^ v[13],
        h[6] ^ v[6] ^ v[14],
        h[7] ^ v[7] ^ v[15],
    ];
}

/// Octets `lo .. min(lo + 128, |msg|)` of `msg` (`lo ≤ |msg|`), zero-padded to 128. The bound is
/// written `j < |msg| - lo` so that nothing overflows, even for a slice near `usize::MAX` octets.
fn block_at(msg: &[u8], lo: usize) -> [u8; 128] {
    let mut b = [0u8; 128];
    let mut j: usize = 0;
    while j < 128 && j < msg.len() - lo {
        b[j] = msg[lo + j];
        j += 1;
    }
    b
}

/// Blake2b-256 of `msg`: jam-lean `hash 32`. Every block but the last (of at least one) is
/// compressed with the counter at its end; the last with the message length and the final flag.
pub fn hash256(msg: &[u8]) -> [u8; 32] {
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 32;
    let len = msg.len();
    // jam-lean's nb - 1, where nb = max 1 ⌈len / 128⌉.
    let before_last = if len == 0 { 0 } else { (len - 1) / 128 };
    let mut k: usize = 0;
    while k < before_last {
        let b = block_at(msg, 128 * k);
        compress(&mut h, &b, (128 * (k + 1)) as u64, false);
        k += 1;
    }
    let b = block_at(msg, 128 * k);
    compress(&mut h, &b, len as u64, true);
    let mut out = [0u8; 32];
    let mut j: usize = 0;
    while j < 32 {
        out[j] = (h[j / 8] >> (8 * (j % 8))) as u8;
        j += 1;
    }
    out
}

/// The proved Blake2b-256.
pub struct Blake2b;

impl Blake2b256 for Blake2b {
    fn hash256(m: &[u8]) -> [u8; 32] {
        hash256(m)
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

    /// Blake2b-512("abc") from RFC 7693 Appendix A checks the compression function; here we check
    /// the 256-bit variant on known answers.
    #[test]
    fn known_answers() {
        assert_eq!(
            hex(&hash256(b"")),
            "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8"
        );
        assert_eq!(
            hex(&hash256(b"abc")),
            "bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319"
        );
    }

    /// Every length from 0 to 520 (each block boundary and the counter crossing several blocks)
    /// against the `blake2` crate, an independent implementation used only as a test oracle.
    #[test]
    fn against_oracle() {
        use blake2::Digest;
        let mut msg = Vec::new();
        for len in 0..=520usize {
            let want: [u8; 32] = blake2::Blake2b::<blake2::digest::consts::U32>::digest(&msg).into();
            assert_eq!(hash256(&msg), want, "length {len}");
            assert_eq!(<Blake2b as Blake2b256>::hash256(&msg), want, "length {len}");
            msg.push((len as u8).wrapping_mul(31).wrapping_add(7));
        }
    }
}
