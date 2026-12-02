//! SHAKE128 (FIPS 202: rate 168, domain bits 0x1F), on the Keccak-f[1600] permutation of
//! [`crate::keccak`]. Written to mirror jam-lean's `JamCrypto.Ring.shake128` step by step.

use crate::keccak::permute;
use crate::Shake128;

/// The rate of SHAKE128 in octets (capacity 256 bits).
const RATE: usize = 168;

/// Lane `i` of a block: octets `8i .. 8i + 8` little-endian, assembled from the last octet down
/// as jam-lean's `absorb` does (a right fold over `0..8`).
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

/// XOR a rate-sized block into the first 21 lanes and permute; jam-lean `JAM.Keccak.absorb`.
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

/// The last block: the octets from `lo` to the end of `msg` (fewer than `RATE`), then 0x1F,
/// zeros, and 0x80 ORed into the final octet; jam-lean's `padded`.
fn last_block(msg: &[u8], lo: usize) -> [u8; RATE] {
    let mut b = [0u8; RATE];
    let rest = msg.len() - lo;
    let mut j: usize = 0;
    while j < rest {
        b[j] = msg[lo + j];
        j += 1;
    }
    b[rest] = 0x1f;
    b[RATE - 1] |= 0x80;
    b
}

/// The first `n` octets of SHAKE128 of `msg`; jam-lean `JamCrypto.Ring.shake128 msg n`.
pub fn shake128(msg: &[u8], n: usize) -> Vec<u8> {
    let mut a = [0u64; 25];
    let full = msg.len() / RATE;
    let mut k: usize = 0;
    while k < full {
        let b = full_block(msg, RATE * k);
        absorb(&mut a, &b);
        k += 1;
    }
    let b = last_block(msg, RATE * full);
    absorb(&mut a, &b);
    // Squeeze ⌈n / RATE⌉ blocks, computed without overflow.
    let blocks = if n % RATE == 0 { n / RATE } else { n / RATE + 1 };
    let mut out: Vec<u8> = Vec::new();
    let mut s: usize = 0;
    while s < blocks {
        let mut k: usize = 0;
        while k < RATE {
            if out.len() < n {
                out.push((a[k / 8] >> (8 * (k % 8))) as u8);
            }
            k += 1;
        }
        if out.len() < n {
            permute(&mut a);
        }
        s += 1;
    }
    out
}

/// The proved SHAKE128.
pub struct Shake;

impl Shake128 for Shake {
    fn shake128(m: &[u8], n: usize) -> Vec<u8> {
        shake128(m, n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        let mut s = String::new();
        for x in b {
            s.push_str(&format!("{x:02x}"));
        }
        s
    }

    /// FIPS 202 / NIST sample values for SHAKE128.
    #[test]
    fn known_answers() {
        assert_eq!(
            hex(&shake128(b"", 32)),
            "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
        );
        assert_eq!(
            hex(&shake128(b"The quick brown fox jumps over the lazy dog", 32)),
            "f4202e3c5852f9182a0430fd8144f0a74b95e7417ecae17db0f8cfeed0e3e66e"
        );
    }

    /// A longer output is an extension of a shorter one, across squeeze-block boundaries.
    #[test]
    fn prefix_consistent() {
        let m: Vec<u8> = (0..500u32).map(|i| i as u8).collect();
        let long = shake128(&m, 600);
        for n in [0usize, 1, 167, 168, 169, 336, 337, 599] {
            assert_eq!(shake128(&m, n), long[..n].to_vec());
        }
    }

    /// Messages around the rate boundary (the 0x1F and 0x80 padding share an octet at 167).
    #[test]
    fn rate_boundaries() {
        for len in [166usize, 167, 168, 169, 335, 336, 337] {
            let m = vec![0xa5u8; len];
            assert_eq!(shake128(&m, 40).len(), 40);
        }
    }

    /// Mutation triage (docs/audits/2026-12-mutation-triage.md): 400 octets (three squeeze
    /// blocks) of SHAKE128 of 200 octets 0xa3, against Python's `hashlib.shake_128`.
    #[test]
    fn multi_block_squeeze() {
        assert_eq!(
            hex(&shake128(&[0xa3; 200], 400)),
            "131ab8d2b594946b9c81333f9bb6e0ce75c3b93104fa3469d3917457385da037cf232ef7164a6d1eb448c8908186ad852d3f85a5cf28da1ab6fe3438171978467f1c05d58c7ef38c284c41f6c2221a76f12ab1c04082660250802294fb87180213fdef5b0ecb7df50ca1f8555be14d32e10f6edcde892c09424b29f597afc270c904556bfcb47a7d40778d390923642b3cbd0579e60908d5a000c1d08b98ef933f806445bf87f8b009ba9e94f7266122ed7ac24e5e266c42a82fa1bbefb7b8db0066e16a85e0493f07df4809aec084a593748ac3dde5a6d7aae1e8b6e5352b2d71efbb47d4caeed5e6d633805d2d323e6fd81b4684b93a2677d45e7421c2c6aea259b855a698fd7d13477a1fe53e5a4a6197dbec5ce95f505b520bcd9570c4a8265a7e01f89c0c002c59bfec6cd4a5c109258953ee5ee70cd577ee217af21fa70178f0946c9bf6ca8751793479f6b537737e40b6ed28511d8a2d7e73eb75f8daac912ff906e0ab955b083bac45a8e5e9b744c8506f37e9b4e749a184b30f43eb188d855f1b70d71ff3e50c537ac1b0f8"
        );
    }
}
