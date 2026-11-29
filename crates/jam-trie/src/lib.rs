//! State Merklization of the Gray Paper v0.8.1, Appendix D, written in the subset of Rust that
//! Aeneas translates. Each function is proved equal to its jam-lean definition (`JAM.Trie`) in
//! `lean/Refines/JamTrie.lean`.
//!
//! The hash function is a parameter ([`Hasher`]); the theorems hold for any implementation whose
//! translation computes the hash jam-lean's definitions use (Blake2b-256 for the trie).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

/// A 256-bit hash function $\mathcal{H}$ (Blake2b-256 for the trie), with the same shape as
/// `jam_shuffle::Hasher`.
pub trait Hasher {
    /// $\mathcal{H}(m)$: the 32-octet hash of `m`.
    fn hash256(m: &[u8]) -> [u8; 32];
}

/// A state key: 31 octets ($\mathbb{B}_{31}$, GP §D.1).
pub type Key = [u8; 31];

/// $B(l, r) = [0] \frown \text{bits}(l)_{1 \dots} \frown \text{bits}(r)$ (GP §D.2): the 64-octet
/// branch node over the child hashes `l` and `r`. The first bit of `l` becomes the branch marker 0.
///
/// Refines `JAM.Trie.branch l r`.
pub fn branch(l: &[u8; 32], r: &[u8; 32]) -> [u8; 64] {
    let mut n = [0u8; 64];
    n[0] = l[0] & 0x7f;
    let mut i = 1;
    while i < 32 {
        n[i] = l[i];
        i += 1;
    }
    let mut j = 0;
    while j < 32 {
        n[32 + j] = r[j];
        j += 1;
    }
    n
}

/// $L(k, v)$ (GP §D.2): the 64-octet leaf node. For $|v| \le 32$ an embedded-value leaf: first
/// octet $0x80 + |v|$, then $k$, then $v$ padded with zeroes to 32 octets. Otherwise a regular leaf:
/// first octet $0xc0$, then $k$, then $\mathcal{H}(v)$.
///
/// Refines `JAM.Trie.leaf k v`.
pub fn leaf<H: Hasher>(k: &Key, v: &[u8]) -> [u8; 64] {
    let mut n = [0u8; 64];
    let mut i = 0;
    while i < 31 {
        n[1 + i] = k[i];
        i += 1;
    }
    if v.len() <= 32 {
        n[0] = 0x80 + v.len() as u8;
        let mut j = 0;
        while j < v.len() {
            n[32 + j] = v[j];
            j += 1;
        }
    } else {
        n[0] = 0xc0;
        let d = H::hash256(v);
        let mut j = 0;
        while j < 32 {
            n[32 + j] = d[j];
            j += 1;
        }
    }
    n
}

/// Bit `i` of the key `k`, most significant bit of each octet first (GP §3, `bits`); bits past the
/// end of the key are 0.
///
/// Refines `JAM.Trie.bit k i`.
pub fn bit(k: &Key, i: usize) -> bool {
    let o = i / 8;
    if o < 31 {
        (k[o] >> (7 - i % 8)) & 1 == 1
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A stand-in hash for tests of the node layout: octet `j` is the wrapping sum of the input
    /// octets at positions `≡ j (mod 32)`, plus the length.
    struct ToyHash;
    impl Hasher for ToyHash {
        fn hash256(data: &[u8]) -> [u8; 32] {
            let mut d = [data.len() as u8; 32];
            for (i, b) in data.iter().enumerate() {
                d[i % 32] = d[i % 32].wrapping_add(*b);
            }
            d
        }
    }

    fn key(seed: u8) -> Key {
        let mut k = [0u8; 31];
        for (i, b) in k.iter_mut().enumerate() {
            *b = seed.wrapping_mul(31).wrapping_add(i as u8);
        }
        k
    }

    #[test]
    fn branch_layout() {
        let mut l = [0xffu8; 32];
        l[1] = 0x12;
        let r = [0xabu8; 32];
        let n = branch(&l, &r);
        assert_eq!(n[0], 0x7f);
        assert_eq!(n[1], 0x12);
        assert_eq!(&n[2..32], &l[2..32]);
        assert_eq!(&n[32..], &r[..]);
        assert_eq!(branch(&[0u8; 32], &[0u8; 32]), [0u8; 64]);
    }

    #[test]
    fn leaf_embedded() {
        let k = key(3);
        for len in 0..=32usize {
            let v: Vec<u8> = (0..len as u8).map(|x| x ^ 0x5a).collect();
            let n = leaf::<ToyHash>(&k, &v);
            assert_eq!(n[0], 0x80 + len as u8);
            assert_eq!(&n[1..32], &k[..]);
            assert_eq!(&n[32..32 + len], &v[..]);
            assert!(n[32 + len..].iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn leaf_hashed() {
        let k = key(7);
        for len in [33usize, 34, 64, 100, 1000] {
            let v: Vec<u8> = (0..len).map(|x| x as u8).collect();
            let n = leaf::<ToyHash>(&k, &v);
            assert_eq!(n[0], 0xc0);
            assert_eq!(&n[1..32], &k[..]);
            assert_eq!(&n[32..], &ToyHash::hash256(&v)[..]);
        }
    }

    #[test]
    fn bits_msb_first() {
        let mut k = [0u8; 31];
        k[0] = 0b1000_0001;
        k[30] = 0b0100_0000;
        assert!(bit(&k, 0));
        assert!(!bit(&k, 1));
        assert!(bit(&k, 7));
        assert!(!bit(&k, 8));
        assert!(bit(&k, 241));
        for i in 248..300 {
            assert!(!bit(&k, i));
        }
        // Every bit against the paper's reading: octet i/8, bit 7 - i%8.
        let k = key(11);
        for i in 0..248 {
            assert_eq!(bit(&k, i), (k[i / 8] >> (7 - i % 8)) & 1 == 1);
        }
    }
}
