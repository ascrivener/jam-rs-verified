//! The Fisher–Yates shuffle of the Gray Paper v0.8.1, Appendix F, written in the subset of Rust
//! that Aeneas translates. Each function is proved equal to its jam-lean definition
//! (`JAM.Shuffle`) in `lean/Refines/JamShuffle.lean`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

/// $\mathcal{F}(\mathbf{s}, \mathbf{r})$ (GP eq. F.1): repeatedly take
/// $\mathbf{s}_{r_k \bmod l}$, where $l$ is the number of elements left, move the last remaining
/// element into its place and drop the last place.
///
/// The paper requires $|\mathbf{r}| \ge |\mathbf{s}|$; like jam-lean, a missing $r_k$ is read
/// as 0, so the function is total.
///
/// The working sequence is `s` itself: its first `m` places hold the elements not yet taken.
///
/// Refines `JAM.Shuffle.shuffle s r`.
pub fn shuffle<T: Copy>(mut s: Vec<T>, r: &[u32]) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    let mut m = s.len();
    let mut k = 0;
    while m > 0 {
        let rk = if k < r.len() { r[k] } else { 0 };
        let i = (rk as usize) % m;
        out.push(s[i]);
        s[i] = s[m - 1];
        m -= 1;
        k += 1;
    }
    out
}

/// The 256-bit hash $\mathcal{H}$ (Blake2b-256 in the paper), taken as a parameter: cryptography
/// stays outside the verified code. The theorems about [`seq_from_hash`] and [`shuffle_hash`] hold
/// for any implementation whose output equals jam-lean's `JAM.Blake2b.hash256`.
pub trait Hasher {
    /// $\mathcal{H}(m)$: the 32-octet hash of `m`.
    fn hash256(m: &[u8]) -> [u8; 32];
}

/// $\mathcal{Q}_l(h)$ (GP eq. F.3): element $i$ is $\mathcal{E}_4^{-1}$ of octets
/// $4i \bmod 32 \ldots 4i \bmod 32 + 4$ of $\mathcal{H}(h \frown \mathcal{E}_4(\lfloor i/8 \rfloor))$.
///
/// Written as in the paper, one hash per element. ($4i \bmod 32$ is computed as $4 (i \bmod 8)$,
/// which cannot overflow.)
///
/// Refines `JAM.Shuffle.seqFromHash l h`.
pub fn seq_from_hash<H: Hasher>(l: usize, h: &[u8]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < l {
        // h ⌢ ℰ₄(⌊i/8⌋)
        let mut msg: Vec<u8> = Vec::new();
        let mut j = 0;
        while j < h.len() {
            msg.push(h[j]);
            j += 1;
        }
        let q = i / 8;
        msg.push((q % 256) as u8);
        msg.push((q / 256 % 256) as u8);
        msg.push((q / 65536 % 256) as u8);
        msg.push((q / 16777216 % 256) as u8);
        let block = H::hash256(&msg);
        // ℰ₄⁻¹ of the four octets at 4i mod 32, little-endian: b₀ + 256 (b₁ + 256 (b₂ + 256 b₃))
        let o = (i % 8) * 4;
        let x = (block[o] as u32)
            + 256 * ((block[o + 1] as u32) + 256 * ((block[o + 2] as u32) + 256 * (block[o + 3] as u32)));
        out.push(x);
        i += 1;
    }
    out
}

/// $\mathcal{F}(\mathbf{s}, h) = \mathcal{F}(\mathbf{s}, \mathcal{Q}_{|\mathbf{s}|}(h))$ (GP eq. F.3).
///
/// Refines `JAM.Shuffle.shuffleHash s h`.
pub fn shuffle_hash<T: Copy, H: Hasher>(s: Vec<T>, h: &[u8]) -> Vec<T> {
    let r = seq_from_hash::<H>(s.len(), h);
    shuffle(s, &r)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The paper's recursion, transcribed literally on fresh vectors.
    fn reference(s: &[u32], r: &[u32]) -> Vec<u32> {
        if s.is_empty() {
            return Vec::new();
        }
        let l = s.len();
        let i = r.first().map_or(0, |&x| x as usize) % l;
        let mut rest: Vec<u32> = s.to_vec();
        rest[i] = s[l - 1];
        rest.truncate(l - 1);
        let mut out = vec![s[i]];
        out.extend(reference(&rest, r.get(1..).unwrap_or(&[])));
        out
    }

    #[test]
    fn shuffle_examples() {
        assert_eq!(shuffle::<u8>(vec![], &[]), Vec::<u8>::new());
        assert_eq!(shuffle(vec![7u8], &[]), vec![7]);
        // r = [1, 0, 0]: take s_1 = b, s becomes [a, c]; take a; take c.
        assert_eq!(shuffle(vec!['a', 'b', 'c'], &[1, 0, 0]), vec!['b', 'a', 'c']);
        // r = [0, ...]: take a, c moves to the front.
        assert_eq!(shuffle(vec!['a', 'b', 'c'], &[0, 0, 0]), vec!['a', 'c', 'b']);
        assert_eq!(shuffle(vec!['a', 'b', 'c'], &[5, 7]), vec!['c', 'b', 'a']);
    }

    #[test]
    fn shuffle_matches_reference() {
        let mut x: u64 = 1;
        let mut next = || {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 32) as u32
        };
        for _ in 0..2_000 {
            let n = (next() % 40) as usize;
            let rn = (next() % 45) as usize;
            let s: Vec<u32> = (0..n).map(|_| next()).collect();
            let r: Vec<u32> = (0..rn).map(|_| next()).collect();
            assert_eq!(shuffle(s.clone(), &r), reference(&s, &r));
        }
    }

    /// A test hasher that copies the last four octets of its input (in `seq_from_hash`, the
    /// counter's $\mathcal{E}_4(\lfloor i/8 \rfloor)$) into every four-octet slot of the block, so
    /// element `i` of $\mathcal{Q}_l$ reads back $\lfloor i/8 \rfloor$.
    struct EchoCounter;
    impl Hasher for EchoCounter {
        fn hash256(m: &[u8]) -> [u8; 32] {
            let t = &m[m.len() - 4..];
            let mut b = [0u8; 32];
            for k in 0..32 {
                b[k] = t[k % 4];
            }
            b
        }
    }

    /// The counter's octets 0, 1 and 2 (for $\lfloor i/8 \rfloor$ up to $2^{16}$, i.e. past 256 and
    /// 65536). Octet 3 needs $i \ge 2^{27}$, too large for a unit test; `seq_from_hash_spec` covers it.
    #[test]
    fn seq_counter_octets() {
        let l = 8 * 65536 + 16;
        let q = seq_from_hash::<EchoCounter>(l, &[0xab; 32]);
        assert_eq!(q.len(), l);
        for (i, &x) in q.iter().enumerate() {
            assert_eq!(x, (i / 8) as u32, "element {i}");
        }
    }

    /// The message is $h \frown \mathcal{E}_4(\lfloor i/8 \rfloor)$: `h` comes first, unchanged.
    #[test]
    fn seq_message_starts_with_h() {
        struct Head;
        impl Hasher for Head {
            fn hash256(m: &[u8]) -> [u8; 32] {
                let mut b = [0u8; 32];
                b[..m.len().min(32)].copy_from_slice(&m[..m.len().min(32)]);
                b
            }
        }
        let h: Vec<u8> = (1..=32).collect();
        let q = seq_from_hash::<Head>(8, &h);
        for (i, &x) in q.iter().enumerate() {
            let o = 4 * i;
            assert_eq!(x, u32::from_le_bytes([h[o], h[o + 1], h[o + 2], h[o + 3]]));
        }
    }
}
