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
}
