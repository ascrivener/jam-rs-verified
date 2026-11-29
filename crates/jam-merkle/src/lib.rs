//! Binary Merkle trees of the Gray Paper v0.8.1, Appendix E, written in the subset of Rust that
//! Aeneas translates. Each function is proved equal to its jam-lean definition (`JAM.Merkle`,
//! `JAM.Segments`, `JAM.MMR`) in `lean/Refines/JamMerkle.lean`.
//!
//! The hash function is a parameter ([`Hasher`]); the theorems hold for every implementation whose
//! translation computes the hash function jam-lean's definition takes (`Bridge.HashRefinesWith`).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

/// A 256-bit hash function $H$, with the same shape as `jam_shuffle::Hasher`.
pub trait Hasher {
    /// $H(m)$: the 32-octet hash of `m`.
    fn hash256(m: &[u8]) -> [u8; 32];
}

/// Appends the octets of `s` to `out`.
fn extend(out: &mut Vec<u8>, s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        out.push(s[i]);
        i += 1;
    }
}

/// The 32 zero octets $\zerohash$, as a vector.
fn zero_hash() -> Vec<u8> {
    let mut z = Vec::new();
    let mut i: usize = 0;
    while i < 32 {
        z.push(0u8);
        i += 1;
    }
    z
}

/// $N(\mathbf{v}, H)$ (GP eq. `merklenode`) of the items `v[lo..hi]`: the zero hash for none, the
/// item itself for one, and otherwise $H(\mathtt{\$node} \frown N(\text{first } \lceil n/2 \rceil)
/// \frown N(\text{rest}))$. `fuel` bounds the recursion depth as in jam-lean.
///
/// Refines `JAM.Merkle.node H fuel v[lo..hi]`.
pub fn node<H: Hasher>(fuel: usize, v: &[Vec<u8>], lo: usize, hi: usize) -> Vec<u8> {
    let n = hi - lo;
    if n == 0 {
        return zero_hash();
    }
    if n == 1 {
        let mut out = Vec::new();
        extend(&mut out, &v[lo]);
        return out;
    }
    if fuel == 0 {
        return zero_hash();
    }
    let h = n / 2 + n % 2;
    let l = node::<H>(fuel - 1, v, lo, lo + h);
    let r = node::<H>(fuel - 1, v, lo + h, hi);
    let mut m = Vec::new();
    m.push(b'n');
    m.push(b'o');
    m.push(b'd');
    m.push(b'e');
    extend(&mut m, &l);
    extend(&mut m, &r);
    let d = H::hash256(&m);
    let mut out = Vec::new();
    extend(&mut out, &d);
    out
}

/// $\mathcal{M}_B(\mathbf{v}, H)$ (GP eq. `simplemerkleroot`): $H(\mathbf{v}_0)$ for one item,
/// $N(\mathbf{v}, H)$ otherwise.
///
/// Refines `JAM.Merkle.root H v`.
pub fn root<H: Hasher>(v: &[Vec<u8>]) -> Vec<u8> {
    if v.len() == 1 {
        let d = H::hash256(&v[0]);
        let mut out = Vec::new();
        extend(&mut out, &d);
        return out;
    }
    node::<H>(v.len(), v, 0, v.len())
}
