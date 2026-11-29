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

/// A dictionary entry: a state key and its value.
pub type Entry = (Key, Vec<u8>);

/// $M$ at bit depth `depth` (GP §D.2) of the entries `d[idx[0]], d[idx[1]], …`: the zero hash
/// for no entries, $\mathcal{H}(L(k, v))$ for one, and otherwise $\mathcal{H}(B(M(l), M(r)))$
/// where `l` and `r` hold the entries whose bit `depth` is 0 and 1. `fuel` bounds the recursion
/// depth, giving the zero hash when it runs out on two or more entries (distinct 31-octet keys
/// separate within 248 bits). The entries are passed by index so that no references are stored.
///
/// Refines `JAM.Trie.merkle fuel depth [d[i] | i ← idx]`.
pub fn merkle<H: Hasher>(fuel: usize, depth: usize, d: &[Entry], idx: &[usize]) -> [u8; 32] {
    if idx.is_empty() {
        return [0u8; 32];
    }
    if idx.len() == 1 {
        let e = &d[idx[0]];
        let n = leaf::<H>(&e.0, &e.1);
        return H::hash256(&n);
    }
    if fuel == 0 {
        return [0u8; 32];
    }
    let l = select(d, idx, depth, false);
    let r = select(d, idx, depth, true);
    let ml = merkle::<H>(fuel - 1, depth + 1, d, &l);
    let mr = merkle::<H>(fuel - 1, depth + 1, d, &r);
    let n = branch(&ml, &mr);
    H::hash256(&n)
}

/// The indices in `idx` of the entries whose key has bit `depth` equal to `b`, in order.
///
/// Refines `List.filter` by `JAM.Trie.bit k depth == b`.
pub fn select(d: &[Entry], idx: &[usize], depth: usize, b: bool) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < idx.len() {
        let j = idx[i];
        let k: Key = d[j].0;
        let x = bit(&k, depth);
        if x == b {
            out.push(j);
        }
        i += 1;
    }
    out
}

/// $M(d)$ (GP §D.2) of a dictionary given as its entries: `merkle` over all of `d` with fuel 248
/// from depth 0. Given the entries in strictly ascending key order, this is the root of the
/// dictionary they list.
///
/// Refines `JAM.Trie.merkle 248 0 d`, hence `JAM.Trie.root` of the dictionary.
pub fn root<H: Hasher>(d: &[Entry]) -> [u8; 32] {
    let mut idx: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < d.len() {
        idx.push(i);
        i += 1;
    }
    merkle::<H>(248, 0, d, &idx)
}

/// Whether key `a` is before key `b` in lexicographic order.
fn key_lt(a: &Key, b: &Key) -> bool {
    let mut i = 0;
    while i < 31 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

/// Whether the entries' keys are strictly ascending.
fn keys_strictly_ascending(v: &[Entry]) -> bool {
    let mut i = 1;
    while i < v.len() {
        if !key_lt(&v[i - 1].0, &v[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

/// A dictionary from state keys to values, held as its entries in strictly ascending key order.
/// The field is private: a value is built only by [`SortedEntries::from_sorted`], which checks the
/// order, or by [`SortedEntries::empty`].
pub struct SortedEntries(Vec<Entry>);

impl SortedEntries {
    /// The empty dictionary.
    pub fn empty() -> SortedEntries {
        SortedEntries(Vec::new())
    }

    /// The dictionary of the given entries, if their keys are strictly ascending.
    pub fn from_sorted(v: Vec<Entry>) -> Option<SortedEntries> {
        if keys_strictly_ascending(&v) {
            Some(SortedEntries(v))
        } else {
            None
        }
    }

    /// The entries, in ascending key order.
    pub fn as_slice(&self) -> &[Entry] {
        &self.0
    }
}

/// $M(d)$ (GP §D.2) of a dictionary held in key order.
///
/// Refines `JAM.Trie.root` of the dictionary, with no hypothesis on `d`.
pub fn root_sorted<H: Hasher>(d: &SortedEntries) -> [u8; 32] {
    root::<H>(&d.0)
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
    fn sorted_entries_checks_order() {
        let e = |k: u8| (key(k), vec![k]);
        let mut a = key(1);
        let mut b = a;
        b[30] = b[30].wrapping_add(1);
        assert!(key_lt(&a, &b) && !key_lt(&b, &a) && !key_lt(&a, &a));
        a[0] = 0;
        b[0] = 1;
        b[30] = 0;
        assert!(key_lt(&a, &b));
        assert!(SortedEntries::from_sorted(vec![]).is_some());
        assert!(SortedEntries::from_sorted(vec![e(1)]).is_some());
        let (x, y) = (e(1), e(2));
        let (lo, hi) = if key_lt(&x.0, &y.0) { (x, y) } else { (y, x) };
        assert!(SortedEntries::from_sorted(vec![lo.clone(), hi.clone()]).is_some());
        // Each failure alone: descending, then a repeated key.
        assert!(SortedEntries::from_sorted(vec![hi.clone(), lo.clone()]).is_none());
        assert!(SortedEntries::from_sorted(vec![lo.clone(), lo.clone()]).is_none());
        assert_eq!(SortedEntries::from_sorted(vec![lo.clone(), hi.clone()]).unwrap().as_slice().len(), 2);
        assert!(SortedEntries::empty().as_slice().is_empty());
    }

    /// Two entries whose keys agree on bit 0 (both `b0`) and first differ at bit 5, run with fuel
    /// 1: the split at depth 0 sends both to one side, where the fuel runs out, giving
    /// $\mathcal{H}(B(\zerohash, \zerohash))$ (jam-lean's `merkle` with fuel exhausted on two
    /// entries). Catches `fuel - 1` mutated in the recursive call on that side.
    fn out_of_fuel(b0: bool) -> [u8; 32] {
        let mut k1 = key(9);
        k1[0] = if b0 { 0x80 } else { 0x00 };
        let mut k2 = k1;
        k2[0] ^= 0x04; // bit 5
        let d: Vec<Entry> = vec![(k1, vec![1]), (k2, vec![2])];
        merkle::<ToyHash>(1, 0, &d, &[0, 1])
    }

    #[test]
    fn merkle_fuel_left() {
        assert_eq!(out_of_fuel(false), ToyHash::hash256(&branch(&[0; 32], &[0; 32])));
    }

    #[test]
    fn merkle_fuel_right() {
        assert_eq!(out_of_fuel(true), ToyHash::hash256(&branch(&[0; 32], &[0; 32])));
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
