//! Recent history of the Gray Paper v0.8.1, §7: the recent blocks $\beta_H$ and the accumulation
//! output belt $\beta_B$ (a Merkle mountain belt of Keccak hashes, Appendix E), written in the subset
//! of Rust that Aeneas translates. Each function is proved equal to its jam-lean definition
//! (`JAM/History.lean`, `JAM/Merkle.lean`) in `lean/Refines/JamHistory.lean`.
//!
//! Keccak-256 is a parameter (the `Keccak256` trait (to come from `jam-hash`)); the theorems hold for every instance equal to
//! jam-lean's `JAM.Keccak.keccak256`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

#![forbid(unsafe_code)]

use jam_codec::Hash;
use jam_collections::SortedMap;

/// Keccak-256 $\mathcal{H}_K$ (GP §3.8), taken as a parameter.
pub trait Keccak256 {
    /// $\mathcal{H}_K(m)$: the 32-octet Keccak-256 hash of `m`.
    fn keccak256(m: &[u8]) -> [u8; 32];
}

/// A Merkle mountain range or belt $[\![\mathbb{H}?]\!]$: peak $i$, when present, is the root of $2^i$ items.
pub type Mmr = Vec<Option<Hash>>;

/// `a ⌢ b` for two hashes.
fn concat2(a: &Hash, b: &Hash) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < 32 {
        m.push(a[i]);
        i += 1;
    }
    let mut j = 0;
    while j < 32 {
        m.push(b[j]);
        j += 1;
    }
    m
}

/// $\mathcal{A}(\mathbf{r}, l, \mathcal{H}_K)$ (GP eq. `mmrappend`): carry $l$ up from peak 0, merging
/// each present peak $p$ into $\mathcal{H}_K(p \frown l)$ and clearing it, until an empty peak (or
/// the end, where a new peak is added) takes the carry.
///
/// Refines `JAM.MMR.append JAM.Keccak.keccak256 r l`.
pub fn mmr_append<K: Keccak256>(mut r: Mmr, l: Hash) -> Mmr {
    let mut carry = l;
    let mut n = 0;
    while n < r.len() {
        if r[n].is_none() {
            r[n] = Some(carry);
            return r;
        }
        let p = peak_or_zero(&r[n]);
        r[n] = None;
        carry = K::keccak256(&concat2(&p, &carry));
        n += 1;
    }
    r.push(Some(carry));
    r
}

/// The peak's hash (the zero hash for an absent peak, which `mmr_append` never reads).
pub fn peak_or_zero(x: &Option<Hash>) -> Hash {
    match x {
        None => [0u8; 32],
        Some(h) => *h,
    }
}

/// The prefix `$peak`.
pub const PEAK: [u8; 4] = [b'p', b'e', b'a', b'k'];

/// $\mathcal{H}_K(\mathtt{\$peak} \frown a \frown b)$.
fn peak_hash<K: Keccak256>(a: &Hash, b: &Hash) -> Hash {
    let mut m: Vec<u8> = Vec::new();
    let mut k = 0;
    while k < 4 {
        m.push(PEAK[k]);
        k += 1;
    }
    let ab = concat2(a, b);
    let mut i = 0;
    while i < ab.len() {
        m.push(ab[i]);
        i += 1;
    }
    K::keccak256(&m)
}

/// $\mathcal{M}_R(\mathbf{b})$ (GP Appendix E, the MMR super-peak): the zero hash for no present peaks,
/// the peak itself for one, and otherwise $\mathcal{H}_K(\mathtt{\$peak} \frown \mathcal{M}_R(\text{all but
/// the last}) \frown \text{last})$, computed as a left fold over the present peaks.
///
/// Refines `JAM.MMR.superPeak b`.
pub fn super_peak<K: Keccak256>(b: &[Option<Hash>]) -> Hash {
    // `seen`: a present peak has been folded into `acc`.
    let mut seen = false;
    let mut acc: Hash = [0u8; 32];
    let mut i = 0;
    while i < b.len() {
        let (s2, a2) = fold_peak::<K>(seen, &acc, &b[i]);
        seen = s2;
        acc = a2;
        i += 1;
    }
    acc
}

/// One step of the super-peak fold: an absent peak changes nothing; the first present peak starts
/// the accumulator; each later one is merged into it.
pub fn fold_peak<K: Keccak256>(seen: bool, acc: &Hash, x: &Option<Hash>) -> (bool, Hash) {
    match x {
        None => (seen, *acc),
        Some(h) => {
            if seen {
                (true, peak_hash::<K>(acc, h))
            } else {
                (true, *h)
            }
        }
    }
}

/// The prefix `$node`.
pub const NODE: [u8; 4] = [b'n', b'o', b'd', b'e'];

/// Appends `src` to `out`.
fn append_all(out: &mut Vec<u8>, src: &[u8]) {
    let mut i = 0;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
}

/// $N(\mathbf{v}_{lo..hi}, \mathcal{H}_K)$ with recursion bound `fuel` (GP eq. `merklenode`, as jam-lean's
/// `Merkle.node`): the zero hash for no items, the item itself for one, the zero hash when the fuel is
/// out, and $\mathcal{H}_K(\mathtt{\$node} \frown N(\text{first } \lceil n/2 \rceil) \frown N(\text{rest}))$
/// otherwise.
///
/// Refines `JAM.Merkle.node JAM.Keccak.keccak256 fuel (v.drop lo).take (hi - lo)`.
pub fn merkle_node<K: Keccak256>(fuel: usize, v: &[Vec<u8>], lo: usize, hi: usize) -> Vec<u8> {
    if hi <= lo {
        return [0u8; 32].to_vec();
    }
    if hi - lo == 1 {
        return v[lo].clone();
    }
    if fuel == 0 {
        return [0u8; 32].to_vec();
    }
    let n = hi - lo;
    let mid = lo + n / 2 + n % 2;
    let mut m: Vec<u8> = Vec::new();
    append_all(&mut m, &NODE);
    append_all(&mut m, &merkle_node::<K>(fuel - 1, v, lo, mid));
    append_all(&mut m, &merkle_node::<K>(fuel - 1, v, mid, hi));
    K::keccak256(&m).to_vec()
}

/// $\mathcal{M}_B(\mathbf{v}, \mathcal{H}_K)$ (GP eq. `simplemerkleroot`): the zero hash for no items,
/// $\mathcal{H}_K(\mathbf{v}_0)$ for one, and otherwise $N(\mathbf{v}, \mathcal{H}_K)$, which for two or more
/// items is $\mathcal{H}_K(\mathtt{\$node} \frown N(\text{first } \lceil n/2 \rceil) \frown N(\text{rest}))$ with
/// fuel $n - 1$ below. Always 32 octets.
///
/// Refines `JAM.Merkle.root JAM.Keccak.keccak256 v`.
pub fn merkle_root<K: Keccak256>(v: &[Vec<u8>]) -> Hash {
    let n = v.len();
    if n == 0 {
        return [0u8; 32];
    }
    if n == 1 {
        return K::keccak256(&v[0]);
    }
    let mid = n / 2 + n % 2;
    let mut m: Vec<u8> = Vec::new();
    append_all(&mut m, &NODE);
    append_all(&mut m, &merkle_node::<K>(n - 1, v, 0, mid));
    append_all(&mut m, &merkle_node::<K>(n - 1, v, mid, n));
    K::keccak256(&m)
}

/// One accumulation output $(s, h) \in \theta'$: a service and its output hash.
#[derive(Clone, Copy)]
pub struct AccOutput {
    pub service: u32,
    pub hash: Hash,
}

/// $\mathcal{E}_4(s) \frown h$.
pub fn acc_output_item(o: &AccOutput) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    let s = o.service;
    m.push((s % 256) as u8);
    m.push((s / 256 % 256) as u8);
    m.push((s / 65536 % 256) as u8);
    m.push((s / 16777216 % 256) as u8);
    append_all(&mut m, &o.hash);
    m
}

/// $\mathcal{M}_B([\mathcal{E}_4(s) \frown \mathcal{E}(h) \mid (s, h) \in \theta'], \mathcal{H}_K)$ (GP v0.8.1 eq.
/// `accoutbeltdef`): the root of the block's accumulation outputs.
///
/// Refines `JAM.accOutRoot theta`.
pub fn acc_out_root<K: Keccak256>(theta: &[AccOutput]) -> Hash {
    let mut items: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < theta.len() {
        items.push(acc_output_item(&theta[i]));
        i += 1;
    }
    merkle_root::<K>(&items)
}

/// One entry of $\beta_H$ (GP eq. `recenthistoryspec`): header hash $h$, state root $s$,
/// accumulation-output super-peak $b$, timeslot $t$ and the reported packages $\mathbf{p}$
/// (work-package hash to segment root).
pub struct RecentBlock {
    pub header_hash: Hash,
    pub state_root: Hash,
    pub acc_root: Hash,
    pub slot: u32,
    pub reported: SortedMap<Hash, Hash>,
}

/// $\beta_H^\dagger$ (GP eq. `correctlaststateroot`): `h` with its last entry's state root set to
/// $\mathbf{H}_R$.
///
/// Refines `JAM.Recent.withParentRoot h parent_state_root`.
pub fn with_parent_root(mut h: Vec<RecentBlock>, parent_state_root: Hash) -> Vec<RecentBlock> {
    let n = h.len();
    if n > 0 {
        h[n - 1].state_root = parent_state_root;
    }
    h
}

/// A reported package $(((g_\mathbf{r})_\mathbf{s})_p, ((g_\mathbf{r})_\mathbf{s})_e)$ of a guarantee.
#[derive(Clone, Copy)]
pub struct Reported {
    pub package: Hash,
    pub segment_root: Hash,
}

/// What the recent-history transition reads from the block and from accumulation.
pub struct HistoryInput {
    /// $\mathcal{H}(\mathbf{H})$.
    pub header_hash: Hash,
    /// $\mathbf{H}_R$ (not read by `recent_history_of`; it is already in $\beta_H^\dagger$).
    pub parent_state_root: Hash,
    /// The accumulation-output root (`acc_out_root`).
    pub acc_root: Hash,
    /// $\mathbf{H}_T$.
    pub slot: u32,
    /// The guarantees' reported packages, in $\mathbf{E}_G$'s order.
    pub reported: Vec<Reported>,
}

/// $\mathbf{p}$: the dictionary of the reported packages, built by inserting each pair in order, so a
/// later pair for the same package replaces an earlier one, as in jam-lean's `ofList`.
pub fn reported_map(r: &[Reported]) -> SortedMap<Hash, Hash> {
    let mut m: SortedMap<Hash, Hash> = SortedMap::empty();
    let mut i = 0;
    while i < r.len() {
        m.insert(r[i].package, r[i].segment_root);
        i += 1;
    }
    m
}

/// An empty entry, left behind when an entry is moved out of a vector.
fn placeholder() -> RecentBlock {
    RecentBlock { header_hash: [0; 32], state_root: [0; 32], acc_root: [0; 32], slot: 0, reported: SortedMap::empty() }
}

/// The last `n` of `h ⌢ [e]`. Computed without forming $|h| + 1$, so nothing overflows.
pub fn keep_last(mut h: Vec<RecentBlock>, e: RecentBlock, n: usize) -> Vec<RecentBlock> {
    let mut out: Vec<RecentBlock> = Vec::new();
    if n == 0 {
        return out;
    }
    let room = n - 1;
    let len = h.len();
    let mut i = if len > room { len - room } else { 0 };
    while i < len {
        out.push(core::mem::replace(&mut h[i], placeholder()));
        i += 1;
    }
    out.push(e);
    out
}

/// $\beta'$ from $\beta_H^\dagger$ and $\beta_B$ (GP v0.8.1 §7, eqs. `accoutbeltdef`, `recenthistorydef`):
/// append the accumulation-output root to the belt, and append the new block's entry (state root
/// zero, super-peak of the new belt, reported packages $\mathbf{p}$) to $\beta_H^\dagger$, keeping the last
/// `recent_len` = $\mathsf{H}$.
///
/// Refines `JAM.recentHistoryOf params dagger belt i` with `params.recentHistoryLen = recent_len`.
pub fn recent_history_of<K: Keccak256>(
    recent_len: usize,
    dagger: Vec<RecentBlock>,
    belt: Mmr,
    i: &HistoryInput,
) -> (Vec<RecentBlock>, Mmr) {
    let belt2 = mmr_append::<K>(belt, i.acc_root);
    let entry = RecentBlock {
        header_hash: i.header_hash,
        state_root: [0; 32],
        acc_root: super_peak::<K>(&belt2),
        slot: i.slot,
        reported: reported_map(&i.reported),
    };
    (keep_last(dagger, entry, recent_len), belt2)
}

#[cfg(test)]
mod tests;
