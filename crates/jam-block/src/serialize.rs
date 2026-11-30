//! $T(\sigma)$, the state serialization (GP v0.8.1 Appendix D, jam-lean `JAM.State.serializeList`),
//! component by component. Each function is proved equal to its jam-lean counterpart in
//! `lean/Refines/JamBlock/Serialize.lean`. The assembly into a dictionary and the state root follow
//! once every field of `State` has landed.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, output appended to a `&mut Vec<u8>`.

use core::cmp::Ordering;
use jam_accumulate::accumulation::ReadyEntry;
use jam_account::{state_key_hash, Hasher, Key27, ServiceAccount};
use jam_codec::{encode_fixed, encode_hash, encode_nat, encode_seq, AvailAssignment, Encode, Hash, HashSet};
use jam_codec::RecentBlock;
use jam_collections::{Key, SortedMap, SortedSet};
use jam_statistics::{CoreRecord, ValidatorRecord};

/// A state key $\mathbb{B}_{31}$ (jam-trie's `Key`), ordered lexicographically.
#[derive(Clone, Copy)]
pub struct Key31(pub jam_trie::Key);

impl Key for Key31 {
    fn key_cmp(&self, other: &Key31) -> Ordering {
        let mut i = 0;
        while i < 31 {
            if self.0[i] != other.0[i] {
                if self.0[i] < other.0[i] {
                    return Ordering::Less;
                } else {
                    return Ordering::Greater;
                }
            }
            i += 1;
        }
        Ordering::Equal
    }
}

/// $C(i)$: $[i, 0, 0, \dots]$. Refines `JAM.Trie.keyOfIndex`.
pub fn key_of_index(i: u8) -> Key31 {
    let mut k = [0u8; 31];
    k[0] = i;
    Key31(k)
}

/// $C(i, s)$: $[i, n_0, 0, n_1, 0, n_2, 0, n_3, 0, 0, \dots]$ with $n = \mathcal{E}_4(s)$.
/// Refines `JAM.Trie.keyOfService`.
pub fn key_of_service(i: u8, s: u32) -> Key31 {
    let mut k = [0u8; 31];
    k[0] = i;
    k[1] = (s & 0xff) as u8;
    k[3] = ((s >> 8) & 0xff) as u8;
    k[5] = ((s >> 16) & 0xff) as u8;
    k[7] = ((s >> 24) & 0xff) as u8;
    Key31(k)
}

/// $C(s, \cdot)$ from the 27 octets an account keeps: $[n_0, a_0, n_1, a_1, n_2, a_2, n_3, a_3, a_4, \dots, a_{26}]$.
/// Refines `JAM.Trie.keyOfServiceHash`.
pub fn key_of_service_hash(s: u32, a: &Key27) -> Key31 {
    let mut k = [0u8; 31];
    k[0] = (s & 0xff) as u8;
    k[1] = a.0[0];
    k[2] = ((s >> 8) & 0xff) as u8;
    k[3] = a.0[1];
    k[4] = ((s >> 16) & 0xff) as u8;
    k[5] = a.0[2];
    k[6] = ((s >> 24) & 0xff) as u8;
    k[7] = a.0[3];
    let mut j = 4;
    while j < 27 {
        k[4 + j] = a.0[j];
        j += 1;
    }
    Key31(k)
}

/// The key of preimage $h$ of service $s$: $C(s, \mathcal{E}_4(2^{32} - 2) \frown h)$.
/// Refines `JAM.Trie.keyOfServiceData s (fixed 4 (2^32 - 2) ++ h)`.
pub fn key_of_preimage<H: Hasher>(s: u32, h: &Hash) -> Key31 {
    let mut m: Vec<u8> = Vec::new();
    encode_fixed(4, (1u64 << 32) - 2, &mut m);
    encode_hash(h, &mut m);
    key_of_service_hash(s, &state_key_hash::<H>(&m))
}

/// An element encoder $\mathcal{E}$ for the state's components, on types jam-block does not own
/// (jam-codec's `Encode` cannot be implemented for them here). Each instance is proved to refine
/// its jam-lean encoder in `lean/Refines/JamBlock/Serialize.lean`.
pub trait Component {
    fn put(&self, out: &mut Vec<u8>);
}

/// $\mathcal{E}([x_0, x_1, \dots])$: each element in order, without length (`Codec.seq`).
pub fn put_seq<T: Component>(xs: &[T], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < xs.len() {
        xs[i].put(out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow [x_0, x_1, \dots])$: the length, then each element (`Codec.varSeq`).
pub fn put_var_seq<T: Component>(xs: &[T], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    put_seq(xs, out);
}

/// A hash: its 32 octets.
impl Component for Hash {
    fn put(&self, out: &mut Vec<u8>) {
        encode_hash(self, out);
    }
}

/// A validator key: its 336 octets.
impl Component for [u8; 336] {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
}

/// An authorizer pool: its hashes with their count, $\updownarrow \mathbf{h}$.
impl Component for Vec<Hash> {
    fn put(&self, out: &mut Vec<u8>) {
        put_var_seq(self, out);
    }
}

/// A core's availability entry: $\text{¿}(g, \mathcal{E}_4(t))$.
impl Component for Option<AvailAssignment> {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            None => out.push(0),
            Some(a) => {
                out.push(1);
                a.encode(out);
            }
        }
    }
}

/// An accumulation output $(\mathcal{E}_4(s), h)$.
impl Component for (u32, Hash) {
    fn put(&self, out: &mut Vec<u8>) {
        encode_fixed(4, self.0 as u64, out);
        encode_hash(&self.1, out);
    }
}

/// $C(2)$: $\phi$, each queue without length. Refines `seq (seq id)`.
pub fn encode_auth_queue(q: &[Vec<Hash>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < q.len() {
        put_seq(&q[i], out);
        i += 1;
    }
}

// `HashSet`, `SortedSet`, `Entry`, `RecentBlock` and the statistics records get plain functions/loops, not `Component` impls: scripts/strip-dep-types.py
// rejects an impl of a local trait on a dependency's type (see scripts/extract.sh).

/// $C(12)$: $\chi$. Refines `Serialize.privileges`.
pub fn encode_privileges(
    manager: u32,
    assigners: &[u32],
    delegator: u32,
    registrar: u32,
    always_acc: &SortedMap<u32, u64>,
    out: &mut Vec<u8>,
) {
    encode_fixed(4, manager as u64, out);
    encode_seq(assigners, out);
    encode_fixed(4, delegator as u64, out);
    encode_fixed(4, registrar as u64, out);
    let z = always_acc.as_slice();
    encode_nat(z.len() as u64, out);
    let mut j = 0;
    while j < z.len() {
        encode_fixed(4, z[j].key as u64, out);
        encode_fixed(8, z[j].value, out);
        j += 1;
    }
}

/// $\mathcal{E}(\updownarrow s)$ of a set of hashes, ascending. Refines `Serialize.hashSet`.
pub fn encode_hash_set(s: &HashSet, out: &mut Vec<u8>) {
    put_var_seq(s.as_slice(), out);
}

/// $C(15)$: $\xi$, each set with its count. Refines `Serialize.accumulated`.
pub fn encode_accumulated(x: &[HashSet], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < x.len() {
        encode_hash_set(&x[i], out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow s)$ of a sorted set of hashes (jam-collections), ascending.
pub fn encode_sorted_hashes(s: &SortedSet<Hash>, out: &mut Vec<u8>) {
    put_var_seq(s.as_slice(), out);
}

/// $C(5)$: $\psi$, the four sets in order $G, B, W, O$. Refines `Serialize.disputes`.
pub fn encode_disputes(
    good: &SortedSet<Hash>,
    bad: &SortedSet<Hash>,
    wonky: &SortedSet<Hash>,
    offenders: &SortedSet<Hash>,
    out: &mut Vec<u8>,
) {
    encode_sorted_hashes(good, out);
    encode_sorted_hashes(bad, out);
    encode_sorted_hashes(wonky, out);
    encode_sorted_hashes(offenders, out);
}

/// One entry of $\beta_H$: $h, b, s, \mathcal{E}_4(t), \updownarrow \mathbf{p}$ (the dictionary ascending by key).
pub fn encode_recent_block(b: &RecentBlock, out: &mut Vec<u8>) {
    encode_hash(&b.header_hash, out);
    encode_hash(&b.acc_root, out);
    encode_hash(&b.state_root, out);
    encode_fixed(4, b.slot as u64, out);
    let p = b.reported.as_slice();
    encode_nat(p.len() as u64, out);
    let mut i = 0;
    while i < p.len() {
        encode_hash(&p[i].key, out);
        encode_hash(&p[i].value, out);
        i += 1;
    }
}

/// $C(3)$'s first part: $\updownarrow \beta_H$. (The second, $\mathcal{E}_M(\beta_B)$, is jam-history's `encode_mmr`.)
pub fn encode_recent_history(h: &[RecentBlock], out: &mut Vec<u8>) {
    encode_nat(h.len() as u64, out);
    let mut i = 0;
    while i < h.len() {
        encode_recent_block(&h[i], out);
        i += 1;
    }
}

/// A validator record: its six counters as naturals. Refines `Serialize.valRecord`.
pub fn encode_val_record(r: &ValidatorRecord, out: &mut Vec<u8>) {
    encode_nat(r.blocks, out);
    encode_nat(r.tickets, out);
    encode_nat(r.preimages, out);
    encode_nat(r.preimages_size, out);
    encode_nat(r.guarantees, out);
    encode_nat(r.assurances, out);
}

/// $\updownarrow \pi_V$ or $\updownarrow \pi_L$.
pub fn encode_val_records(rs: &[ValidatorRecord], out: &mut Vec<u8>) {
    encode_nat(rs.len() as u64, out);
    let mut i = 0;
    while i < rs.len() {
        encode_val_record(&rs[i], out);
        i += 1;
    }
}

/// A core record: its eight naturals. Refines `Serialize.coreRecord`.
pub fn encode_core_record(r: &CoreRecord, out: &mut Vec<u8>) {
    encode_nat(r.da_load, out);
    encode_nat(r.popularity, out);
    encode_nat(r.imports, out);
    encode_nat(r.xt_count, out);
    encode_nat(r.xt_size, out);
    encode_nat(r.exports, out);
    encode_nat(r.bundle_len, out);
    encode_nat(r.gas_used, out);
}

/// $\pi_C$, without count.
pub fn encode_core_records(rs: &[CoreRecord], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < rs.len() {
        encode_core_record(&rs[i], out);
        i += 1;
    }
}

/// One ready-queue entry $(r, \updownarrow d)$: the report, then its dependencies with their count.
pub fn encode_ready_entry(e: &ReadyEntry, out: &mut Vec<u8>) {
    e.report.encode(out);
    encode_hash_set(&e.deps, out);
}

/// One slot of $\omega$: its entries with their count.
pub fn encode_ready_queue(q: &[ReadyEntry], out: &mut Vec<u8>) {
    encode_nat(q.len() as u64, out);
    let mut i = 0;
    while i < q.len() {
        encode_ready_entry(&q[i], out);
        i += 1;
    }
}

/// $C(14)$: $\omega$, each slot with its count. Refines `Serialize.ready`.
pub fn encode_ready(w: &[Vec<ReadyEntry>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < w.len() {
        encode_ready_queue(&w[i], out);
        i += 1;
    }
}

/// $C(255, s)$: an account's information. Refines `Serialize.accountInfo`.
pub fn account_info(a: &ServiceAccount) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    encode_nat(0, &mut out);
    encode_hash(&a.code_hash, &mut out);
    encode_fixed(4, a.supervisor as u64, &mut out);
    encode_fixed(4, a.supervisor_created as u64, &mut out);
    encode_fixed(8, a.balance, &mut out);
    encode_fixed(8, a.supervisor_balance, &mut out);
    encode_fixed(8, a.min_acc_gas, &mut out);
    encode_fixed(8, a.min_memo_gas, &mut out);
    encode_fixed(8, a.octets, &mut out);
    encode_fixed(8, a.gratis, &mut out);
    encode_fixed(4, a.items as u64, &mut out);
    encode_fixed(4, a.created as u64, &mut out);
    encode_fixed(4, a.last_acc as u64, &mut out);
    encode_fixed(4, a.parent as u64, &mut out);
    out
}

/// Adds one account's key-value pairs to a serialized state (jam-lean `Serialize.account`): $C(255, s)$ with
/// the account information, every storage and request entry under its 27-octet hash part, and every
/// preimage under $C(s, \mathcal{E}_4(2^{32} - 2) \frown h)$, inserted in that order.
pub fn put_account<H: Hasher>(d: &mut SortedMap<Key31, Vec<u8>>, s: u32, a: &ServiceAccount) {
    d.insert(key_of_service(255, s), account_info(a));
    let e = a.entries.as_slice();
    let mut i = 0;
    while i < e.len() {
        d.insert(key_of_service_hash(s, &e[i].key), e[i].value.clone());
        i += 1;
    }
    let p = a.preimages.as_slice();
    let mut j = 0;
    while j < p.len() {
        d.insert(key_of_preimage::<H>(s, &p[j].key), p[j].value.clone());
        j += 1;
    }
}

/// Adds every account's pairs, in ascending service order (jam-lean's `flatMap` over $\delta$).
pub fn put_accounts<H: Hasher>(d: &mut SortedMap<Key31, Vec<u8>>, accounts: &SortedMap<u32, ServiceAccount>) {
    let s = accounts.as_slice();
    let mut i = 0;
    while i < s.len() {
        put_account::<H>(d, s[i].key, &s[i].value);
        i += 1;
    }
}

/// The entries of a serialized state $T(\sigma)$, ascending by key, as jam-trie's `(key, value)` pairs.
pub fn dict_entries(d: &SortedMap<Key31, Vec<u8>>) -> Vec<jam_trie::Entry> {
    let s = d.as_slice();
    let mut out: Vec<jam_trie::Entry> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        out.push((s[i].key.0, s[i].value.clone()));
        i += 1;
    }
    out
}

/// $M_\sigma$ of a serialized state (GP §D.2): the Merkle root of its dictionary. Refines `JAM.Trie.root`.
pub fn dict_root<H: jam_trie::Hasher>(d: &SortedMap<Key31, Vec<u8>>) -> Hash {
    jam_trie::root::<H>(&dict_entries(d))
}

#[cfg(test)]
mod tests;
