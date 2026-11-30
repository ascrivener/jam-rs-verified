//! $T(\sigma)$, the state serialization (GP v0.8.1 Appendix D, jam-lean `JAM.State.serializeList`),
//! component by component. Each function is proved equal to its jam-lean counterpart in
//! `lean/Refines/JamBlock/Serialize.lean`. The assembly into a dictionary and the state root follow
//! once every field of `State` has landed.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, output appended to a `&mut Vec<u8>`.

use core::cmp::Ordering;
use jam_account::{Hasher, Key27, ServiceAccount};
use jam_codec::{encode_fixed, encode_hash, encode_nat, AvailAssignment, Encode, Hash};
use jam_collections::{Key, SortedMap, SortedSet};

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
    let d = H::hash256(&m);
    let mut a = [0u8; 27];
    let mut i = 0;
    while i < 27 {
        a[i] = d[i];
        i += 1;
    }
    key_of_service_hash(s, &Key27(a))
}

/// $\mathcal{E}$ of a hash sequence without length (`seq id`).
pub fn encode_hashes(hs: &[Hash], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < hs.len() {
        encode_hash(&hs[i], out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow \mathbf{h})$ of a hash sequence (`varSeq id`).
pub fn encode_var_hashes(hs: &[Hash], out: &mut Vec<u8>) {
    encode_nat(hs.len() as u64, out);
    encode_hashes(hs, out);
}

/// $C(1)$: $\alpha$, each pool with its length. Refines `seq (varSeq id)`.
pub fn encode_auth_pools(a: &[Vec<Hash>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < a.len() {
        encode_var_hashes(&a[i], out);
        i += 1;
    }
}

/// $C(2)$: $\phi$, each queue without length. Refines `seq (seq id)`.
pub fn encode_auth_queue(q: &[Vec<Hash>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < q.len() {
        encode_hashes(&q[i], out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow \mathbf{k})$ of validator keys (336 octets each). Refines `Serialize.keys`.
pub fn encode_keys(k: &[[u8; 336]], out: &mut Vec<u8>) {
    encode_nat(k.len() as u64, out);
    let mut i = 0;
    while i < k.len() {
        out.extend_from_slice(&k[i]);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow s)$ of a set of hashes, ascending. Refines `Serialize.hashSet`.
pub fn encode_hash_set(s: &SortedSet<Hash>, out: &mut Vec<u8>) {
    encode_var_hashes(s.as_slice(), out);
}

/// $C(10)$: $\rho$, each core as $\text{¿}(g, \mathcal{E}_4(t))$. Refines `Serialize.avail`.
pub fn encode_avail(r: &[Option<AvailAssignment>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < r.len() {
        match &r[i] {
            None => out.push(0),
            Some(a) => {
                out.push(1);
                a.encode(out);
            }
        }
        i += 1;
    }
}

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
    let mut i = 0;
    while i < assigners.len() {
        encode_fixed(4, assigners[i] as u64, out);
        i += 1;
    }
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

/// $C(15)$: $\xi$, each set with its length. Refines `Serialize.accumulated`.
pub fn encode_accumulated(x: &[SortedSet<Hash>], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < x.len() {
        encode_hash_set(&x[i], out);
        i += 1;
    }
}

/// $C(16)$: $\theta$. Refines `Serialize.lastAccOut`.
pub fn encode_last_acc_out(t: &[(u32, Hash)], out: &mut Vec<u8>) {
    encode_nat(t.len() as u64, out);
    let mut i = 0;
    while i < t.len() {
        encode_fixed(4, t[i].0 as u64, out);
        encode_hash(&t[i].1, out);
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

#[cfg(test)]
mod tests;
