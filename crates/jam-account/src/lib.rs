//! Service accounts (GP v0.8.1 §9) as jam-lean's `JAM.ServiceAccount` holds them, written in the
//! subset of Rust that Aeneas translates. Each function is proved equal to its jam-lean definition
//! in `lean/Refines/JamAccount.lean`.
//!
//! As in jam-lean (its notes v0.8.1-A40–A43), storage $\mathbf{s}$ and requests $\mathbf{l}$ share
//! one dictionary keyed by the 27 octets of $\mathcal{H}$ that the state key $C(s, \mathbf{x})$
//! keeps ([`storage_key`], [`request_key`]), and the footprint terms $a_i$, $a_o$ are carried as
//! fields, updated by each accessor by exactly its change to GP eq. `deposits`.
//!
//! The hash function is a parameter (jam-shuffle's [`Hasher`]); the theorems hold for any implementation whose
//! translation computes Blake2b-256 (`Bridge.HashRefines`).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

use core::cmp::Ordering;
use jam_codec::{decode_le, encode_fixed, encode_nat};
use jam_collections::{Key, SortedMap};

/// The hash parameter $\mathcal{H}$ (Blake2b-256): jam-shuffle's `Hasher` trait, shared with the
/// other crates until the hash traits are consolidated into one crate.
pub use jam_shuffle::Hasher;

/// The 27 octets of $\mathcal{H}(\mathbf{x})$ that a state key $C(s, \mathbf{x})$ keeps (GP §D.1): the key
/// of an entry of [`ServiceAccount::entries`].
#[derive(Clone, Copy)]
pub struct Key27(pub [u8; 27]);

/// Ordered lexicographically, as jam-lean orders octet sequences.
impl Key for Key27 {
    fn key_cmp(&self, other: &Key27) -> Ordering {
        let mut i = 0;
        while i < 27 {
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

/// $\mathsf{B}_I$, the additional deposit per item (GP v0.8.1 `definitions.tex`; jam-lean
/// `Constants.Citemdeposit`).
pub const ITEM_DEPOSIT: u64 = 10;
/// $\mathsf{B}_L$, the additional deposit per octet (jam-lean `Constants.Cbytedeposit`).
pub const BYTE_DEPOSIT: u64 = 1;
/// $\mathsf{B}_S$, the basic minimum balance of a service (jam-lean `Constants.Cbasedeposit`).
pub const BASE_DEPOSIT: u64 = 100;
/// The bound of $\preimagelen = \mathbb{N}_{2^{32} - 2}$, the request lengths (jam-lean
/// `ServiceAccount.requestLenBound`).
pub const REQUEST_LEN_BOUND: u64 = (1u64 << 32) - 2;

/// A service account $\mathbb{A}$ (GP v0.8.1 eq. `serviceaccount`), field by field as jam-lean's
/// `JAM.ServiceAccount`.
pub struct ServiceAccount {
    /// $\mathbf{s}$ and $\mathbf{l}$, keyed by the hash part of their state key.
    pub entries: SortedMap<Key27, Vec<u8>>,
    /// $\mathbf{p}$: preimages, $\mathbb{H} \to \mathbb{B}$.
    pub preimages: SortedMap<[u8; 32], Vec<u8>>,
    /// $a_i$: the number of items, carried.
    pub items: u32,
    /// $a_o$: the octet footprint, carried.
    pub octets: u64,
    /// $f$: gratis storage offset.
    pub gratis: u64,
    /// $c$: code hash.
    pub code_hash: [u8; 32],
    /// $b$: balance.
    pub balance: u64,
    /// $u$: supervisor.
    pub supervisor: u32,
    /// The supervisor's creation slot, recorded with $u$.
    pub supervisor_created: u32,
    /// The supervisor balance.
    pub supervisor_balance: u64,
    /// $g$: minimum gas per accumulated work item.
    pub min_acc_gas: u64,
    /// $m$: minimum gas per deferred transfer.
    pub min_memo_gas: u64,
    /// $r$: creation timeslot.
    pub created: u32,
    /// $a$: most recent accumulation timeslot.
    pub last_acc: u32,
    /// $p$: parent service.
    pub parent: u32,
}

/// Cloning an account clones its dictionaries and copies its other fields (`checkpoint`'s
/// $y' \equiv x$ copies the whole partial state).
impl Clone for ServiceAccount {
    fn clone(&self) -> ServiceAccount {
        ServiceAccount {
            entries: self.entries.clone(),
            preimages: self.preimages.clone(),
            items: self.items,
            octets: self.octets,
            gratis: self.gratis,
            code_hash: self.code_hash,
            balance: self.balance,
            supervisor: self.supervisor,
            supervisor_created: self.supervisor_created,
            supervisor_balance: self.supervisor_balance,
            min_acc_gas: self.min_acc_gas,
            min_memo_gas: self.min_memo_gas,
            created: self.created,
            last_acc: self.last_acc,
            parent: self.parent,
        }
    }
}

/// The first 27 octets of $\mathcal{H}(\mathbf{x})$ (GP §D.1, merklization eq. C).
///
/// Refines `JAM.ServiceAccount.stateKeyHash x`.
pub fn state_key_hash<H: Hasher>(x: &[u8]) -> Key27 {
    let h = H::hash256(x);
    let mut out = [0u8; 27];
    let mut i = 0;
    while i < 27 {
        out[i] = h[i];
        i += 1;
    }
    Key27(out)
}

/// The hash part of storage key $\mathbf{k}$'s state key, $C(s, \mathcal{E}_4(2^{32}-1) \frown \mathbf{k})$.
///
/// Refines `JAM.ServiceAccount.storageKey k`.
pub fn storage_key<H: Hasher>(k: &[u8]) -> Key27 {
    let mut x: Vec<u8> = Vec::new();
    encode_fixed(4, 0xffff_ffff, &mut x);
    x.extend_from_slice(k);
    state_key_hash::<H>(&x)
}

/// The hash part of request $(h, z)$'s state key, $C(s, \mathcal{E}_4(z) \frown h)$.
///
/// Refines `JAM.ServiceAccount.requestKey h z`.
pub fn request_key<H: Hasher>(h: &[u8; 32], z: u32) -> Key27 {
    let mut x: Vec<u8> = Vec::new();
    encode_fixed(4, z as u64, &mut x);
    x.extend_from_slice(h);
    state_key_hash::<H>(&x)
}

/// $\mathcal{E}(\updownarrow[\mathcal{E}_4(x) \mid x \leftarrow \mathbf{t}])$, the serialized request history.
///
/// Refines `JAM.ServiceAccount.encodeSlots t`.
pub fn encode_slots(t: &[u32]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    encode_nat(t.len() as u64, &mut out);
    let mut i = 0;
    while i < t.len() {
        encode_fixed(4, t[i] as u64, &mut out);
        i += 1;
    }
    out
}

/// The 4-octet little-endian timeslot at `pos`.
fn slot_at(v: &[u8], pos: usize) -> u32 {
    decode_le(v, pos, 4) as u32
}

/// The inverse of [`encode_slots`] on $[\![ \mathbb{N}_T ]\!]_{:3}$: a length octet 0–3 followed by that many
/// 4-octet timeslots, and nothing else; any other value is not a request history.
///
/// Refines `JAM.ServiceAccount.decodeSlots v`.
pub fn decode_slots(v: &[u8]) -> Option<Vec<u32>> {
    let n = v.len();
    if n == 0 {
        return None;
    }
    let c = v[0] as usize;
    if n != 1 + 4 * c {
        return None;
    }
    if c > 3 {
        return None;
    }
    let mut t: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < c {
        t.push(slot_at(v, 1 + 4 * i));
        i += 1;
    }
    Some(t)
}

/// $(a_i, a_o)$ after writing $\mathbf{v}$ under a key of length `klen` whose old value has length `old`
/// (GP eq. `deposits`): the old entry leaves 1 and $34 + |\mathbf{k}| + |\text{old}|$ (natural subtraction,
/// as jam-lean), a non-empty $\mathbf{v}$ adds 1 and $34 + |\mathbf{k}| + |\mathbf{v}|$. `None` when the result
/// does not fit $a_i < 2^{32}$, $a_o < 2^{64}$: exactly when jam-lean's `storageWrite` gives
/// $a_i \ge 2^{32}$ or $a_o \ge 2^{64}$.
pub fn write_footprint(items: u32, octets: u64, klen: u64, old: Option<u64>, vlen: u64) -> Option<(u32, u64)> {
    let (i0, o0) = match old {
        Some(l) => (items.saturating_sub(1), octets.saturating_sub(34u64.saturating_add(klen).saturating_add(l))),
        None => (items, octets),
    };
    if vlen == 0 {
        Some((i0, o0))
    } else {
        if i0 == u32::MAX {
            return None;
        }
        if klen > u64::MAX - 34 {
            return None;
        }
        let add = 34 + klen;
        if vlen > u64::MAX - add {
            return None;
        }
        let add = add + vlen;
        if o0 > u64::MAX - add {
            return None;
        }
        Some((i0 + 1, o0 + add))
    }
}

/// $(a_i, a_o)$ after setting request $(h, z)$ (GP eq. `deposits`): unchanged if the request exists,
/// else 2 more items and $81 + z$ more octets. `None` when the result does not fit $a_i < 2^{32}$,
/// $a_o < 2^{64}$.
pub fn request_footprint(items: u32, octets: u64, exists: bool, z: u32) -> Option<(u32, u64)> {
    if exists {
        return Some((items, octets));
    }
    if items > u32::MAX - 2 {
        return None;
    }
    let add = 81 + z as u64;
    if octets > u64::MAX - add {
        return None;
    }
    Some((items + 2, octets + add))
}

/// $a_t$'s sum before $\max(0, \cdot)$, $\mathsf{B}_S + \mathsf{B}_I \cdot a_i + \mathsf{B}_L \cdot a_o - f$ with natural
/// subtraction (GP eq. `deposits`), for the given footprint and gratis offset.
///
/// `u128` here (Adam, 2026-11-29, D3): $a_t$ exceeds $2^{64}$ when $a_o$ is near $2^{64}$, which
/// jam-lean's unbounded `Nat` allows; binary-friendly permits `u128` where GP needs it.
pub fn threshold(items: u32, octets: u64, gratis: u64) -> u128 {
    let s = BASE_DEPOSIT as u128 + ITEM_DEPOSIT as u128 * items as u128 + BYTE_DEPOSIT as u128 * octets as u128;
    let g = gratis as u128;
    if s > g {
        s - g
    } else {
        0
    }
}

/// The length of a value, if any.
fn len_of(o: Option<&Vec<u8>>) -> Option<u64> {
    match o {
        Some(v) => Some(v.len() as u64),
        None => None,
    }
}

/// $I(\mathbf{l}, t)$: whether a preimage with history $\mathbf{l}$ is available at $t$ (GP eq.
/// `historicallookup`).
///
/// Refines `JAM.ServiceAccount.availableAt l t`.
pub fn available_at(l: &[u32], t: u32) -> bool {
    let n = l.len();
    if n == 1 {
        l[0] <= t
    } else if n == 2 {
        l[0] <= t && t < l[1]
    } else if n == 3 {
        (l[0] <= t && t < l[1]) || l[2] <= t
    } else {
        false
    }
}

impl ServiceAccount {
    /// $a_t$, the threshold balance (GP eq. `deposits`).
    ///
    /// Refines `JAM.ServiceAccount.minBalance a`. `u128`: see [`threshold`].
    pub fn min_balance(&self) -> u128 {
        threshold(self.items, self.octets, self.gratis)
    }

    /// $\mathbf{s}[\mathbf{k}]$: the storage value under $\mathbf{k}$, if any.
    ///
    /// Refines `JAM.ServiceAccount.storageGet a k`.
    pub fn storage_get<H: Hasher>(&self, k: &[u8]) -> Option<&Vec<u8>> {
        self.entries.get(&storage_key::<H>(k))
    }

    /// The state-key hash of $\mathbf{k}$ and the footprint after $\Omega_W$ writes $\mathbf{v}$ under it
    /// ([`write_footprint`]), without changing the account. A host call checks the footprint (and the
    /// threshold balance) before it commits the write with [`ServiceAccount::storage_commit`].
    pub fn storage_write_counts<H: Hasher>(&self, k: &[u8], v: &[u8]) -> (Key27, Option<(u32, u64)>) {
        let key = storage_key::<H>(k);
        let old = len_of(self.entries.get(&key));
        (key, write_footprint(self.items, self.octets, k.len() as u64, old, v.len() as u64))
    }

    /// Sets the entry `key` to $\mathbf{v}$ (removing it for an empty $\mathbf{v}$) and the footprint to
    /// `(items, octets)`.
    pub fn storage_commit(&mut self, key: Key27, v: &[u8], items: u32, octets: u64) {
        if v.len() == 0 {
            self.entries.remove(&key);
        } else {
            let mut val: Vec<u8> = Vec::new();
            val.extend_from_slice(v);
            self.entries.insert(key, val);
        }
        self.items = items;
        self.octets = octets;
    }

    /// The account after $\Omega_W$ writes $\mathbf{v}$ under $\mathbf{k}$: `true` and the account changed, or
    /// `false` and the account unchanged when the footprint would not fit (see [`write_footprint`]).
    ///
    /// Refines `JAM.ServiceAccount.storageWrite a k v`.
    pub fn storage_write<H: Hasher>(&mut self, k: &[u8], v: &[u8]) -> bool {
        let (key, c) = self.storage_write_counts::<H>(k, v);
        match c {
            Some((i, o)) => {
                self.storage_commit(key, v, i, o);
                true
            }
            None => false,
        }
    }

    /// $\mathbf{l}[h, z]$: the request history of $(h, z)$, if any. None for $z \notin \preimagelen$, and
    /// for a stored value that does not decode as $[\![ \mathbb{N}_T ]\!]_{:3}$.
    ///
    /// Refines `JAM.ServiceAccount.requestGet a h z`.
    pub fn request_get<H: Hasher>(&self, h: &[u8; 32], z: u64) -> Option<Vec<u32>> {
        if z >= REQUEST_LEN_BOUND {
            return None;
        }
        match self.entries.get(&request_key::<H>(h, z as u32)) {
            Some(v) => decode_slots(v),
            None => None,
        }
    }

    /// Whether $\mathbf{l}[h, z]$ is defined.
    fn request_exists<H: Hasher>(&self, h: &[u8; 32], z: u32) -> bool {
        match self.request_get::<H>(h, z as u64) {
            Some(_) => true,
            None => false,
        }
    }

    /// The state-key hash of $(h, z)$ and the footprint after setting $\mathbf{l}[h, z]$
    /// ([`request_footprint`]), without changing the account.
    pub fn request_set_counts<H: Hasher>(&self, h: &[u8; 32], z: u32) -> (Key27, Option<(u32, u64)>) {
        let exists = self.request_exists::<H>(h, z);
        (request_key::<H>(h, z), request_footprint(self.items, self.octets, exists, z))
    }

    /// Sets the entry `key` to the encoded history `t` and the footprint to `(items, octets)`.
    pub fn request_commit(&mut self, key: Key27, t: &[u32], items: u32, octets: u64) {
        self.entries.insert(key, encode_slots(t));
        self.items = items;
        self.octets = octets;
    }

    /// The account with $\mathbf{l}[h, z]$ set to `t`: `true` and the account changed, or `false` and the
    /// account unchanged when the footprint would not fit.
    ///
    /// Refines `JAM.ServiceAccount.requestSet a h z t`.
    pub fn request_set<H: Hasher>(&mut self, h: &[u8; 32], z: u32, t: &[u32]) -> bool {
        let (key, c) = self.request_set_counts::<H>(h, z);
        match c {
            Some((i, o)) => {
                self.request_commit(key, t, i, o);
                true
            }
            None => false,
        }
    }

    /// The account with $(h, z)$ removed from $\mathbf{l}$, which takes 2 from $a_i$ and $81 + z$ from
    /// $a_o$ (natural subtraction); unchanged without a request for $(h, z)$.
    ///
    /// Refines `JAM.ServiceAccount.requestErase a h z`.
    pub fn request_erase<H: Hasher>(&mut self, h: &[u8; 32], z: u32) {
        if self.request_exists::<H>(h, z) {
            self.entries.remove(&request_key::<H>(h, z));
            self.items = self.items.saturating_sub(2);
            self.octets = self.octets.saturating_sub(81 + z as u64);
        }
    }

    /// $\Lambda(a, t, h)$: the preimage of $h$ if the account held it at timeslot $t$ (GP eq.
    /// `historicallookup`).
    ///
    /// Refines `JAM.ServiceAccount.historicalLookup a t h`.
    pub fn historical_lookup<H: Hasher>(&self, t: u32, h: &[u8; 32]) -> Option<&Vec<u8>> {
        match self.preimages.get(h) {
            None => None,
            Some(p) => match self.request_get::<H>(h, p.len() as u64) {
                None => None,
                Some(l) => {
                    if available_at(&l, t) {
                        Some(p)
                    } else {
                        None
                    }
                }
            },
        }
    }
}

/// $\mathbf{d} \in \langle \mathbb{N}_S \to \mathbb{A} \rangle$: the service accounts (GP eq. `serviceaccounts`).
pub type Accounts = SortedMap<u32, ServiceAccount>;

/// The effective supervisor of $s$ in $\mathbf{d}$ (GP v0.8.1 eq. `effectivesupervisor`): the designated
/// supervisor $u = \mathbf{d}[s]_u$ if $u \in \mathcal{K}(\mathbf{d})$ and $\mathbf{d}[u]_r$ equals the recorded creation
/// slot, and $s$ itself otherwise (also for $s \notin \mathcal{K}(\mathbf{d})$, jam-lean note A45).
///
/// Refines `JAM.effectiveSupervisor d s`.
pub fn effective_supervisor(d: &Accounts, s: u32) -> u32 {
    match d.get(&s) {
        None => s,
        Some(a) => match d.get(&a.supervisor) {
            Some(su) => {
                if su.created == a.supervisor_created {
                    a.supervisor
                } else {
                    s
                }
            }
            None => s,
        },
    }
}

#[cfg(test)]
mod tests;
