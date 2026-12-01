//! The Safrole transition (GP v0.8.1 §6), as jam-lean's `JAM.safrole` and `JAM.sealValid`
//! (`JAM/Safrole.lean`): key rotation with the offenders filter $\Phi$ and the new ring root
//! $\gamma'_Z$, entropy $\eta'$, the slot-sealer sequence $\gamma'_S$, the markers $\mathbf{H}_E$ and
//! $\mathbf{H}_W$, the tickets extrinsic and the accumulator $\gamma'_A$; and the header's seal and
//! entropy-source conditions.
//!
//! The errors and their order are jam-lean's. Cryptography is a parameter: Blake2b-256 through
//! jam-hash's [`Blake2b256`], the Bandersnatch Thin VRF through [`BsVrf`] and the ring VRF through
//! [`BsRing`].
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

#![forbid(unsafe_code)]

use jam_codec::{EpochMark, Hash, Ticket, TicketProof, ValidatorKey, ValidatorKeys};
use jam_hash::Blake2b256;

/// The Bandersnatch Thin VRF (GP Appendix G): verification and output.
pub trait BsVrf {
    /// $s \in \bar{\mathbb{V}}_k^m\langle c \rangle$.
    fn bs_verify(key: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool;
    /// $\mathcal{Y}(s)$.
    fn bs_output(sig: &[u8]) -> [u8; 32];
}

/// The Bandersnatch ring VRF (GP Appendix G): ring root, verification and output.
pub trait BsRing {
    /// $\mathcal{O}(\mathbf{k})$.
    fn ring_root(&self, keys: &[[u8; 32]]) -> Vec<u8>;
    /// $p \in \mathring{\mathbb{V}}_r^m\langle c \rangle$.
    fn ring_verify(&self, root: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool;
    /// $\mathcal{Y}(p)$.
    fn ring_output(&self, proof: &[u8]) -> [u8; 32];
}

/// $\gamma_S$: a full complement of tickets, or the fallback Bandersnatch keys.
pub enum SealKeys {
    Tickets(Vec<Ticket>),
    Keys(Vec<Hash>),
}

/// The state Safrole reads and writes.
pub struct SafroleState {
    pub tau: u32,
    pub eta: [Hash; 4],
    pub prev: Vec<ValidatorKey>,
    pub active: Vec<ValidatorKey>,
    pub pending: Vec<ValidatorKey>,
    pub staging: Vec<ValidatorKey>,
    pub accumulator: Vec<Ticket>,
    pub seal_keys: SealKeys,
    pub ring_root: Vec<u8>,
}

/// What the transition reads from the block and the rest of the state.
pub struct SafroleInput {
    /// $\mathbf{H}_T$.
    pub slot: u32,
    /// $\mathcal{Y}(\mathbf{H}_V)$.
    pub entropy: Hash,
    /// $\mathbf{E}_T$.
    pub tickets: Vec<TicketProof>,
    /// $\psi'_O$ (Ed25519 keys).
    pub offenders: Vec<Hash>,
}

/// $\mathbf{H}_E$ and $\mathbf{H}_W$.
pub struct SafroleOutput {
    pub epoch_mark: Option<EpochMark>,
    pub tickets_mark: Option<Vec<Ticket>>,
}

/// Why a block is invalid for Safrole (jam-lean `SafroleError`, the vectors' names).
pub enum SafroleError {
    BadSlot,
    UnexpectedTicket,
    BadTicketOrder,
    BadTicketProof,
    BadTicketAttempt,
    DuplicateTicket,
    UselessTicket,
}

/// The chain constants Safrole reads: $\mathsf{E}$, $\mathsf{Y}$, $\mathsf{K}$.
pub struct Params {
    pub epoch_len: u32,
    pub tail_start: u32,
    pub max_block_tickets: u32,
}

/// `$jam_ticket_seal`, `$jam_fallback_seal`, `$jam_entropy` (their octets).
pub const X_TICKET: [u8; 15] = *b"jam_ticket_seal";
pub const X_FALLBACK: [u8; 17] = *b"jam_fallback_seal";
pub const X_ENTROPY: [u8; 11] = *b"jam_entropy";

/// $x / y$ on naturals (0 for $y = 0$).
pub fn div0(x: u32, y: u32) -> u32 {
    if y == 0 {
        0
    } else {
        x / y
    }
}

/// $x \bmod y$ on naturals ($x$ for $y = 0$).
pub fn mod0(x: u32, y: u32) -> u32 {
    if y == 0 {
        x
    } else {
        x % y
    }
}

/// $k_b$, the Bandersnatch key.
pub fn key_bs(k: &ValidatorKey) -> Hash {
    let mut h = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        h[i] = k[i];
        i += 1;
    }
    h
}

/// $k_e$, the Ed25519 key.
pub fn key_ed(k: &ValidatorKey) -> Hash {
    let mut h = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        h[i] = k[32 + i];
        i += 1;
    }
    h
}

/// The null key $\nullvalkey$: zero except for its Ed25519 component $[2, 0, \dots]$.
pub fn null_key() -> ValidatorKey {
    let mut k = [0u8; 336];
    k[32] = 2;
    k
}

/// Two hashes are equal.
fn hash_eq(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `h` is one of `s`.
fn contains_hash(s: &[Hash], h: &Hash) -> bool {
    let mut i = 0;
    while i < s.len() {
        if hash_eq(&s[i], h) {
            return true;
        }
        i += 1;
    }
    false
}

/// $\Phi(\mathbf{k})$: keys whose Ed25519 component is an offender become the null key.
pub fn offenders_filter(offenders: &[Hash], k: &[ValidatorKey]) -> Vec<ValidatorKey> {
    let mut out: Vec<ValidatorKey> = Vec::new();
    let mut i = 0;
    while i < k.len() {
        if contains_hash(offenders, &key_ed(&k[i])) {
            out.push(null_key());
        } else {
            out.push(k[i]);
        }
        i += 1;
    }
    out
}

/// The Bandersnatch keys of `k`.
pub fn bs_keys(k: &[ValidatorKey]) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i = 0;
    while i < k.len() {
        out.push(key_bs(&k[i]));
        i += 1;
    }
    out
}

/// `a ⌢ b`.
fn concat(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    m.extend_from_slice(a);
    m.extend_from_slice(b);
    m
}

/// $\mathsf{X}_T \frown \eta \mathbin{+\!\!+} e$: the ticket context.
pub fn ticket_context(eta: &Hash, attempt: u8) -> Vec<u8> {
    let mut m = concat(&X_TICKET, eta);
    m.push(attempt);
    m
}

/// `a` is lexicographically below `b` (equal-length hashes).
pub fn hash_lt(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    false
}

/// The tickets are strictly ascending by identifier.
pub fn strictly_ordered(ts: &[Ticket]) -> bool {
    let mut i = 1;
    while i < ts.len() {
        if !hash_lt(&ts[i - 1].id, &ts[i].id) {
            return false;
        }
        i += 1;
    }
    true
}

/// Some ticket of `ts` has identifier `id`.
fn has_id(ts: &[Ticket], id: &Hash) -> bool {
    let mut i = 0;
    while i < ts.len() {
        if hash_eq(&ts[i].id, id) {
            return true;
        }
        i += 1;
    }
    false
}

/// Some ticket of `new` has an identifier in `acc`.
fn any_duplicate(new: &[Ticket], acc: &[Ticket]) -> bool {
    let mut i = 0;
    while i < new.len() {
        if has_id(acc, &new[i].id) {
            return true;
        }
        i += 1;
    }
    false
}

/// Every ticket of `new` has its identifier in `acc`.
fn all_kept(new: &[Ticket], acc: &[Ticket]) -> bool {
    let mut i = 0;
    while i < new.len() {
        if !has_id(acc, &new[i].id) {
            return false;
        }
        i += 1;
    }
    true
}

/// The position at which `t` goes into the sorted `out`: before the first ticket it is not above.
fn insert_pos(out: &[Ticket], t: &Ticket) -> usize {
    let mut j = 0;
    while j < out.len() {
        if !hash_lt(&out[j].id, &t.id) {
            return j;
        }
        j += 1;
    }
    out.len()
}

/// The first `n` tickets of `ts`.
fn take_tickets(ts: &[Ticket], n: usize) -> Vec<Ticket> {
    let mut out: Vec<Ticket> = Vec::new();
    let mut i = 0;
    while i < ts.len() && i < n {
        out.push(ts[i]);
        i += 1;
    }
    out
}

/// The first `cap` tickets of `t` inserted into the sorted `out` (of at most `cap` tickets) before
/// the first ticket it is not above.
fn insert_capped(out: Vec<Ticket>, t: &Ticket, cap: usize) -> Vec<Ticket> {
    let p = insert_pos(&out, t);
    if p >= cap {
        return out;
    }
    let mut o = if out.len() >= cap {
        take_tickets(&out, cap - 1)
    } else {
        out
    };
    // Aeneas models `insert` only strictly inside the vector; at the end it is a push.
    if p == o.len() {
        o.push(*t);
    } else {
        o.insert(p, *t);
    }
    o
}

/// The first `cap` tickets of `new ++ base` sorted by identifier, stably (jam-lean's
/// `(new ++ base).mergeSort … |>.take E`), by insertion from the end, never holding more than `cap`.
pub fn accumulate(new: &[Ticket], base: &[Ticket], cap: usize) -> Vec<Ticket> {
    let mut out: Vec<Ticket> = Vec::new();
    let mut i = base.len();
    while i > 0 {
        i -= 1;
        out = insert_capped(out, &base[i], cap);
    }
    let mut j = new.len();
    while j > 0 {
        j -= 1;
        out = insert_capped(out, &new[j], cap);
    }
    out
}

/// $Z$, the outside-in sequencer: $[\mathbf{s}_0, \mathbf{s}_{|\mathbf{s}|-1}, \mathbf{s}_1, \dots]$.
pub fn outside_in(s: &[Ticket]) -> Vec<Ticket> {
    let mut out: Vec<Ticket> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        if i % 2 == 0 {
            out.push(s[i / 2]);
        } else {
            out.push(s[s.len() - 1 - i / 2]);
        }
        i += 1;
    }
    out
}

/// $F(r, \mathbf{k})$, the fallback key sequence, for epochs of `epoch_len` slots.
pub fn fallback_keys<H: Blake2b256>(epoch_len: u32, r: &Hash, k: &[ValidatorKey]) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i: u32 = 0;
    while i < epoch_len {
        let mut m: Vec<u8> = Vec::new();
        m.extend_from_slice(r);
        m.push((i % 256) as u8);
        m.push((i / 256 % 256) as u8);
        m.push((i / 65536 % 256) as u8);
        m.push((i / 16777216) as u8);
        let h = H::hash256(&m);
        let j = h[0] as u32 + 256 * h[1] as u32 + 65536 * h[2] as u32 + 16777216 * h[3] as u32;
        if k.is_empty() {
            out.push(key_bs(&null_key()));
        } else {
            out.push(key_bs(&k[j as usize % k.len()]));
        }
        i += 1;
    }
    out
}

/// $n = \lceil 2\mathsf{E} / |\gamma'_P| \rceil$ (0 for an empty $\gamma'_P$, as natural division gives),
/// computed as $(2\mathsf{E} - 1) / |\gamma'_P| + 1$ so that it cannot overflow.
pub fn max_attempts(epoch_len: u32, pending_len: usize) -> u64 {
    if pending_len == 0 || epoch_len == 0 {
        0
    } else {
        (2 * epoch_len as u64 - 1) / pending_len as u64 + 1
    }
}

/// Some entry index is not below `n`.
fn bad_attempt(ts: &[TicketProof], n: u64) -> bool {
    let mut i = 0;
    while i < ts.len() {
        if ts[i].attempt as u64 >= n {
            return true;
        }
        i += 1;
    }
    false
}

/// Some ring proof does not verify.
fn bad_proof<R: BsRing>(ring: &R, ts: &[TicketProof], root: &[u8], eta2: &Hash) -> bool {
    let mut i = 0;
    while i < ts.len() {
        if !ring.ring_verify(
            root,
            &ticket_context(eta2, ts[i].attempt),
            &[],
            &ts[i].proof,
        ) {
            return true;
        }
        i += 1;
    }
    false
}

/// $\mathbf{n}$: each proof's output and entry index.
fn new_tickets<R: BsRing>(ring: &R, ts: &[TicketProof]) -> Vec<Ticket> {
    let mut out: Vec<Ticket> = Vec::new();
    let mut i = 0;
    while i < ts.len() {
        out.push(Ticket {
            id: ring.ring_output(&ts[i].proof),
            attempt: ts[i].attempt,
        });
        i += 1;
    }
    out
}

/// The epoch marker's keys: each validator's Bandersnatch and Ed25519 keys.
fn epoch_keys(k: &[ValidatorKey]) -> Vec<ValidatorKeys> {
    let mut out: Vec<ValidatorKeys> = Vec::new();
    let mut i = 0;
    while i < k.len() {
        out.push(ValidatorKeys {
            bandersnatch: key_bs(&k[i]),
            ed25519: key_ed(&k[i]),
        });
        i += 1;
    }
    out
}

/// $\mathcal{H}(a \frown b)$.
fn hash2<H: Blake2b256>(a: &Hash, b: &Hash) -> Hash {
    H::hash256(&concat(a, b))
}

/// The Safrole transition (jam-lean `safrole`). The ring instance `ring` holds whatever its
/// primitives need (e.g. the parsed SRS).
pub fn safrole<H: Blake2b256, V: BsVrf, R: BsRing>(
    ring: &R,
    params: &Params,
    s: SafroleState,
    i: &SafroleInput,
) -> Result<(SafroleState, SafroleOutput), SafroleError> {
    let ep = params.epoch_len;
    let y = params.tail_start;
    if i.slot <= s.tau {
        return Err(SafroleError::BadSlot);
    }
    let e = div0(s.tau, ep);
    let m = mod0(s.tau, ep);
    let e2 = div0(i.slot, ep);
    let m2 = mod0(i.slot, ep);
    let change = e2 > e;
    let SafroleState {
        tau: _,
        eta,
        prev,
        active,
        pending,
        staging,
        accumulator,
        seal_keys,
        ring_root,
    } = s;
    let (pending2, active2, prev2, ring_root2) = if change {
        let p = offenders_filter(&i.offenders, &staging);
        let root = ring.ring_root(&bs_keys(&p));
        (p, pending, active, root)
    } else {
        (pending, active, prev, ring_root)
    };
    let eta0 = hash2::<H>(&eta[0], &i.entropy);
    let (eta1, eta2, eta3) = if change {
        (eta[0], eta[1], eta[2])
    } else {
        (eta[1], eta[2], eta[3])
    };
    let limit = if m2 < y {
        params.max_block_tickets as usize
    } else {
        0
    };
    if i.tickets.len() > limit {
        return Err(SafroleError::UnexpectedTicket);
    }
    let n = max_attempts(ep, pending2.len());
    if bad_attempt(&i.tickets, n) {
        return Err(SafroleError::BadTicketAttempt);
    }
    if bad_proof(ring, &i.tickets, &ring_root2, &eta2) {
        return Err(SafroleError::BadTicketProof);
    }
    let new = new_tickets(ring, &i.tickets);
    if !strictly_ordered(&new) {
        return Err(SafroleError::BadTicketOrder);
    }
    if any_duplicate(&new, &accumulator) {
        return Err(SafroleError::DuplicateTicket);
    }
    let empty: Vec<Ticket> = Vec::new();
    let base: &[Ticket] = if change { &empty } else { &accumulator };
    let acc2 = accumulate(&new, base, ep as usize);
    if !all_kept(&new, &acc2) {
        return Err(SafroleError::UselessTicket);
    }
    let full = accumulator.len() == ep as usize;
    let seal_keys2 = if e2 as u64 == e as u64 + 1 && m >= y && full {
        SealKeys::Tickets(outside_in(&accumulator))
    } else if e2 == e {
        seal_keys
    } else {
        SealKeys::Keys(fallback_keys::<H>(ep, &eta2, &active2))
    };
    let epoch_mark = if change {
        Some(EpochMark {
            entropy: eta[0],
            tickets_entropy: eta[1],
            validators: epoch_keys(&pending2),
        })
    } else {
        None
    };
    let tickets_mark = if e2 == e && m < y && y <= m2 && full {
        Some(outside_in(&accumulator))
    } else {
        None
    };
    Ok((
        SafroleState {
            tau: i.slot,
            eta: [eta0, eta1, eta2, eta3],
            prev: prev2,
            active: active2,
            pending: pending2,
            staging,
            accumulator: acc2,
            seal_keys: seal_keys2,
            ring_root: ring_root2,
        },
        SafroleOutput {
            epoch_mark,
            tickets_mark,
        },
    ))
}

/// The header's seal and entropy-source conditions (jam-lean `sealValid`), for the posterior
/// $\gamma'_S$ and $\eta'_3$, the author's Bandersnatch key, the header's timeslot, its unsigned
/// encoding, its seal and its VRF signature.
#[allow(clippy::too_many_arguments)]
pub fn seal_valid<V: BsVrf>(
    params: &Params,
    seal_keys: &SealKeys,
    eta3: &Hash,
    author: &Hash,
    slot: u32,
    unsigned: &[u8],
    seal_sig: &[u8; 96],
    vrf_sig: &[u8; 96],
) -> bool {
    let idx = mod0(slot, params.epoch_len) as usize;
    let seal_ok = match seal_keys {
        SealKeys::Tickets(t) => {
            if idx < t.len() {
                hash_eq(&t[idx].id, &V::bs_output(seal_sig))
                    && V::bs_verify(
                        author,
                        &ticket_context(eta3, t[idx].attempt),
                        unsigned,
                        seal_sig,
                    )
            } else {
                false
            }
        }
        SealKeys::Keys(k) => {
            idx < k.len()
                && hash_eq(&k[idx], author)
                && V::bs_verify(author, &concat(&X_FALLBACK, eta3), unsigned, seal_sig)
        }
    };
    seal_ok
        && V::bs_verify(
            author,
            &concat(&X_ENTROPY, &V::bs_output(seal_sig)),
            &[],
            vrf_sig,
        )
}

pub mod instances;

#[cfg(test)]
mod tests;
