//! $\Upsilon(\sigma, B)$: block import, as jam-lean's `JAM.importBlockWith` (GP v0.8.1 §4–§13), step
//! for step in jam-lean's order. Each transition is the component crate's proved function; this
//! module only builds their inputs from σ, the block and the earlier transitions' outputs, and
//! assembles σ′.
//!
//! [`import_block_with`] takes $\mathcal{M}_\sigma(\sigma)$ and $\mathbf{H}_X$'s value
//! $\mathcal{H}(\mathcal{E}(\mathcal{H}^\#(\mathbf{a})))$ as arguments (`root`, `xh`); its theorem
//! assumes they are jam-lean's, and a wrapper computing both discharges that.

use jam_accumulate::accumulation::{AccState, AccumulationError};
use jam_accumulate::ctx::PartialState;
use jam_accumulate::invoke::Invoke;
use jam_account::Hasher;
use jam_assurances::{AssurancesError, AssurancesInput};
use jam_codec::{Assurance, Disputes, Guarantee, Hash, Header, Preimage, TicketProof};
use jam_collections::SortedSet;
use jam_disputes::DisputesError;
use jam_hash::{Blake2b256, Keccak256};
use jam_history::{AccOutput, HistoryInput, Reported};
use jam_preimages::PreimageError;
use jam_pvm::mem::Mem;
use jam_reports::{LookupAnchor, ReportsError, ReportsInput};
use jam_safrole::{BsRing, BsVrf, SafroleError, SafroleInput, SafroleState};
use jam_work::Params;

use crate::encode::header_hash;
use crate::state::State;
use crate::{HeaderCheck, ImportTrace};

/// $\mathbf{E}$, the extrinsic (jam-lean `Extrinsic`).
pub struct Extrinsic {
    /// $\mathbf{E}_T$.
    pub tickets: Vec<TicketProof>,
    /// $\mathbf{E}_D$.
    pub disputes: Disputes,
    /// $\mathbf{E}_P$.
    pub preimages: Vec<Preimage>,
    /// $\mathbf{E}_A$.
    pub assurances: Vec<Assurance>,
    /// $\mathbf{E}_G$.
    pub guarantees: Vec<Guarantee>,
}

/// $B = (\mathbf{H}, \mathbf{E})$ (jam-lean `Block`).
pub struct Block {
    pub header: Header,
    pub extrinsic: Extrinsic,
}

/// Why a block is invalid (jam-lean `BlockError`), plus `Internal`: a statistics counter left its
/// Rust width, or a set built from an ascending set was not ascending. The theorem shows `Internal`
/// is never returned under its hypotheses.
pub enum BlockError {
    Header(HeaderCheck),
    Disputes(DisputesError),
    Safrole(SafroleError),
    Assurances(AssurancesError),
    Reports(ReportsError),
    Preimages(PreimageError),
    Accumulation(AccumulationError),
    Internal,
}

/// A copy of a recent-block entry.
fn clone_recent(b: &jam_codec::RecentBlock) -> jam_codec::RecentBlock {
    jam_codec::RecentBlock {
        header_hash: b.header_hash,
        state_root: b.state_root,
        acc_root: b.acc_root,
        slot: b.slot,
        reported: b.reported.clone(),
    }
}

fn clone_recents(h: &[jam_codec::RecentBlock]) -> Vec<jam_codec::RecentBlock> {
    let mut out: Vec<jam_codec::RecentBlock> = Vec::new();
    let mut i = 0;
    while i < h.len() {
        out.push(clone_recent(&h[i]));
        i += 1;
    }
    out
}

fn copy_hashes(h: &[Hash]) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i = 0;
    while i < h.len() {
        out.push(h[i]);
        i += 1;
    }
    out
}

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

fn hashes_eq(a: &[Hash], b: &[Hash]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !hash_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// jam-lean's $\mathbf{H}_E$ comparison: both absent, or both present with equal entropies and
/// validator keys.
fn epoch_mark_eq(a: &Option<jam_codec::EpochMark>, b: &Option<jam_codec::EpochMark>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            if !hash_eq(&x.entropy, &y.entropy) || !hash_eq(&x.tickets_entropy, &y.tickets_entropy) {
                return false;
            }
            if x.validators.len() != y.validators.len() {
                return false;
            }
            let mut i = 0;
            while i < x.validators.len() {
                if !hash_eq(&x.validators[i].bandersnatch, &y.validators[i].bandersnatch)
                    || !hash_eq(&x.validators[i].ed25519, &y.validators[i].ed25519)
                {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// jam-lean's $\mathbf{H}_W$ comparison: both absent, or both present with equal tickets.
fn tickets_mark_eq(a: &Option<Vec<jam_codec::Ticket>>, b: &Option<Vec<jam_codec::Ticket>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            if x.len() != y.len() {
                return false;
            }
            let mut i = 0;
            while i < x.len() {
                if !hash_eq(&x[i].id, &y[i].id) || x[i].attempt != y[i].attempt {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// $[k_e \mid k \leftarrow \mathbf{k}]$.
fn eds(k: &[jam_codec::ValidatorKey]) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i = 0;
    while i < k.len() {
        out.push(jam_safrole::key_ed(&k[i]));
        i += 1;
    }
    out
}

fn push_hashes(hs: &mut Vec<Hash>, a: &[Hash]) {
    let mut j = 0;
    while j < a.len() {
        hs.push(a[j]);
        j += 1;
    }
}

fn push_keys(hs: &mut Vec<Hash>, r: &[jam_collections::Entry<Hash, Hash>]) {
    let mut j = 0;
    while j < r.len() {
        hs.push(r[j].key);
        j += 1;
    }
}

fn push_ready(hs: &mut Vec<Hash>, q: &[jam_accumulate::accumulation::ReadyEntry]) {
    let mut j = 0;
    while j < q.len() {
        hs.push(q[j].report.spec.package_hash);
        j += 1;
    }
}

/// jam-lean's `knownPackages`: the package hashes of β_H's reported maps, ξ, ω's reports and ρ's
/// reports, as a set.
fn known_packages(s: &State) -> SortedSet<Hash> {
    let mut hs: Vec<Hash> = Vec::new();
    let mut i = 0;
    while i < s.recent_history.len() {
        push_keys(&mut hs, s.recent_history[i].reported.as_slice());
        i += 1;
    }
    i = 0;
    while i < s.accumulated.len() {
        push_hashes(&mut hs, s.accumulated[i].as_slice());
        i += 1;
    }
    i = 0;
    while i < s.ready.len() {
        push_ready(&mut hs, &s.ready[i]);
        i += 1;
    }
    i = 0;
    while i < s.avail.len() {
        if let Some(a) = &s.avail[i] {
            hs.push(a.guarantee.report.spec.package_hash);
        }
        i += 1;
    }
    SortedSet::from_vec(&hs)
}

/// $\Upsilon(\sigma, B)$ given $\mathcal{M}_\sigma(\sigma)$ (`root`) and the extrinsic hash (`xh`).
/// `ancestors` are the retained headers, oldest first, ending with the parent.
#[allow(clippy::too_many_arguments)]
pub fn import_block_with<
    H: Blake2b256 + Hasher,
    K: Keccak256,
    E: jam_ed25519::EdVerify,
    V: BsVrf,
    R: BsRing,
    A: LookupAnchor,
    I: Invoke<M>,
    M: Mem,
>(
    params: &Params,
    ring: &R,
    inv: &mut I,
    ancestors: &[Header],
    root: &Hash,
    xh: &Hash,
    s: State,
    b: Block,
) -> Result<(State, ImportTrace), BlockError> {
    let h = &b.header;
    let x = b.extrinsic;
    // What the later steps read from E_G and E_A, taken before E_G moves into the guarantees step.
    let mut reported: Vec<Reported> = Vec::new();
    let mut used: Vec<jam_authorization::UsedAuth> = Vec::new();
    let mut incoming: Vec<jam_codec::WorkReport> = Vec::new();
    let mut i = 0;
    while i < x.guarantees.len() {
        let r = &x.guarantees[i].report;
        reported.push(Reported { package: r.spec.package_hash, segment_root: r.spec.segment_root });
        used.push(jam_authorization::UsedAuth { core: r.core, authorizer: r.authorizer_hash });
        incoming.push(jam_accumulate::queue::clone_report(r));
        i += 1;
    }
    let mut assurers: Vec<u16> = Vec::new();
    let mut bitfields: Vec<Vec<bool>> = Vec::new();
    i = 0;
    while i < x.assurances.len() {
        assurers.push(x.assurances[i].assurer);
        bitfields.push(x.assurances[i].bitfield.clone());
        i += 1;
    }
    let ticket_count = x.tickets.len() as u64;
    // §5: the parent, the prior state root and the extrinsic hash.
    if !ancestors.is_empty() {
        let p = header_hash::<H>(&ancestors[ancestors.len() - 1]);
        if !hash_eq(&h.parent, &p) {
            return Err(BlockError::Header(HeaderCheck::Parent));
        }
    }
    if !hash_eq(&h.prior_state_root, root) {
        return Err(BlockError::Header(HeaderCheck::PriorStateRoot));
    }
    if !hash_eq(&h.extrinsic_hash, xh) {
        return Err(BlockError::Header(HeaderCheck::ExtrinsicHash));
    }
    let slot = h.slot;
    let known = known_packages(&s);
    let active_ed = eds(&s.active);
    let prev_ed = eds(&s.prev);
    // β_H^†.
    let recent_dagger = jam_history::with_parent_root(clone_recents(&s.recent_history), h.prior_state_root);
    // §10: ψ′ and ρ^†.
    let d_out = match jam_disputes::disputes_transition::<H, E>(
        params.epoch_len,
        s.tau,
        &active_ed,
        &prev_ed,
        &s.disputes,
        s.avail,
        &x.disputes,
    ) {
        Ok(o) => o,
        Err(e) => return Err(BlockError::Disputes(e)),
    };
    if !hashes_eq(&h.offenders_mark, &d_out.offenders_mark) {
        return Err(BlockError::Header(HeaderCheck::OffendersMark));
    }
    // §6: Safrole, with Y(H_V) as the entropy contribution.
    let s_params = jam_safrole::Params {
        epoch_len: params.epoch_len,
        tail_start: params.epoch_tail_start,
        max_block_tickets: params.max_block_tickets,
    };
    let s_in = SafroleInput {
        slot,
        entropy: V::bs_output(&h.vrf_sig),
        tickets: x.tickets,
        offenders: copy_hashes(d_out.state.offenders.as_slice()),
    };
    let s_state = SafroleState {
        tau: s.tau,
        eta: s.eta,
        prev: s.prev,
        active: s.active,
        pending: s.pending,
        staging: s.staging.clone(),
        accumulator: s.accumulator,
        seal_keys: s.seal_keys,
        ring_root: s.ring_root,
    };
    let (saf, s_out) = match jam_safrole::safrole::<H, V, R>(ring, &s_params, s_state, &s_in) {
        Ok(r) => r,
        Err(e) => return Err(BlockError::Safrole(e)),
    };
    if !epoch_mark_eq(&h.epoch_mark, &s_out.epoch_mark) {
        return Err(BlockError::Header(HeaderCheck::EpochMark));
    }
    if !tickets_mark_eq(&h.winners_mark, &s_out.tickets_mark) {
        return Err(BlockError::Header(HeaderCheck::WinnersMark));
    }
    // §5, §6.4: the author and the seal.
    if (h.author_index as usize) >= saf.active.len() {
        return Err(BlockError::Header(HeaderCheck::AuthorIndex));
    }
    let author = jam_safrole::key_bs(&saf.active[h.author_index as usize]);
    let mut unsigned: Vec<u8> = Vec::new();
    h.encode_unsigned(&mut unsigned);
    if !jam_safrole::seal_valid::<V>(
        &s_params,
        &saf.seal_keys,
        &saf.eta[3],
        &author,
        slot,
        &unsigned,
        &h.seal_sig,
        &h.vrf_sig,
    ) {
        return Err(BlockError::Header(HeaderCheck::Seal));
    }
    // §11.2: assurances.
    let a_in = AssurancesInput {
        slot,
        parent: h.parent,
        active_ed,
        post_active_count: saf.active.len() as u32,
    };
    let (avail, rho_dd) = match jam_assurances::assurances::<H, E>(
        params.assurance_timeout,
        &a_in,
        d_out.assignments,
        &x.assurances,
    ) {
        Ok(r) => r,
        Err(e) => return Err(BlockError::Assurances(e)),
    };
    // §11.3–§11.5: guarantees.
    let r_in = ReportsInput {
        slot,
        active_ed: eds(&saf.active),
        previous_ed: eds(&saf.prev),
        entropy2: saf.eta[2],
        entropy3: saf.eta[3],
        offenders: d_out.state.offenders.clone(),
        recent: clone_recents(&recent_dagger),
        auth_pools: s.auth_pools.clone(),
        known,
    };
    let g_out = match jam_reports::guarantees::<H, E, A>(params, &r_in, &s.accounts, rho_dd, x.guarantees) {
        Ok(o) => o,
        Err(e) => return Err(BlockError::Reports(e)),
    };
    // §12: accumulation of R.
    let acc_pre = AccState {
        slot: s.tau,
        entropy: saf.eta[0],
        ready: s.ready,
        accumulated: s.accumulated,
        pstate: PartialState {
            accounts: s.accounts.clone(),
            staging: s.staging,
            auth_queue: s.auth_queue,
            manager: s.manager,
            assigners: s.assigners,
            delegator: s.delegator,
            registrar: s.registrar,
            always_acc: s.always_acc,
        },
    };
    let acc = match jam_accumulate::stf::accumulate::<I, M, H>(inv, params, acc_pre, slot, &avail) {
        Ok(a) => a,
        Err(e) => return Err(BlockError::Accumulation(e)),
    };
    // §7: recent history.
    let mut outs: Vec<AccOutput> = Vec::new();
    i = 0;
    while i < acc.outputs.len() {
        outs.push(AccOutput { service: acc.outputs[i].0, hash: acc.outputs[i].1 });
        i += 1;
    }
    let acc_root = jam_history::acc_out_root::<K>(&outs);
    let h_in = HistoryInput {
        header_hash: header_hash::<H>(h),
        parent_state_root: h.prior_state_root,
        acc_root,
        slot,
        reported,
    };
    let (recent_history, belt) =
        jam_history::recent_history_of::<K>(params.recent_history_len as usize, recent_dagger, s.belt, &h_in);
    // §12.4: preimages.
    let ps = acc.state.pstate;
    let accounts = match jam_preimages::preimages::<H>(&s.accounts, ps.accounts, &x.preimages, slot) {
        Ok(a) => a,
        Err(e) => return Err(BlockError::Preimages(e)),
    };
    // §8: authorizations.
    let auth_pools = jam_authorization::authorizations(
        params.core_count as usize,
        params.auth_pool_size as usize,
        &s.auth_pools,
        &ps.auth_queue,
        slot,
        &used,
    );
    // §13: statistics.
    let reporters = match jam_codec::HashSet::from_sorted(copy_hashes(g_out.reporters.as_slice())) {
        Some(r) => r,
        None => return Err(BlockError::Internal),
    };
    let mut stats: Vec<jam_work::AccStat> = Vec::new();
    i = 0;
    while i < acc.stats.len() {
        let (sv, a) = &acc.stats[i];
        stats.push(jam_work::AccStat { service: *sv, count: a.digests, transfers: a.transfers, gas: a.gas });
        i += 1;
    }
    let (val_stats, val_stats_last) = match jam_statistics::validator_stats(
        params.epoch_len,
        &s.val_stats,
        &s.val_stats_last,
        s.tau,
        slot,
        &assurers,
        h.author_index,
        ticket_count,
        &x.preimages,
        &eds(&saf.active),
        &reporters,
    ) {
        Some(v) => v,
        None => return Err(BlockError::Internal),
    };
    let core_stats = match jam_statistics::core_stats(params.core_count as usize, &incoming, &avail, &bitfields) {
        Some(c) => c,
        None => return Err(BlockError::Internal),
    };
    let service_stats = match jam_statistics::service_stats(&incoming, &x.preimages, &stats) {
        Some(m) => m,
        None => return Err(BlockError::Internal),
    };
    let s2 = State {
        auth_pools,
        auth_queue: ps.auth_queue,
        recent_history,
        belt,
        last_acc_out: acc.outputs,
        pending: saf.pending,
        ring_root: saf.ring_root,
        seal_keys: saf.seal_keys,
        accumulator: saf.accumulator,
        accounts,
        eta: saf.eta,
        staging: ps.staging,
        active: saf.active,
        prev: saf.prev,
        avail: g_out.assignments,
        tau: slot,
        manager: ps.manager,
        assigners: ps.assigners,
        delegator: ps.delegator,
        registrar: ps.registrar,
        always_acc: ps.always_acc,
        disputes: d_out.state,
        val_stats,
        val_stats_last,
        core_stats,
        service_stats,
        ready: acc.state.ready,
        accumulated: acc.state.accumulated,
    };
    Ok((s2, ImportTrace { available: avail, acc_root }))
}
