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
use jam_assurances::{AssurancesError, AssurancesInput};
use jam_account::Accounts;
use jam_accumulate::accumulation::ReadyEntry;
use jam_codec::{Assurance, AvailAssignment, Block, Disputes, Extrinsic, Guarantee, Hash, HashSet, Header, Preimage, RecentBlock, TicketProof, ValidatorKey};
use jam_collections::SortedMap;
use jam_disputes::{DisputesOutput, DisputesState};
use jam_history::Mmr;
use jam_reports::ReportsOutput;
use jam_statistics::ValidatorRecord;
use jam_collections::SortedSet;
use jam_disputes::DisputesError;
use jam_hash::{Blake2b256, Keccak256};
use jam_history::{AccOutput, HistoryInput, Reported};
use jam_preimages::PreimageError;
use jam_pvm::mem::Mem;
use jam_reports::{ReportsError, ReportsInput};
use jam_statistics::hash_eq;
use jam_safrole::{BsRing, BsVrf, SafroleError, SafroleInput, SafroleState};
use jam_work::Params;

use crate::anchor::{ancestry, Ancestry};
use crate::encode::header_hash;
use crate::state::State;
use crate::{HeaderCheck, ImportTrace};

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

/// The $\mathbf{E}_G$ and $\mathbf{E}_A$ data the stages after the guarantees transition read, taken
/// before $\mathbf{E}_G$ moves into it.
pub struct Inputs {
    /// $(p, e)$ for each guarantee's report: package hash and segment root.
    pub reported: Vec<Reported>,
    /// $(c, a)$ for each guarantee's report: core and authorizer hash.
    pub used: Vec<jam_authorization::UsedAuth>,
    /// Each guarantee's report.
    pub incoming: Vec<jam_codec::WorkReport>,
    /// Each assurance's validator index.
    pub assurers: Vec<u16>,
    /// Each assurance's bitfield.
    pub bitfields: Vec<Vec<bool>>,
}

fn collect_guarantees(xs: &[Guarantee], inp: &mut Inputs) {
    let mut i = 0;
    while i < xs.len() {
        let r = &xs[i].report;
        inp.reported.push(Reported { package: r.spec.package_hash, segment_root: r.spec.segment_root });
        inp.used.push(jam_authorization::UsedAuth { core: r.core, authorizer: r.authorizer_hash });
        inp.incoming.push(jam_accumulate::queue::clone_report(r));
        i += 1;
    }
}

fn collect_assurances(xs: &[Assurance], inp: &mut Inputs) {
    let mut i = 0;
    while i < xs.len() {
        inp.assurers.push(xs[i].assurer);
        inp.bitfields.push(xs[i].bitfield.clone());
        i += 1;
    }
}

/// [`Inputs`] read from the extrinsic.
pub fn collect_inputs(x: &Extrinsic) -> Inputs {
    let mut inp = Inputs {
        reported: Vec::new(),
        used: Vec::new(),
        incoming: Vec::new(),
        assurers: Vec::new(),
        bitfields: Vec::new(),
    };
    collect_guarantees(&x.guarantees, &mut inp);
    collect_assurances(&x.assurances, &mut inp);
    inp
}

/// Stage 1 (jam-lean `headerStage`): $\mathbf{H}_P$, $\mathbf{H}_R$, $\mathbf{H}_X$.
pub fn header_stage<H: Blake2b256>(ancestors: &[Header], root: &Hash, xh: &Hash, h: &Header) -> Result<(), BlockError> {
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
    Ok(())
}

/// Stage 2 (jam-lean `disputesStage`): §10, then $\mathbf{H}_O$. `active_ed` and `prev_ed` are
/// $(\kappa_v)_e$ and $(\lambda_v)_e$.
pub fn disputes_stage<H: Blake2b256, E: jam_ed25519::EdVerify>(
    params: &Params,
    tau: u32,
    active_ed: &[Hash],
    prev_ed: &[Hash],
    psi: &DisputesState,
    rho: Vec<Option<AvailAssignment>>,
    x: &Disputes,
    h: &Header,
) -> Result<DisputesOutput, BlockError> {
    let d_out = match jam_disputes::disputes_transition::<H, E>(params.epoch_len, tau, active_ed, prev_ed, psi, rho, x) {
        Ok(o) => o,
        Err(e) => return Err(BlockError::Disputes(e)),
    };
    if !hashes_eq(&h.offenders_mark, &d_out.offenders_mark) {
        return Err(BlockError::Header(HeaderCheck::OffendersMark));
    }
    Ok(d_out)
}

/// Safrole's parameters, read from the protocol parameters.
pub fn safrole_params(params: &Params) -> jam_safrole::Params {
    jam_safrole::Params {
        epoch_len: params.epoch_len,
        tail_start: params.epoch_tail_start,
        max_block_tickets: params.max_block_tickets,
    }
}

/// Stage 3 (jam-lean `safroleStage`): §6 with $\mathcal{Y}(\mathbf{H}_V)$ as the entropy
/// contribution, then $\mathbf{H}_E$ and $\mathbf{H}_W$. `offenders` is $\psi'_O$.
pub fn safrole_stage<H: Blake2b256, V: BsVrf, R: BsRing>(
    ring: &R,
    params: &Params,
    s: SafroleState,
    h: &Header,
    tickets: Vec<TicketProof>,
    offenders: &[Hash],
) -> Result<SafroleState, BlockError> {
    let s_in = SafroleInput { slot: h.slot, entropy: V::bs_output(&h.vrf_sig), tickets, offenders: copy_hashes(offenders) };
    let (saf, s_out) = match jam_safrole::safrole::<H, V, R>(ring, &safrole_params(params), s, &s_in) {
        Ok(r) => r,
        Err(e) => return Err(BlockError::Safrole(e)),
    };
    if !epoch_mark_eq(&h.epoch_mark, &s_out.epoch_mark) {
        return Err(BlockError::Header(HeaderCheck::EpochMark));
    }
    if !tickets_mark_eq(&h.winners_mark, &s_out.tickets_mark) {
        return Err(BlockError::Header(HeaderCheck::WinnersMark));
    }
    Ok(saf)
}

/// Stage 4 (jam-lean `sealStage`): $\mathbf{H}_I$ and the seal (§5, §6.4).
pub fn seal_stage<V: BsVrf>(params: &Params, saf: &SafroleState, h: &Header) -> Result<(), BlockError> {
    if (h.author_index as usize) >= saf.active.len() {
        return Err(BlockError::Header(HeaderCheck::AuthorIndex));
    }
    let author = jam_safrole::key_bs(&saf.active[h.author_index as usize]);
    let mut unsigned: Vec<u8> = Vec::new();
    h.encode_unsigned(&mut unsigned);
    if !jam_safrole::seal_valid::<V>(
        &safrole_params(params),
        &saf.seal_keys,
        &saf.eta[3],
        &author,
        h.slot,
        &unsigned,
        &h.seal_sig,
        &h.vrf_sig,
    ) {
        return Err(BlockError::Header(HeaderCheck::Seal));
    }
    Ok(())
}

/// Stage 5 (jam-lean `assurancesStage`): §11.2. `active_ed` is $(\kappa_v)_e$ and `rho` is
/// $\rho^\dagger$.
pub fn assurances_stage<H: Blake2b256, E: jam_ed25519::EdVerify>(
    params: &Params,
    active_ed: Vec<Hash>,
    saf: &SafroleState,
    rho: Vec<Option<AvailAssignment>>,
    xs: &[Assurance],
    h: &Header,
) -> Result<(Vec<jam_codec::WorkReport>, Vec<Option<AvailAssignment>>), BlockError> {
    let a_in = AssurancesInput { slot: h.slot, parent: h.parent, active_ed, post_active_count: saf.active.len() as u32 };
    match jam_assurances::assurances::<H, E>(params.assurance_timeout, &a_in, rho, xs) {
        Ok(r) => Ok(r),
        Err(e) => Err(BlockError::Assurances(e)),
    }
}

/// Stage 6 (jam-lean `guaranteesStage`): §11.3–§11.5, with $\mathbf{A}$ built from `ancestors`
/// and the block's header. `psi` is $\psi'$, `recent_dagger` is $\beta_H^\dagger$, `known` the known
/// packages and `rho` is $\rho^\ddagger$.
pub fn guarantees_stage<H: Blake2b256, E: jam_ed25519::EdVerify>(
    params: &Params,
    ancestors: &[Header],
    h: &Header,
    saf: &SafroleState,
    psi: &DisputesState,
    recent_dagger: &[RecentBlock],
    auth_pools: &Vec<Vec<Hash>>,
    accounts: &Accounts,
    known: SortedSet<Hash>,
    rho: Vec<Option<AvailAssignment>>,
    xs: Vec<Guarantee>,
) -> Result<ReportsOutput, BlockError> {
    let r_in = ReportsInput {
        slot: h.slot,
        active_ed: eds(&saf.active),
        previous_ed: eds(&saf.prev),
        entropy2: saf.eta[2],
        entropy3: saf.eta[3],
        offenders: psi.offenders.clone(),
        recent: clone_recents(recent_dagger),
        auth_pools: auth_pools.clone(),
        known,
    };
    let anc = ancestry::<H>(ancestors, h);
    match jam_reports::guarantees::<H, E, Ancestry>(params, &anc, &r_in, accounts, rho, xs) {
        Ok(o) => Ok(o),
        Err(e) => Err(BlockError::Reports(e)),
    }
}

/// The fields of σ the stages after the guarantees transition read.
pub struct Kept {
    pub tau: u32,
    pub auth_pools: Vec<Vec<Hash>>,
    pub auth_queue: Vec<Vec<Hash>>,
    pub belt: Mmr,
    pub accounts: Accounts,
    pub staging: Vec<ValidatorKey>,
    pub manager: u32,
    pub assigners: Vec<u32>,
    pub delegator: u32,
    pub registrar: u32,
    pub always_acc: SortedMap<u32, u64>,
    pub val_stats: Vec<ValidatorRecord>,
    pub val_stats_last: Vec<ValidatorRecord>,
    pub ready: Vec<Vec<ReadyEntry>>,
    pub accumulated: Vec<HashSet>,
}

/// The outputs of the stages up to and including the guarantees transition (jam-lean
/// `Spec.BlockImport.Pre`).
pub struct Pre {
    pub recent_dagger: Vec<RecentBlock>,
    pub psi: DisputesState,
    pub saf: SafroleState,
    pub avail: Vec<jam_codec::WorkReport>,
    pub g_out: ReportsOutput,
}

fn acc_outputs(o: &[(u32, Hash)]) -> Vec<AccOutput> {
    let mut outs: Vec<AccOutput> = Vec::new();
    let mut i = 0;
    while i < o.len() {
        outs.push(AccOutput { service: o[i].0, hash: o[i].1 });
        i += 1;
    }
    outs
}

fn acc_stats(a: &[(u32, jam_accumulate::accumulation::AccStat)]) -> Vec<jam_work::AccStat> {
    let mut stats: Vec<jam_work::AccStat> = Vec::new();
    let mut i = 0;
    while i < a.len() {
        let (sv, x) = &a[i];
        stats.push(jam_work::AccStat { service: *sv, count: x.digests, transfers: x.transfers, gas: x.gas });
        i += 1;
    }
    stats
}

/// The stages after the guarantees transition (jam-lean `Spec.BlockImport.afterGuarantees`):
/// §12 accumulation, §7 recent history, §12.4 preimages, §8 authorizations, §13 statistics, and σ′.
pub fn after_guarantees<H: Blake2b256, K: Keccak256, I: Invoke<M>, M: Mem>(
    params: &Params,
    inv: &mut I,
    k: Kept,
    pre: Pre,
    h: &Header,
    preimages: &[Preimage],
    ticket_count: u64,
    inp: Inputs,
) -> Result<(State, ImportTrace), BlockError> {
    let slot = h.slot;
    let saf = pre.saf;
    let avail = pre.avail;
    // §12: accumulation of R.
    let acc_pre = AccState {
        slot: k.tau,
        entropy: saf.eta[0],
        ready: k.ready,
        accumulated: k.accumulated,
        pstate: PartialState {
            accounts: k.accounts.clone(),
            staging: k.staging,
            auth_queue: k.auth_queue,
            manager: k.manager,
            assigners: k.assigners,
            delegator: k.delegator,
            registrar: k.registrar,
            always_acc: k.always_acc,
        },
    };
    let acc = match jam_accumulate::stf::accumulate::<I, M, H>(inv, params, acc_pre, slot, &avail) {
        Ok(a) => a,
        Err(e) => return Err(BlockError::Accumulation(e)),
    };
    // §7: recent history.
    let acc_root = jam_history::acc_out_root::<K>(&acc_outputs(&acc.outputs));
    let h_in = HistoryInput {
        header_hash: header_hash::<H>(h),
        parent_state_root: h.prior_state_root,
        acc_root,
        slot,
        reported: inp.reported,
    };
    let (recent_history, belt) =
        jam_history::recent_history_of::<K>(params.recent_history_len as usize, pre.recent_dagger, k.belt, &h_in);
    // §12.4: preimages.
    let ps = acc.state.pstate;
    let accounts = match jam_preimages::preimages::<H>(&k.accounts, ps.accounts, preimages, slot) {
        Ok(a) => a,
        Err(e) => return Err(BlockError::Preimages(e)),
    };
    // §8: authorizations.
    let auth_pools = jam_authorization::authorizations(
        params.core_count as usize,
        params.auth_pool_size as usize,
        &k.auth_pools,
        &ps.auth_queue,
        slot,
        &inp.used,
    );
    // §13: statistics.
    let reporters = match jam_codec::HashSet::from_sorted(copy_hashes(pre.g_out.reporters.as_slice())) {
        Some(r) => r,
        None => return Err(BlockError::Internal),
    };
    let stats = acc_stats(&acc.stats);
    let (val_stats, val_stats_last) = match jam_statistics::validator_stats(
        params.epoch_len,
        &k.val_stats,
        &k.val_stats_last,
        k.tau,
        slot,
        &inp.assurers,
        h.author_index,
        ticket_count,
        preimages,
        &eds(&saf.active),
        &reporters,
    ) {
        Some(v) => v,
        None => return Err(BlockError::Internal),
    };
    let core_stats = match jam_statistics::core_stats(params.core_count as usize, &inp.incoming, &avail, &inp.bitfields) {
        Some(c) => c,
        None => return Err(BlockError::Internal),
    };
    let service_stats = match jam_statistics::service_stats(&inp.incoming, preimages, &stats) {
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
        avail: pre.g_out.assignments,
        tau: slot,
        manager: ps.manager,
        assigners: ps.assigners,
        delegator: ps.delegator,
        registrar: ps.registrar,
        always_acc: ps.always_acc,
        disputes: pre.psi,
        val_stats,
        val_stats_last,
        core_stats,
        service_stats,
        ready: acc.state.ready,
        accumulated: acc.state.accumulated,
    };
    Ok((s2, ImportTrace { available: avail, acc_root }))
}

/// $\Upsilon(\sigma, B)$ (jam-lean `importBlockWith`): the stages in sequence.
pub fn import_block_with<
    H: Blake2b256,
    K: Keccak256,
    E: jam_ed25519::EdVerify,
    V: BsVrf,
    R: BsRing,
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
    let inp = collect_inputs(&x);
    let ticket_count = x.tickets.len() as u64;
    match header_stage::<H>(ancestors, root, xh, h) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let known = known_packages(&s);
    let active_ed = eds(&s.active);
    let prev_ed = eds(&s.prev);
    let recent_dagger = jam_history::with_parent_root(clone_recents(&s.recent_history), h.prior_state_root);
    let d_out = match disputes_stage::<H, E>(params, s.tau, &active_ed, &prev_ed, &s.disputes, s.avail, &x.disputes, h) {
        Ok(o) => o,
        Err(e) => return Err(e),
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
    let saf = match safrole_stage::<H, V, R>(ring, params, s_state, h, x.tickets, d_out.state.offenders.as_slice()) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    match seal_stage::<V>(params, &saf, h) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let (avail, rho_dd) = match assurances_stage::<H, E>(params, active_ed, &saf, d_out.assignments, &x.assurances, h) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let g_out = match guarantees_stage::<H, E>(
        params,
        ancestors,
        h,
        &saf,
        &d_out.state,
        &recent_dagger,
        &s.auth_pools,
        &s.accounts,
        known,
        rho_dd,
        x.guarantees,
    ) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let k = Kept {
        tau: s.tau,
        auth_pools: s.auth_pools,
        auth_queue: s.auth_queue,
        belt: s.belt,
        accounts: s.accounts,
        staging: s.staging,
        manager: s.manager,
        assigners: s.assigners,
        delegator: s.delegator,
        registrar: s.registrar,
        always_acc: s.always_acc,
        val_stats: s.val_stats,
        val_stats_last: s.val_stats_last,
        ready: s.ready,
        accumulated: s.accumulated,
    };
    let pre = Pre { recent_dagger, psi: d_out.state, saf, avail, g_out };
    after_guarantees::<H, K, I, M>(params, inv, k, pre, h, &x.preimages, ticket_count, inp)
}

/// $\Upsilon(\sigma, B)$ with every cryptographic primitive the proved one: [`import_block_with`]
/// over Blake2b-256, Keccak-256, Ed25519 (ZIP 215) and the Bandersnatch Thin and ring VRFs, the
/// ring over the parsed SRS `srs` and the domain $3C$ fixes. It computes the inputs
/// [`import_block_with`] takes as arguments: $\mathcal{M}_\sigma(\sigma)$ of the pre-state
/// ([`crate::serialize::state_root`]) and $\mathbf{H}_X$'s value ([`crate::encode::extrinsic_hash`]).
/// $\Psi_M$ (`inv`, over memory `M`) stays a parameter.
pub fn import_block<I: Invoke<M>, M: Mem>(
    params: &Params,
    srs: jam_ring::srs::Srs,
    h: jam_hash::sha512::Sha512Impl,
    k: jam_hash::shake::Shake,
    inv: &mut I,
    ancestors: &[Header],
    s: State,
    b: Block,
) -> Result<(State, ImportTrace), BlockError> {
    let root = crate::serialize::state_root::<jam_hash::blake2b::Blake2b>(&s);
    let xh = crate::encode::extrinsic_hash::<jam_hash::blake2b::Blake2b>(&b.extrinsic);
    let dom = jam_ring::root::domain_size(3 * (params.core_count as usize));
    let ring = jam_safrole::instances::Ring { srs, dom, h, k };
    import_block_with::<
        jam_hash::blake2b::Blake2b,
        jam_hash::keccak::Keccak,
        jam_ed25519::Zip215<jam_hash::sha512::Sha512Impl>,
        jam_safrole::instances::Vrf<jam_hash::sha512::Sha512Impl>,
        jam_safrole::instances::Ring<jam_hash::sha512::Sha512Impl, jam_hash::shake::Shake>,
        I,
        M,
    >(params, &ring, inv, ancestors, &root, &xh, s, b)
}
