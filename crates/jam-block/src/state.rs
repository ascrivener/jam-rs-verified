//! The chain state $\sigma$ (GP v0.8.1 §4.2, eq. `statecomposition`), as jam-lean's `JAM.State`.
//!
//! One field per component of $\sigma$, each in the type of the component crate that transitions it.
//! The struct is flat: it does not embed `jam_safrole::SafroleState` or
//! `jam_accumulate::ctx::PartialState`, because both carry $\iota$ (and the partial state also carries
//! $\varphi$), so embedding them would store those components twice. Block import builds each
//! transition's input from these fields.
//!
//! Bridge: `Bridge.Block.stateOf` (field by field), injective under `Bridge.Block.StateInvR` (the
//! component types' own order invariants).

use jam_accumulate::accumulation::ReadyEntry;
use jam_account::Accounts;
use jam_codec::{AvailAssignment, Hash, HashSet, RecentBlock, Ticket, ValidatorKey};
use jam_collections::SortedMap;
use jam_disputes::DisputesState;
use jam_history::Mmr;
use jam_safrole::SealKeys;
use jam_statistics::{CoreRecord, ServiceRecord, ValidatorRecord};

/// $\sigma$, field by field in the order of jam-lean's `JAM.State`.
pub struct State {
    /// $\alpha$, the authorizer pools.
    pub auth_pools: Vec<Vec<Hash>>,
    /// $\varphi$, the authorizer queues.
    pub auth_queue: Vec<Vec<Hash>>,
    /// $\beta_H$, the recent blocks.
    pub recent_history: Vec<RecentBlock>,
    /// $\beta_B$, the accumulation-output belt.
    pub belt: Mmr,
    /// $\theta$, the most recent accumulation outputs.
    pub last_acc_out: Vec<(u32, Hash)>,
    /// $\gamma_P$, the pending validators.
    pub pending: Vec<ValidatorKey>,
    /// $\gamma_Z$, the ring root.
    pub ring_root: Vec<u8>,
    /// $\gamma_S$, the slot-sealer sequence.
    pub seal_keys: SealKeys,
    /// $\gamma_A$, the ticket accumulator.
    pub accumulator: Vec<Ticket>,
    /// $\delta$, the service accounts.
    pub accounts: Accounts,
    /// $\eta$, the entropy accumulator and its three predecessors.
    pub eta: [Hash; 4],
    /// $\iota$, the staging validators.
    pub staging: Vec<ValidatorKey>,
    /// $\kappa$, the active validators.
    pub active: Vec<ValidatorKey>,
    /// $\lambda$, the previous epoch's validators.
    pub prev: Vec<ValidatorKey>,
    /// $\rho$, the availability assignments.
    pub avail: Vec<Option<AvailAssignment>>,
    /// $\tau$, the most recent block's timeslot.
    pub tau: u32,
    /// $\chi_m$, the manager service.
    pub manager: u32,
    /// $\chi_\mathbf{a}$, the assigner of each core.
    pub assigners: Vec<u32>,
    /// $\chi_v$, the delegator service.
    pub delegator: u32,
    /// $\chi_r$, the registrar service.
    pub registrar: u32,
    /// $\chi_\mathbf{z}$, the always-accumulate services and their gas.
    pub always_acc: SortedMap<u32, u64>,
    /// $\psi$, the disputes state.
    pub disputes: DisputesState,
    /// $\pi_V$, this epoch's validator statistics.
    pub val_stats: Vec<ValidatorRecord>,
    /// $\pi_L$, the previous epoch's validator statistics.
    pub val_stats_last: Vec<ValidatorRecord>,
    /// $\pi_C$, the core statistics.
    pub core_stats: Vec<CoreRecord>,
    /// $\pi_S$, the service statistics.
    pub service_stats: SortedMap<u32, ServiceRecord>,
    /// $\omega$, the accumulation ready queue.
    pub ready: Vec<Vec<ReadyEntry>>,
    /// $\xi$, the accumulated package hashes of the last $\mathsf{E}$ blocks.
    pub accumulated: Vec<HashSet>,
}
