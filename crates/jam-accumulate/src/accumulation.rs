//! The accumulation STF's state and result types (GP v0.8.1 §12), as jam-lean's `JAM/Accumulation.lean`
//! defines them. The functions come later; these types let block import (`jam-block`) build its
//! state now. Bridges: `lean/Bridge/JamAccumulation.lean`.

use jam_codec::{HashSet, WorkReport};

use crate::ctx::PartialState;

/// A ready-queue entry $(r, d)$: a report and the package hashes it still waits for (jam-lean
/// `ReadyEntry := WorkReport × OctetSet`).
pub struct ReadyEntry {
    pub report: WorkReport,
    pub deps: HashSet,
}

/// The parts of state accumulation reads and writes (jam-lean `AccState`): the prior timeslot
/// $\tau$, the entropy $\eta_0$, the ready queue $\omega$, the accumulated history $\xi$ and the partial state.
pub struct AccState {
    pub slot: u32,
    pub entropy: [u8; 32],
    pub ready: Vec<Vec<ReadyEntry>>,
    pub accumulated: Vec<HashSet>,
    pub pstate: PartialState,
}

/// One service's accumulation statistics $(N, T, G)$ (jam-lean `AccStat`): reports' digests accumulated,
/// transfers received, gas used.
pub struct AccStat {
    pub digests: u32,
    pub transfers: u64,
    pub gas: u64,
}

/// The accumulation STF's result (jam-lean `AccResult`): the posterior state, the statistics by
/// service, and the outputs $\theta'$ (service, hash), strictly ascending.
pub struct AccResult {
    pub state: AccState,
    pub stats: Vec<(u32, AccStat)>,
    pub outputs: Vec<(u32, [u8; 32])>,
}

/// Why accumulation makes the block invalid (jam-lean `AccumulationError`).
pub enum AccumulationError {
    /// Two services created an account with the same new index in one round of $\Delta_*$.
    NewServiceConflict(u32),
    /// $\Delta_+$ did not finish within the model's bound on its rounds (jam-lean note A47).
    FuelExhausted,
}
