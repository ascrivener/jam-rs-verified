//! The accumulation context (GP v0.8.1 eq. `partialstate`, eq. `implications`), field by field as
//! jam-lean's `JAM.PartialState`, `JAM.Implications` and `JAM.AccCtx`.
//!
//! Cloning is needed for `checkpoint` ($y' \equiv x$), which copies the whole regular dimension into
//! the exceptional one.

use jam_account::Accounts;
use jam_collections::{SortedMap, SortedSet};
use jam_work::DeferredTransfer;

/// The partial state $\mathbb{S}$ (GP eq. `partialstate`): accounts $\mathbf{d}$, staging keys
/// $\mathbf{i}$, authorizer queue $\mathbf{q}$, manager $m$, assigners $\mathbf{a}$, delegator $v$,
/// registrar $r$ and always-accumulate services $\mathbf{z}$.
pub struct PartialState {
    pub accounts: Accounts,
    pub staging: Vec<[u8; 336]>,
    pub auth_queue: Vec<Vec<[u8; 32]>>,
    pub manager: u32,
    pub assigners: Vec<u32>,
    pub delegator: u32,
    pub registrar: u32,
    pub always_acc: SortedMap<u32, u64>,
}

/// A provision $(s, \mathbf{b})$ (GP eq. `implications`).
pub struct Provision {
    pub service: u32,
    pub blob: Vec<u8>,
}

/// The implications $\mathbb{L}$ (GP eq. `implications`): service $s$, state $\mathbf{e}$, next free id
/// $i$, transfers $\mathbf{t}$, yield $y$, provisions $\mathbf{p}$ (strictly ascending, ordered by
/// service and then lexicographically by blob) and the modified services $\mathbf{w}$.
pub struct Implications {
    pub id: u32,
    pub state: PartialState,
    pub next_free: u32,
    pub xfers: Vec<DeferredTransfer>,
    pub yield_: Option<[u8; 32]>,
    pub provisions: Vec<Provision>,
    pub modified: SortedSet<u32>,
}

/// The accumulation context $(x, y) \in \mathbb{L}^2$: the regular and exceptional dimensions.
pub struct AccCtx {
    pub x: Implications,
    pub y: Implications,
}

/// Cloning a partial state clones each field.
impl Clone for PartialState {
    fn clone(&self) -> PartialState {
        PartialState {
            accounts: self.accounts.clone(),
            staging: self.staging.clone(),
            auth_queue: self.auth_queue.clone(),
            manager: self.manager,
            assigners: self.assigners.clone(),
            delegator: self.delegator,
            registrar: self.registrar,
            always_acc: self.always_acc.clone(),
        }
    }
}

impl Clone for Provision {
    fn clone(&self) -> Provision {
        Provision { service: self.service, blob: self.blob.clone() }
    }
}

impl Clone for Implications {
    fn clone(&self) -> Implications {
        Implications {
            id: self.id,
            state: self.state.clone(),
            next_free: self.next_free,
            xfers: self.xfers.clone(),
            yield_: self.yield_,
            provisions: self.provisions.clone(),
            modified: self.modified.clone(),
        }
    }
}
