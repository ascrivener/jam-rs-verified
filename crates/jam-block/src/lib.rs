//! Block import $\Upsilon(\sigma, B)$ (GP v0.8.1 §4, §5), as jam-lean's `JAM/BlockImport.lean`
//! defines it (`JAM.importBlockWith`). Cryptography is a parameter (a trait), as in jam-lean's
//! `JAM.Crypto`.
//!
//! Bridges: `lean/Bridge/JamBlock.lean`. Refinement proofs: `lean/Refines/JamBlock/`.
//!
//! This crate is being built in steps. So far it holds the types whose dependencies are on main:
//! the header check that failed ([`HeaderCheck`]) and the import trace ([`ImportTrace`]). The state
//! $\sigma$, the chain of retained headers and the import function follow as the component crates
//! land.

pub mod anchor;
pub mod import;
pub mod inv;
pub mod state;
pub mod serialize;

use jam_codec::{Hash, WorkReport};

/// Which header condition of §5 failed. jam-lean's `BlockError.header` carries a message; each
/// variant here stands for exactly one of jam-lean's messages (the bridge maps it to that literal).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HeaderCheck {
    /// $\mathbf{H}_P$ is not the parent header's hash.
    Parent,
    /// $\mathbf{H}_R \ne \mathcal{M}_\sigma(\sigma)$.
    PriorStateRoot,
    /// $\mathbf{H}_X$ does not commit to the extrinsic.
    ExtrinsicHash,
    /// $\mathbf{H}_O$ is not the offenders marker.
    OffendersMark,
    /// $\mathbf{H}_E$ is not the epoch marker.
    EpochMark,
    /// $\mathbf{H}_W$ is not the winning-tickets marker.
    WinnersMark,
    /// $\mathbf{H}_I$ is not an index of $\kappa'$.
    AuthorIndex,
    /// The seal or the entropy source is invalid.
    Seal,
}

/// The intermediate values of $\Upsilon$ that are not part of $\sigma'$ (jam-lean `ImportTrace`).
pub struct ImportTrace {
    /// $\mathbf{R}$, the newly available reports.
    pub available: Vec<WorkReport>,
    /// The accumulation output root.
    pub acc_root: Hash,
}

pub mod encode;

#[cfg(test)]
mod tests;

// The proofs assume a 64-bit `usize` (hypothesis `h64 : 2 ^ 32 < Usize.max` in every theorem that
// needs it; README "Preconditions"). Lean cannot discharge it: Aeneas's `Usize` width is Lean's
// opaque `System.Platform.numBits`. This makes the compiler refuse any other target, so `h64` holds
// of every build of this crate and of every crate depending on it. (At the end of the file so that
// it does not shift the source line numbers recorded in `lean/Generated`.)
#[cfg(not(target_pointer_width = "64"))]
compile_error!("jam-rs-verified's proofs assume a 64-bit target (hypothesis h64); refusing to build");
