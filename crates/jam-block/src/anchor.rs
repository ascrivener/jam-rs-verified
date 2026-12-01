//! The ancestor set $\mathbf{A}$ of GP v0.8.1 §11.4.1 (eq. 11.38) as a `jam_reports::LookupAnchor`
//! instance, as jam-lean's `lookupAnchorKnown (ancestors ++ [H])` (`JAM/BlockImport.lean`).
//!
//! Each header is kept as the four fields the condition reads: its timeslot, its hash, its parent
//! hash and its prior state root. The block's own header is a separate field rather than a last
//! entry, so building the set needs no capacity bound beyond the input slice.
//!
//! Style: no `unsafe`, plain `while` loops (each loop in its own function), no iterator chains.

use jam_codec::{Hash, Header, RefineContext};
use jam_hash::Blake2b256;
use jam_reports::LookupAnchor;
use jam_statistics::hash_eq;

use crate::encode::header_hash;

/// One header of $\mathbf{A}$, as the fields eq. 11.38 reads.
pub struct AncEntry {
    /// $h_T$.
    pub slot: u32,
    /// $\mathcal{H}(h)$.
    pub hash: Hash,
    /// $h_P$.
    pub parent: Hash,
    /// $h_R$.
    pub prior_state_root: Hash,
}

/// $\mathbf{A}$: the retained headers (`entries`, oldest first) and the block's own header (`own`).
pub struct Ancestry {
    pub entries: Vec<AncEntry>,
    pub own: AncEntry,
}

fn copy_hash(h: &Hash) -> Hash {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = h[i];
        i += 1;
    }
    out
}

/// One header as its entry.
pub fn entry_of<H: Blake2b256>(h: &Header) -> AncEntry {
    AncEntry {
        slot: h.slot,
        hash: header_hash::<H>(h),
        parent: copy_hash(&h.parent),
        prior_state_root: copy_hash(&h.prior_state_root),
    }
}

/// $\mathbf{A}$ for the retained headers `ancestors` and the block's header `h`.
pub fn ancestry<H: Blake2b256>(ancestors: &[Header], h: &Header) -> Ancestry {
    let mut entries: Vec<AncEntry> = Vec::new();
    let mut i = 0;
    while i < ancestors.len() {
        entries.push(entry_of::<H>(&ancestors[i]));
        i += 1;
    }
    Ancestry { entries, own: entry_of::<H>(h) }
}

/// $h'_P = p \wedge h'_R = r$ for one header $h'$.
fn child_ok(e: &AncEntry, p: &Hash, r: &Hash) -> bool {
    hash_eq(&e.parent, p) && hash_eq(&e.prior_state_root, r)
}

/// Some $h' \in \mathbf{A}$ with $h'_P = p$ and $h'_R = r$.
fn has_child(a: &Ancestry, p: &Hash, r: &Hash) -> bool {
    let mut i = 0;
    while i < a.entries.len() {
        if child_ok(&a.entries[i], p, r) {
            return true;
        }
        i += 1;
    }
    child_ok(&a.own, p, r)
}

/// The condition of eq. 11.38 with $h$ fixed: $h_T$ and $\mathcal{H}(h)$ match the context, and
/// some header of $\mathbf{A}$ is $h$'s child with the context's lookup-anchor state root.
fn anchor_ok(a: &Ancestry, e: &AncEntry, x: &RefineContext) -> bool {
    e.slot == x.lookup_anchor_slot
        && hash_eq(&e.hash, &x.lookup_anchor_hash)
        && has_child(a, &e.hash, &x.lookup_anchor_state_root)
}

impl LookupAnchor for Ancestry {
    fn known(&self, x: &RefineContext) -> bool {
        let mut i = 0;
        while i < self.entries.len() {
            if anchor_ok(self, &self.entries[i], x) {
                return true;
            }
            i += 1;
        }
        anchor_ok(self, &self.own, x)
    }
}
