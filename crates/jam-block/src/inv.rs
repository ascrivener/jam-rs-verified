//! Executable checks of the state invariant (`Bridge.Block.StateInv`), so that a loaded state (davxy's
//! genesis, a trace's pre-state) can be checked at run time by a proved checker.
//!
//! So far: the validator-statistics bound (`Spec.BlockStats.StatsBound`). The arithmetic is in `u128`:
//! the bounds reach $(2^{32} + 1) \cdot (2^{32} - 1)$, above `u64::MAX`.

use jam_statistics::ValidatorRecord;

/// Whether every counter of `r` is at most `n` blocks' worth (`Spec.BlockStats.RecBound`): one block,
/// `mt` tickets, 256 preimages of $2^{25}$ octets, one guarantee and one assurance per block.
pub fn rec_bound_ok(r: &ValidatorRecord, n: u128, mt: u128) -> bool {
    (r.blocks as u128) <= n
        && (r.tickets as u128) <= n * mt
        && (r.preimages as u128) <= n * 256
        && (r.preimages_size as u128) <= n * 33554432
        && (r.guarantees as u128) <= n
        && (r.assurances as u128) <= n
}

/// Whether every record of `rs` is at most `n` blocks' worth.
pub fn recs_bound_ok(rs: &[ValidatorRecord], n: u128, mt: u128) -> bool {
    let mut i = 0;
    while i < rs.len() {
        if !rec_bound_ok(&rs[i], n, mt) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether π_V is within $\tau \bmod E + 1$ blocks' worth and π_L within $E + 1$
/// (`Spec.BlockStats.StatsBound`; $\tau \bmod 0 = \tau$ as in Lean).
pub fn stats_bound_ok(
    val_stats: &[ValidatorRecord],
    val_stats_last: &[ValidatorRecord],
    tau: u32,
    epoch_len: u32,
    max_block_tickets: u32,
) -> bool {
    let pos = if epoch_len == 0 { tau } else { tau % epoch_len };
    recs_bound_ok(val_stats, pos as u128 + 1, max_block_tickets as u128)
        && recs_bound_ok(val_stats_last, epoch_len as u128 + 1, max_block_tickets as u128)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rec(b: u64, t: u64, p: u64, d: u64, g: u64, a: u64) -> ValidatorRecord {
        ValidatorRecord { blocks: b, tickets: t, preimages: p, preimages_size: d, guarantees: g, assurances: a }
    }

    #[test]
    fn zero_records_pass() {
        let z = ValidatorRecord::default();
        assert!(stats_bound_ok(&[z, z], &[z], 0, 600, 16));
    }

    // Each counter alone exceeding its bound is rejected (n = 3 at tau = 2, E = 600, mt = 16).
    #[test]
    fn each_counter_alone() {
        let ok = rec(3, 48, 768, 3 * 33554432, 3, 3);
        assert!(stats_bound_ok(&[ok], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(4, 48, 768, 3 * 33554432, 3, 3)], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(3, 49, 768, 3 * 33554432, 3, 3)], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(3, 48, 769, 3 * 33554432, 3, 3)], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(3, 48, 768, 3 * 33554432 + 1, 3, 3)], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(3, 48, 768, 3 * 33554432, 4, 3)], &[], 2, 600, 16));
        assert!(!stats_bound_ok(&[rec(3, 48, 768, 3 * 33554432, 3, 4)], &[], 2, 600, 16));
    }

    // π_L uses E + 1, and τ mod E wraps.
    #[test]
    fn last_and_wrap() {
        let r = rec(601, 0, 0, 0, 0, 0);
        assert!(stats_bound_ok(&[], &[r], 0, 600, 16));
        assert!(!stats_bound_ok(&[], &[rec(602, 0, 0, 0, 0, 0)], 0, 600, 16));
        assert!(!stats_bound_ok(&[rec(2, 0, 0, 0, 0, 0)], &[], 600, 600, 16));
        assert!(stats_bound_ok(&[rec(5, 0, 0, 0, 0, 0)], &[], 4, 0, 16));
    }
}
