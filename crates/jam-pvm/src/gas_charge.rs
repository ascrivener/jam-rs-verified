//! The gas stage of $\Psi_1$ (GP v0.8.1 §A.4, eq. (A.8); jam-lean's `PVM.Program.chargeGas`). Proved
//! equal to jam-lean in `lean/Refines/JamPvm/GasCharge.lean`.

use crate::control::block_start_of;
use crate::exec::Status;
use crate::gas::block_cost;
use crate::program::Program;

/// $(\varepsilon^\varrho, \varrho^{\ast}, \tilde\varrho')$: if the block is already charged ($\tilde\varrho$),
/// continue with the gas unchanged; else charge $\varrho^\Delta(\mathbf{c}, \mathbf{k}, \mathfrak{L}(\imath))$ if it fits,
/// or stop out of gas with the gas unchanged. `rho` is the gas $\varrho$.
///
/// Refines `PVM.Program.chargeGas P i gas charged`.
pub fn charge_gas(prog: Program, i: usize, rho: u64, charged: bool) -> (Status, u64, bool) {
    if charged {
        return (Status::Cont, rho, true);
    }
    let cost = block_cost(&prog, block_start_of(prog, i));
    if rho >= cost {
        (Status::Cont, rho - cost, true)
    } else {
        (Status::Oog, rho, false)
    }
}

/// $\varrho^\Delta$ of the block at `s` through a cache of block costs: `cache[s]` if it is known
/// (non-zero), else `block_cost(prog, s)`, stored at `cache[s]` when `s` is in range. Returns the cost
/// and the updated cache. 0 means "unknown": `block_cost` is at least 1. An index outside the cache is
/// computed directly, so any cache is safe.
///
/// The cache is a speed-up only: every non-zero entry `cache[j]` equals `block_cost(prog, j)`
/// (`CacheOK` in `lean/Refines/JamPvm/GasCharge.lean`), and this function keeps that.
pub fn cached_block_cost(prog: Program, cache: Vec<u64>, s: usize) -> (u64, Vec<u64>) {
    let mut cache = cache;
    if s < cache.len() {
        let c = cache[s];
        if c != 0 {
            return (c, cache);
        }
        let c = block_cost(&prog, s);
        cache[s] = c;
        (c, cache)
    } else {
        (block_cost(&prog, s), cache)
    }
}

/// [`charge_gas`] with the block cost taken through [`cached_block_cost`]: the same status, gas and
/// charged flag, and the updated cache. Proved equal to [`charge_gas`] for every cache that agrees
/// with `block_cost` (`charge_gas_cached_eq` in `lean/Refines/JamPvm/GasCharge.lean`).
pub fn charge_gas_cached(prog: Program, cache: Vec<u64>, i: usize, rho: u64, charged: bool) -> ((Status, u64, bool), Vec<u64>) {
    if charged {
        return ((Status::Cont, rho, true), cache);
    }
    let (cost, cache1) = cached_block_cost(prog, cache, block_start_of(prog, i));
    if rho >= cost {
        ((Status::Cont, rho - cost, true), cache1)
    } else {
        ((Status::Oog, rho, false), cache1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A one-`trap` block: $\varrho^\Delta = 2$.
    fn trap() -> (Vec<u8>, Vec<bool>) {
        (vec![0], vec![true])
    }

    fn is_cont(s: Status) -> bool {
        matches!(s, Status::Cont)
    }

    fn is_oog(s: Status) -> bool {
        matches!(s, Status::Oog)
    }

    #[test]
    fn out_of_gas_one_short() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (s, g, ch) = charge_gas(p, 0, 1, false);
        assert!(is_oog(s));
        assert_eq!((g, ch), (1, false));
    }

    #[test]
    fn exact_gas_is_enough() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (s, g, ch) = charge_gas(p, 0, 2, false);
        assert!(is_cont(s));
        assert_eq!((g, ch), (0, true));
    }

    /// An already-charged block is not charged again, even with no gas left.
    #[test]
    fn charged_block_skips() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (s, g, ch) = charge_gas(p, 0, 0, true);
        assert!(is_cont(s));
        assert_eq!((g, ch), (0, true));
    }

    /// The block start, not the index, is charged: index 3 lies in the block starting at 0
    /// (`add_64; trap`, cost 3 by jam-lean's `blockCost?`).
    #[test]
    fn charges_the_block_start() {
        let c = [200u8, 0x21, 3, 200, 0x43, 5, 0];
        let k = [true, false, false, true, false, false, true];
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (s, g, ch) = charge_gas(p, 3, 10, false);
        assert!(is_cont(s));
        assert_eq!((g, ch), (7, true));
    }

    /// A miss (entry 0) computes `block_cost` and stores it at the block start.
    #[test]
    fn cache_miss_fills_the_entry() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (cost, cache) = cached_block_cost(p, vec![0], 0);
        assert_eq!(cost, 2);
        assert_eq!(cache, vec![2]);
    }

    /// A hit (non-zero entry) is returned as is, without simulating the block: a deliberately wrong
    /// entry shows the cache is read, which is why the proofs carry `CacheOK`.
    #[test]
    fn cache_hit_is_used_as_is() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (cost, cache) = cached_block_cost(p, vec![7], 0);
        assert_eq!(cost, 7);
        assert_eq!(cache, vec![7]);
    }

    /// An index outside the cache is computed directly and leaves the cache unchanged.
    #[test]
    fn cache_out_of_range_computes_directly() {
        let (c, k) = trap();
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        let (cost, cache) = cached_block_cost(p, Vec::new(), 0);
        assert_eq!(cost, 2);
        assert!(cache.is_empty());
    }

    /// `charge_gas_cached` charges as `charge_gas` does from an empty cache, from a filled one, and on
    /// an already-charged block (which leaves the cache untouched).
    #[test]
    fn charge_gas_cached_matches_charge_gas() {
        let c = [200u8, 0x21, 3, 200, 0x43, 5, 0];
        let k = [true, false, false, true, false, false, true];
        let p = Program { code: &c, mask: &k, jump_table: &[] };
        for (i, g, charged) in [(3, 10, false), (0, 2, false), (0, 3, false), (3, 0, true)] {
            let (r, cache) = charge_gas_cached(p, vec![0; c.len()], i, g, charged);
            assert!(matches!((r.0, charge_gas(p, i, g, charged).0), (Status::Cont, Status::Cont) | (Status::Oog, Status::Oog)));
            assert_eq!((r.1, r.2), (charge_gas(p, i, g, charged).1, charge_gas(p, i, g, charged).2));
            let (r2, _) = charge_gas_cached(p, cache, i, g, charged);
            assert_eq!((r2.1, r2.2), (r.1, r.2));
        }
        let (_, cache) = charge_gas_cached(p, vec![0; c.len()], 3, 10, true);
        assert_eq!(cache, vec![0; c.len()]);
    }
}
