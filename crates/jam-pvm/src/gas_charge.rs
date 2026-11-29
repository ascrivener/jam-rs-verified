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
}
