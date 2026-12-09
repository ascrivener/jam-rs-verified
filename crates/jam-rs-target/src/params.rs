//! The chain parameters for `JAM_FUZZ_SPEC` (jam-fuzzing `fuzz-proto/README.md`, "Protocol
//! Parameters"): `full` is the Gray Paper v0.8.1's chain; `tiny` and `fuzz` are `full` with the
//! changes in that table. `full` is jam-lean's `Params.full`; `tiny` is jam-lean's `Params.tiny`
//! with 𝖦_A = 10,000,000 and 𝖦_I = 50,000,000 as the table gives (the trace harness's `tiny081`,
//! crates/jam-vectors/tests/traces.rs); `fuzz` is the shrunk spec of jam-fuzzing PR 237 (commit
//! 1b85472), which the fuzzer uses by default from GP 0.8.1.

use jam_work::Params;

/// The Gray Paper's full chain (GP v0.8.1 Appendix I; jam-lean `JAM.Constants`).
pub fn full() -> Params {
    Params {
        item_deposit: 10,
        byte_deposit: 1,
        base_deposit: 100,
        core_count: 341,
        expunge_period: 19_200,
        epoch_len: 600,
        report_acc_gas: 47_000_000,
        package_auth_gas: 235_000_000,
        package_ref_gas: 23_500_000_000,
        block_acc_gas: 16_450_000_000,
        recent_history_len: 8,
        max_package_items: 16,
        max_report_deps: 8,
        max_block_tickets: 16,
        max_lookup_anchor_age: 14_400,
        auth_pool_size: 8,
        slot_seconds: 6,
        auth_queue_size: 80,
        rotation_period: 10,
        max_package_xts: 128,
        assurance_timeout: 5,
        max_auth_code_size: 196_608,
        max_input_size: 13_791_360,
        max_service_code_size: 4_000_000,
        max_package_imports: 3072,
        max_report_var_size: 49_152,
        memo_size: 128,
        max_package_exports: 3072,
        epoch_tail_start: 500,
    }
}

/// `tiny`: 2 cores, epochs of 12 slots (tail start 10), rotation 4, 3 tickets per block, expunge
/// period 32, 𝖫 = 24, 𝖦_T = 20,000,000, 𝖦_R = 1,000,000,000, 𝖦_A = 10,000,000, 𝖦_I = 50,000,000.
pub fn tiny() -> Params {
    Params {
        core_count: 2,
        epoch_len: 12,
        epoch_tail_start: 10,
        rotation_period: 4,
        max_block_tickets: 3,
        expunge_period: 32,
        max_lookup_anchor_age: 24,
        block_acc_gas: 20_000_000,
        package_ref_gas: 1_000_000_000,
        report_acc_gas: 10_000_000,
        package_auth_gas: 50_000_000,
        ..full()
    }
}

/// `fuzz` (jam-fuzzing PR 237, commit 1b85472, "Shrink the fuzz spec"): 17 cores, epochs of 30
/// slots (tail start 25), rotation 5, 4 tickets per block, expunge period 32, 𝖫 = 24,
/// 𝖦_T = 800,000,000 (𝖦_A·𝖢 + 1,000,000), 𝖦_R = 5,875,000,000; 𝖦_A = 47,000,000 and
/// 𝖦_I = 235,000,000 are full's. Its genesis set has 51 validators (3𝖢), resizable to
/// {6, 9, …, 51}; `import_block` computes the ring domain from 3𝖢.
pub fn fuzz() -> Params {
    Params {
        core_count: 17,
        epoch_len: 30,
        epoch_tail_start: 25,
        rotation_period: 5,
        max_block_tickets: 4,
        expunge_period: 32,
        max_lookup_anchor_age: 24,
        block_acc_gas: 800_000_000,
        package_ref_gas: 5_875_000_000,
        ..full()
    }
}

/// The parameters for a `JAM_FUZZ_SPEC` value.
pub fn of_spec(spec: &str) -> Option<Params> {
    match spec {
        "tiny" => Some(tiny()),
        "fuzz" => Some(fuzz()),
        "full" => Some(full()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `fetch` (kind 0) encoding of `tiny` is jam-lean's `Params.tiny` with the two gas limits
    /// changed; check the fields the table names and that the encoding has its fixed length.
    #[test]
    fn specs() {
        let t = tiny();
        assert_eq!((t.core_count, t.epoch_len, t.max_lookup_anchor_age, t.report_acc_gas), (2, 12, 24, 10_000_000));
        // jam-fuzzing PR 237 (1b85472): every value its table changes, and 𝖦_T = 𝖦_A·𝖢 + 1,000,000.
        let f = fuzz();
        assert_eq!((f.core_count, f.epoch_len, f.epoch_tail_start, f.rotation_period), (17, 30, 25, 5));
        assert_eq!((f.max_block_tickets, f.expunge_period, f.max_lookup_anchor_age), (4, 32, 24));
        assert_eq!((f.block_acc_gas, f.package_ref_gas), (800_000_000, 5_875_000_000));
        assert_eq!((f.report_acc_gas, f.package_auth_gas), (47_000_000, 235_000_000));
        assert_eq!(f.block_acc_gas, f.report_acc_gas * f.core_count as u64 + 1_000_000);
        // 51 genesis validators (3𝖢): ring domain 512, within the embedded SRS (2^11 points).
        assert_eq!(3 * f.core_count, 51);
        assert_eq!(jam_ring::root::domain_size(51), 512);
        let mut ff = fuzz();
        ff.core_count = full().core_count;
        ff.epoch_len = full().epoch_len;
        ff.epoch_tail_start = full().epoch_tail_start;
        ff.rotation_period = full().rotation_period;
        ff.max_block_tickets = full().max_block_tickets;
        ff.expunge_period = full().expunge_period;
        ff.max_lookup_anchor_age = full().max_lookup_anchor_age;
        ff.block_acc_gas = full().block_acc_gas;
        ff.package_ref_gas = full().package_ref_gas;
        let (mut a, mut b) = (Vec::new(), Vec::new());
        ff.encode(&mut a);
        full().encode(&mut b);
        assert_eq!(a, b, "fuzz differs from full only in the table's values");
        let mut e = Vec::new();
        full().encode(&mut e);
        assert_eq!(e.len(), 122);
        assert!(of_spec("other").is_none());
    }
}
