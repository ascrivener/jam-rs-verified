//! Unit tests for the outer accumulation's rejection paths, each exercised alone: Δ+ out of fuel,
//! Δ*'s new-service conflict (`collect_step`), and Ψ_A's three paths that do not run the code (not a
//! service, no code, code over $W_C$). Ψ_M is a parameter here that panics if called, so each Ψ_A test
//! shows the code was not run.

use crate::accumulation::AccumulationError;
use crate::ctx::PartialState;
use crate::invoke::Invoke;
use crate::outer::collect_step;
use crate::psi_a::psi_a;
use crate::seq::acc_seq;
use jam_account::{Accounts, ServiceAccount};
use jam_hash::Blake2b256;
use jam_collections::SortedMap;
use jam_pvm::memory::Memory;
use jam_pvm::psi_h::Host;
use jam_pvm::psi_m::InvOutput;
use jam_work::Params;

/// A Ψ_M that must not be called.
struct NoInvoke;
impl Invoke<Memory> for NoInvoke {
    fn invoke<H: Host<Memory>>(&mut self, _b: &[u8], _i: usize, _g: u64, _a: &[u8], _h: &mut H) -> (u64, InvOutput) {
        panic!("Ψ_M must not run on this path")
    }
}

struct ZeroHash;
impl Blake2b256 for ZeroHash {
    fn hash256(_m: &[u8]) -> [u8; 32] {
        [0; 32]
    }
}

fn params() -> Params {
    Params {
        item_deposit: 0, byte_deposit: 0, base_deposit: 0, core_count: 1, expunge_period: 32,
        epoch_len: 0, report_acc_gas: 0, package_auth_gas: 0, package_ref_gas: 0, block_acc_gas: 0,
        recent_history_len: 0, max_package_items: 0, max_report_deps: 0, max_block_tickets: 0,
        max_lookup_anchor_age: 0, auth_pool_size: 0, slot_seconds: 0, auth_queue_size: 0,
        rotation_period: 0, max_package_xts: 0, assurance_timeout: 0, max_auth_code_size: 0,
        max_input_size: 0, max_service_code_size: 4_000_000, max_package_imports: 0, max_report_var_size: 0,
        memo_size: 8, max_package_exports: 0, epoch_tail_start: 0,
    }
}

fn account(balance: u64) -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items: 0,
        octets: 0,
        gratis: 0,
        code_hash: [7; 32],
        balance,
        supervisor: 0,
        supervisor_created: 0,
        supervisor_balance: 0,
        min_acc_gas: 0,
        min_memo_gas: 0,
        created: 0,
        last_acc: 0,
        parent: 0,
    }
}

fn state(d: Accounts) -> PartialState {
    PartialState {
        accounts: d,
        staging: vec![],
        auth_queue: vec![],
        manager: 0,
        assigners: vec![0],
        delegator: 0,
        registrar: 0,
        always_acc: SortedMap::empty(),
    }
}

#[test]
fn acc_seq_fuel_exhausted() {
    let r = acc_seq::<NoInvoke, Memory, ZeroHash>(
        &mut NoInvoke, &params(), &[0; 32], 1, 0, 1_000_000, &[], &[], state(SortedMap::empty()), &SortedMap::empty(),
    );
    assert!(matches!(r, Err(AccumulationError::FuelExhausted)));
}

#[test]
fn acc_seq_nothing_to_do_is_not_an_error() {
    // With fuel left and no work (n = 0) Δ+ returns at once: fuel exhaustion is the only fuel error.
    let r = acc_seq::<NoInvoke, Memory, ZeroHash>(
        &mut NoInvoke, &params(), &[0; 32], 1, 1, 1_000_000, &[], &[], state(SortedMap::empty()), &SortedMap::empty(),
    );
    assert!(matches!(r, Ok((0, _, ref b, ref u, ref t)) if b.is_empty() && u.is_empty() && t.is_empty()));
}

#[test]
fn collect_step_new_service_conflict() {
    let d: Accounts = SortedMap::empty();
    let mut n: Accounts = SortedMap::empty();
    n.insert(5, account(1));
    let mut acc: Accounts = SortedMap::empty();
    acc.insert(5, account(2));
    assert!(matches!(collect_step(&d, &n, &acc), Err(AccumulationError::NewServiceConflict(5))));
}

#[test]
fn collect_step_existing_or_fresh_ids_are_not_conflicts() {
    // The same id in `acc` is no conflict when it already exists in `d`, nor when `n` lacks it.
    let mut d: Accounts = SortedMap::empty();
    d.insert(5, account(0));
    let mut n: Accounts = SortedMap::empty();
    n.insert(5, account(1));
    let mut acc: Accounts = SortedMap::empty();
    acc.insert(5, account(2));
    acc.insert(6, account(3));
    let out = collect_step(&d, &n, &acc).ok().expect("no conflict");
    assert_eq!(out.get(&6).map(|a| a.balance), Some(3));
    assert_eq!(out.get(&5).map(|a| a.balance), Some(1));
}

fn psi_a_unchanged(d: Accounts, s: u32) {
    let e = state(d);
    let out = psi_a::<NoInvoke, Memory, ZeroHash>(&mut NoInvoke, &params(), &[0; 32], &e, 1, s, 1000, vec![]);
    assert_eq!(out.gas_used, 0);
    assert!(out.xfers.is_empty() && out.provisions.is_empty() && out.yield_.is_none());
    assert_eq!(out.state.accounts.as_slice().len(), e.accounts.as_slice().len());
    for (x, y) in out.state.accounts.as_slice().iter().zip(e.accounts.as_slice()) {
        assert_eq!((x.key, x.value.balance), (y.key, y.value.balance));
    }
}

#[test]
fn psi_a_not_a_service() {
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, account(10));
    psi_a_unchanged(d, 2);
}

#[test]
fn psi_a_no_code() {
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, account(10));
    psi_a_unchanged(d, 1);
}

#[test]
fn psi_a_code_too_large() {
    let mut a = account(10);
    a.preimages.insert([7; 32], vec![0u8; 4_000_001]);
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, a);
    psi_a_unchanged(d, 1);
}

/// A report with one digest for service 1 (not in the state, so Ψ_A does not run the code) and
/// accumulate gas limit `gas`.
fn digest_report(gas: u64) -> jam_codec::WorkReport {
    use jam_codec::{AvailabilitySpec, HashDict, HashSet, RefineContext, WorkDigest, WorkReport, WorkResult};
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: [0; 32],
            bundle_length: 0,
            erasure_root: [0; 32],
            erasure_shards: 0,
            segment_root: [0; 32],
            segment_count: 0,
        },
        context: RefineContext {
            anchor_hash: [0; 32],
            anchor_slot: 0,
            anchor_state_root: [0; 32],
            anchor_acc_out_log: [0; 32],
            lookup_anchor_hash: [0; 32],
            lookup_anchor_slot: 0,
            lookup_anchor_state_root: [0; 32],
            prerequisites: HashSet::empty(),
        },
        core: 0,
        authorizer_hash: [0; 32],
        auth_gas_used: 0,
        auth_trace: Vec::new(),
        segment_root_lookup: HashDict::empty(),
        digests: vec![WorkDigest {
            service: 1,
            code_hash: [0; 32],
            payload_hash: [0; 32],
            gas_limit: gas,
            result: WorkResult::Ok(Vec::new()),
            gas_used: 0,
            import_count: 0,
            extrinsic_count: 0,
            extrinsic_size: 0,
            export_count: 0,
        }],
    }
}

/// Regression: a long accumulation on a 2 MB stack. Each report needs 600 of the 1000 gas, so Δ+
/// accumulates one report per round: 40,000 rounds (about the worst case of a block's accumulation
/// gas over 575 gas per transfer). A recursive `acc_seq` (one frame per round) overflowed this stack.
#[test]
fn acc_seq_many_rounds_on_small_stack() {
    const N: usize = 40_000;
    let (j, u) = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let r: Vec<_> = (0..N).map(|_| digest_report(600)).collect();
            match acc_seq::<NoInvoke, Memory, ZeroHash>(
                &mut NoInvoke, &params(), &[0; 32], 1, N as u128 + 2, 1000, &[], &r, state(SortedMap::empty()),
                &SortedMap::empty(),
            ) {
                Ok((j, _, _, u, _)) => (j, u.len()),
                Err(_) => panic!("Δ+ failed"),
            }
        })
        .unwrap()
        .join()
        .expect("acc_seq overflowed a 2 MB stack");
    assert_eq!((j, u), (N, N));
}
