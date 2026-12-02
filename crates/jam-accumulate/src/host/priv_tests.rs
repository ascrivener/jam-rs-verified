use super::accumulate::*;
use super::general::{CORE, HUH, OK, WHO};
use crate::ctx::{AccCtx, Implications, PartialState};
use jam_collections::{SortedMap, SortedSet};
use jam_pvm::mem::Mem;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::psi_h::HostStatus;
use jam_work::Params;

fn params() -> Params {
    Params {
        item_deposit: 10, byte_deposit: 1, base_deposit: 100, core_count: 2, expunge_period: 32,
        epoch_len: 12, report_acc_gas: 1, package_auth_gas: 1, package_ref_gas: 1, block_acc_gas: 1,
        recent_history_len: 8, max_package_items: 16, max_report_deps: 8, max_block_tickets: 3,
        max_lookup_anchor_age: 24, auth_pool_size: 8, slot_seconds: 6, auth_queue_size: 2,
        rotation_period: 4, max_package_xts: 128, assurance_timeout: 5, max_auth_code_size: 1,
        max_input_size: 1, max_service_code_size: 1, max_package_imports: 1, max_report_var_size: 1,
        memo_size: 128, max_package_exports: 1, epoch_tail_start: 10,
    }
}

/// Service `id` accumulating; manager 1, assigners [2, 3], delegator 4, registrar 5, z = {9 ↦ 90}.
fn ctx(id: u32) -> AccCtx {
    let mut z: SortedMap<u32, u64> = SortedMap::empty();
    z.insert(9, 90);
    let st = PartialState {
        accounts: SortedMap::empty(),
        staging: Vec::new(),
        auth_queue: vec![vec![[0; 32]; 2], vec![[0; 32]; 2]],
        manager: 1,
        assigners: vec![2, 3],
        delegator: 4,
        registrar: 5,
        always_acc: z,
    };
    let x = Implications {
        id,
        state: st,
        next_free: 0,
        xfers: Vec::new(),
        yield_: None,
        provisions: Vec::new(),
        modified: SortedSet::empty(),
    };
    let y = x.clone();
    AccCtx { x, y }
}

fn mem() -> Memory {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, 0x10000, Perm::Write);
    Mem::set_page(&mut m, 0x11000, Perm::Write);
    m
}

fn le(m: &mut Memory, a: u32, x: u64, n: usize) {
    jam_pvm::mem::write_n(m, a, &x.to_le_bytes()[..n]);
}

/// Registers keeping everything ($2^{64} - 1$), with no always-accumulate entries.
fn keep() -> [u64; 13] {
    let mut r = [0u64; 13];
    for i in 7..12 {
        r[i] = u64::MAX;
    }
    r[12] = 0;
    r
}

#[test]
fn bless_by_manager_sets_everything() {
    let (mut c, mut m) = (ctx(1), mem());
    le(&mut m, 0x10000, 7, 4); // assigner of core 0 := 7
    le(&mut m, 0x10004, u32::MAX as u64, 4); // core 1 kept
    le(&mut m, 0x10100, 11, 4); // z = {11 ↦ 110}
    le(&mut m, 0x10104, 110, 8);
    let mut r = keep();
    r[7] = 6;
    r[8] = 0x10000;
    r[11] = 0x10100;
    r[12] = 1;
    let (s, g) = host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!((g, r[7]), (10_000 - 442, OK));
    assert_eq!(c.x.state.manager, 6);
    assert_eq!(c.x.state.assigners, vec![7, 3]);
    assert_eq!((c.x.state.delegator, c.x.state.registrar), (4, 5));
    assert_eq!(c.x.state.always_acc.get(&11), Some(&110));
    assert!(c.x.state.always_acc.get(&9).is_none());
    assert_eq!(c.y.state.manager, 1);
}

#[test]
fn bless_hands_over_held_role() {
    let (mut c, mut m) = (ctx(4), mem()); // the delegator
    let mut r = keep();
    r[9] = 8;
    host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], OK);
    assert_eq!(c.x.state.delegator, 8);
}

#[test]
fn bless_unheld_role_is_huh() {
    let (mut c, mut m) = (ctx(4), mem());
    let mut r = keep();
    r[10] = 8; // the registrar is 5, not 4
    host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], HUH);
    assert_eq!(c.x.state.registrar, 5);
}

#[test]
fn bless_repeated_service_is_huh() {
    let (mut c, mut m) = (ctx(1), mem());
    le(&mut m, 0x10100, 11, 4);
    le(&mut m, 0x10104, 1, 8);
    le(&mut m, 0x1010c, 11, 4);
    le(&mut m, 0x10110, 2, 8);
    let mut r = keep();
    r[11] = 0x10100;
    r[12] = 2;
    host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], HUH);
    assert_eq!(c.x.state.always_acc.get(&9), Some(&90));
}

#[test]
fn bless_non_service_id_is_who() {
    let (mut c, mut m) = (ctx(1), mem());
    let mut r = keep();
    r[7] = 1 << 32;
    host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], WHO);
    assert_eq!(c.x.state.manager, 1);
}

#[test]
fn bless_unreadable_panics_and_oog() {
    let (mut c, mut m) = (ctx(1), mem());
    let mut r = keep();
    r[8] = 0x30000;
    let (s, _) = host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Panic));
    let mut r = keep();
    r[11] = 0x30000;
    r[12] = 1;
    let (s, _) = host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Panic));
    let mut r = keep();
    let (s, g) = host_bless(421, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Oog) && g == 0);
    let mut r = keep();
    r[12] = u64::MAX; // n · 20 ≥ 2^64: out of gas, not an overflow
    let (s, _) = host_bless(u64::MAX, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Oog));
}

fn assign_regs(core: u64, a: u64) -> [u64; 13] {
    let mut r = [0u64; 13];
    r[7] = core;
    r[8] = 0x10000;
    r[9] = a;
    r
}

#[test]
fn assign_by_assigner() {
    let (mut c, mut m) = (ctx(3), mem());
    jam_pvm::mem::write_n(&mut m, 0x10000, &[5u8; 64]);
    let mut r = assign_regs(1, 12);
    let (s, g) = host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!((g, r[7]), (10_000 - 1818, OK));
    assert_eq!(c.x.state.auth_queue[1], vec![[5u8; 32]; 2]);
    assert_eq!(c.x.state.assigners, vec![2, 12]);
}

#[test]
fn assign_checks() {
    let (mut c, mut m) = (ctx(3), mem());
    let mut r = assign_regs(2, 12);
    host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], CORE);
    let mut r = assign_regs(0, 12); // core 0's assigner is 2
    host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], HUH);
    let mut r = assign_regs(1, 1 << 32);
    host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], WHO);
    assert_eq!(c.x.state.assigners, vec![2, 3]);
    let mut r = assign_regs(1, 12);
    r[8] = 0x30000;
    let (s, _) = host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Panic));
}

#[test]
fn assign_past_the_lists_end_changes_nothing() {
    let (mut c, mut m) = (ctx(0), mem());
    c.x.state.assigners = vec![2]; // core 1 has no entry: its assigner reads as 0
    c.x.state.auth_queue = vec![vec![[0; 32]; 2]];
    let mut r = assign_regs(1, 12);
    host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], OK);
    assert_eq!(c.x.state.assigners, vec![2]);
    assert_eq!(c.x.state.auth_queue.len(), 1);
}

#[test]
fn designate_by_delegator() {
    let (mut c, mut m) = (ctx(4), mem());
    jam_pvm::mem::write_n(&mut m, 0x10000, &[3u8; 6 * 336]);
    let mut r = [0u64; 13];
    r[7] = 0x10000;
    r[8] = 6;
    let (s, g) = host_designate(10_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!((g, r[7]), (10_000 - 1100 - 6 * 302, OK));
    assert_eq!(c.x.state.staging.len(), 6);
    assert_eq!(c.x.state.staging[5], [3u8; 336]);
}

#[test]
fn designate_checks() {
    let (mut c, mut m) = (ctx(4), mem());
    let mut r = [0u64; 13];
    r[7] = 0x10000;
    r[8] = 9; // 9 / 3 = 3 > C = 2
    host_designate(100_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], HUH);
    let (mut c, _) = (ctx(1), ()); // not the delegator
    let mut r = [0u64; 13];
    r[7] = 0x10000;
    r[8] = 6;
    host_designate(100_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], HUH);
    assert!(c.x.state.staging.is_empty());
    let mut r = [0u64; 13];
    r[7] = 0x30000;
    r[8] = 6;
    let (s, _) = host_designate(100_000, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Panic));
    let mut r = [0u64; 13];
    r[8] = u64::MAX / 336 + 1; // z · 302 fits but 336 z does not: unreadable
    let (s, _) = host_designate(u64::MAX, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Panic));
    let mut r = [0u64; 13];
    r[8] = u64::MAX;
    let (s, _) = host_designate(u64::MAX, &mut r, &mut m, &params(), &mut c);
    assert!(matches!(s, HostStatus::Oog));
}

// ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

#[test]
fn bless_may_restate_a_role_it_does_not_hold() {
    // the manager (1) names the current delegator (4) and registrar (5) again: allowed
    let (mut c, mut m) = (ctx(1), mem());
    let mut r = keep();
    r[9] = 4;
    r[10] = 5;
    host_bless(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], OK);
}

#[test]
fn not_service_ids_each_bound() {
    let m = u32::MAX as u64;
    assert!(!not_service_ids(m, m, m));
    assert!(not_service_ids(m + 1, 0, 0) && not_service_ids(0, m + 1, 0) && not_service_ids(0, 0, m + 1));
    assert!(not_service_ids(1 << 40, 0, 0) && not_service_ids(0, 1 << 40, 0) && not_service_ids(0, 0, 1 << 40));
}

#[test]
fn valid_key_count_bounds() {
    assert!(!valid_key_count(4, 3)); // c = 1
    assert!(valid_key_count(4, 6)); // c = 2
    assert!(valid_key_count(4, 12)); // c = C
    assert!(!valid_key_count(4, 15)); // c = C + 1
    assert!(!valid_key_count(4, 7)); // not a multiple of 3
}

#[test]
fn chunks336_takes_consecutive_keys() {
    let b: Vec<u8> = (0..3 * 336).map(|i| (i / 336) as u8 + 1).collect();
    let ks = chunks336(&b, 3);
    assert_eq!(ks.len(), 3);
    for (i, k) in ks.iter().enumerate() {
        assert_eq!(k, &[i as u8 + 1; 336]);
    }
}

#[test]
fn assign_assigner_id_bound() {
    // a = 2^32 - 1 is a service id; above it is WHO
    let (mut c, mut m) = (ctx(3), mem());
    let mut r = assign_regs(1, u32::MAX as u64);
    host_assign(10_000, &mut r, &mut m, &params(), &mut c);
    assert_eq!(r[7], OK);
    assert_eq!(c.x.state.assigners, vec![2, u32::MAX]);
}
