//! Tests for `transfer`, `query`, `solicit`, `forget` and `provide`: each rejection path caught alone.

use super::accumulate::*;
use super::general::{mem_gas, CASH, FULL, HUH, LOW, NONE, OK, WHO};
use crate::ctx::{AccCtx, Implications, PartialState};
use jam_account::{Accounts, ServiceAccount, REQUEST_LEN_BOUND};
use jam_collections::{SortedMap, SortedSet};
use jam_pvm::mem::Mem;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::psi_h::HostStatus;
use jam_work::Params;

use jam_hash::Blake2b256;
type B = jam_hash::Blake2b;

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
        created: 3,
        last_acc: 0,
        parent: 0,
    }
}

/// Service 1 (balance 100000) accumulating; service 2 (balance 1000, supervisor balance 500)
/// supervised by 1; service 3 (balance 1000, minimum memo gas 20) on its own.
fn ctx() -> AccCtx {
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, account(100_000));
    let mut a2 = account(1000);
    a2.supervisor = 1;
    a2.supervisor_created = 3;
    a2.supervisor_balance = 500;
    d.insert(2, a2);
    let mut a3 = account(1000);
    a3.min_memo_gas = 20;
    d.insert(3, a3);
    let x = Implications {
        id: 1,
        state: PartialState {
            accounts: d,
            staging: Vec::new(),
            auth_queue: Vec::new(),
            manager: 1,
            assigners: Vec::new(),
            delegator: 0,
            registrar: 1,
            always_acc: SortedMap::empty(),
        },
        next_free: 70_000,
        xfers: Vec::new(),
        yield_: None,
        provisions: Vec::new(),
        modified: SortedSet::empty(),
    };
    let y = x.clone();
    AccCtx { x, y }
}

const A: u32 = 0x10000;
const H: [u8; 32] = [4u8; 32];
const SLOT: u32 = 100;

/// A writable page at `A` holding the hash `H`.
fn mem() -> Memory {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, A, Perm::Write);
    jam_pvm::mem::write_n(&mut m, A, &H);
    m
}

fn regs(r: &[u64]) -> [u64; 13] {
    let mut out = [0u64; 13];
    for (i, v) in r.iter().enumerate() {
        out[7 + i] = *v;
    }
    out
}

fn set_req(c: &mut AccCtx, s: u32, h: &[u8; 32], z: u32, t: &[u32]) {
    assert!(c.x.state.accounts.get_mut(&s).unwrap().request_set::<B>(h, z, t));
}

fn req(c: &AccCtx, s: u32, h: &[u8; 32], z: u64) -> Option<Vec<u32>> {
    c.x.state.accounts.get(&s).unwrap().request_get::<B>(h, z)
}

fn bal(c: &AccCtx, s: u32) -> (u64, u64) {
    let a = c.x.state.accounts.get(&s).unwrap();
    (a.balance, a.supervisor_balance)
}

const SELF: u64 = u64::MAX;

/// 'c' for continue, 'p' for panic, 'o' for out of gas, '?' otherwise.
fn k(s: HostStatus) -> char {
    match s {
        HostStatus::Cont => 'c',
        HostStatus::Panic => 'p',
        HostStatus::Oog => 'o',
        _ => '?',
    }
}

// ---- transfer ----

fn transfer(gas: u64, r: &[u64], c: &mut AccCtx) -> (HostStatus, u64, u64) {
    let mut m = mem();
    let mut rr = regs(r);
    let (st, g) = host_transfer(gas, &mut rr, &mut m, &params(), c);
    (st, g, rr[7])
}

#[test]
fn transfer_immediate_ok() {
    let mut c = ctx();
    // 1 → 2, mode 0 (balance → balance), amount 50, no memo
    let (st, g, r) = transfer(1000, &[SELF, 2, 0, 50, 0, 0], &mut c);
    assert!(matches!(st, HostStatus::Cont));
    assert_eq!((g, r), (425, OK));
    assert_eq!(bal(&c, 1), (99_950, 0));
    assert_eq!(bal(&c, 2), (1050, 500));
    assert!(c.x.modified.contains(&1) && c.x.modified.contains(&2));
    assert!(c.x.xfers.is_empty());
    // mode 2 within 2 (supervised by 1): balance → supervisor balance
    let (_, _, r) = transfer(1000, &[2, 2, 2, 40, 0, 0], &mut c);
    assert_eq!(r, OK);
    assert_eq!(bal(&c, 2), (1010, 540));
    // mode 1 within 2: supervisor balance → balance
    let (_, _, r) = transfer(1000, &[2, 2, 1, 40, 0, 0], &mut c);
    assert_eq!(r, OK);
    assert_eq!(bal(&c, 2), (1050, 500));
    // mode 3 within 2 fails p_d (s = d needs x ∈ {1, 2})
    assert_eq!(transfer(1000, &[2, 2, 3, 40, 0, 0], &mut c).2, HUH);
}

#[test]
fn transfer_deferred_ok_charges_limit() {
    let mut c = ctx();
    let (st, g, r) = transfer(1000, &[SELF, 3, 2, 50, 30, A as u64], &mut c);
    assert!(matches!(st, HostStatus::Cont));
    assert_eq!((g, r), (1000 - 575 - 30, OK));
    assert_eq!(bal(&c, 1), (99_950, 0));
    assert_eq!(bal(&c, 3), (1000, 0));
    assert_eq!(c.x.xfers.len(), 1);
    let t = &c.x.xfers[0];
    assert_eq!((t.source, t.dest, t.dest_supervisor, t.amount, t.gas, t.memo.len()), (1, 3, true, 50, 30, 128));
    assert_eq!(&t.memo[..32], &H);
    assert!(c.x.modified.contains(&1) && !c.x.modified.contains(&3));
    // with ϱ < M_T + l the deferred transfer runs out of gas
    let mut c = ctx();
    let (st, g, _) = transfer(575 + 29, &[SELF, 3, 0, 50, 30, A as u64], &mut c);
    assert!(matches!(st, HostStatus::Oog) && g == 0);
    assert!(c.x.xfers.is_empty());
}

#[test]
fn transfer_rejections_each_alone() {
    let cases: &[(&[u64], u64)] = &[
        (&[9, 2, 0, 1, 0, 0], WHO),                // source absent
        (&[SELF, 9, 0, 1, 0, 0], WHO),             // destination absent
        (&[SELF, 1 << 40, 0, 1, 0, 0], WHO),       // destination not a service id
        (&[SELF, 2, 4, 1, 0, 0], HUH),             // mode > 3
        (&[3, 2, 0, 1, 0, A as u64], HUH),         // p_s, mode 0: 1 may not modify 3
        (&[3, 2, 1, 1, 0, A as u64], HUH),         // p_s, mode 1: 1 is not 3's effective supervisor
        (&[SELF, 3, 0, 1, 0, 0], HUH),             // p_d: immediate credit to 3, which 1 may not modify
        (&[SELF, SELF, 0, 1, 0, 0], HUH),          // p_d: mode 0 with s = d
        (&[SELF, 3, 0, 1, 19, A as u64], LOW),     // l below 3's minimum memo gas
        (&[SELF, 2, 0, 100_001, 0, 0], CASH),      // debit exceeds the balance
        (&[SELF, 2, 1, 1, 0, 0], CASH),            // debit exceeds the supervisor balance
        (&[SELF, 2, 0, 99_901, 0, 0], CASH),       // the rest falls below a_t = 100
    ];
    for (r, want) in cases {
        let mut c = ctx();
        let (st, g, got) = transfer(1000, r, &mut c);
        assert!(matches!(st, HostStatus::Cont), "{r:?}");
        assert_eq!((g, got), (425, *want), "{r:?}");
        assert_eq!(bal(&c, 1), (100_000, 0));
        assert!(c.x.modified.as_slice().is_empty() && c.x.xfers.is_empty());
    }
    // a_t is met exactly
    let mut c = ctx();
    assert_eq!(transfer(1000, &[SELF, 2, 0, 99_900, 0, 0], &mut c).2, OK);
    // unreadable memo, then out of gas
    let mut c = ctx();
    let (st, g, _) = transfer(1000, &[SELF, 3, 0, 1, 30, 0x50000], &mut c);
    assert!(matches!(st, HostStatus::Panic) && g == 425);
    let (st, g, _) = transfer(574, &[SELF, 2, 0, 1, 0, 0], &mut c);
    assert!(matches!(st, HostStatus::Oog) && g == 0);
    assert_eq!(bal(&c, 1), (100_000, 0));
}

// ---- query ----

fn query(gas: u64, r: &[u64], c: &mut AccCtx) -> (HostStatus, u64, u64, u64) {
    let mut m = mem();
    let mut rr = regs(r);
    let (st, g) = host_query::<B, _>(gas, &mut rr, &mut m, c);
    (st, g, rr[7], rr[8])
}

#[test]
fn query_histories() {
    let mut c = ctx();
    let a = A as u64;
    assert_eq!(query(1000, &[SELF, a, 5], &mut c).2, NONE);
    let cases: &[(&[u32], (u64, u64))] = &[
        (&[], (0, 0)),
        (&[7], (1 + (7 << 32), 0)),
        (&[7, 8], (2 + (7 << 32), 8)),
        (&[7, 8, 9], (3 + (7 << 32), 8 + (9 << 32))),
    ];
    for (t, want) in cases {
        set_req(&mut c, 2, &H, 5, t);
        let (st, g, r7, r8) = query(1000, &[2, a, 5], &mut c);
        assert!(matches!(st, HostStatus::Cont));
        assert_eq!((g, (r7, r8)), (357, *want));
    }
}

#[test]
fn query_rejections_each_alone() {
    let mut c = ctx();
    let a = A as u64;
    assert_eq!(query(1000, &[SELF, a, REQUEST_LEN_BOUND], &mut c).2, HUH);
    let (_, _, r7, r8) = query(1000, &[9, a, 5], &mut c);
    assert_eq!((r7, r8), (WHO, a));
    assert_eq!(query(1000, &[1 << 40, a, 5], &mut c).2, WHO);
    assert!(matches!(query(1000, &[SELF, 0x50000, 5], &mut c).0, HostStatus::Panic));
    assert!(matches!(query(642, &[SELF, a, 5], &mut c), (HostStatus::Oog, 0, _, _)));
}

// ---- solicit ----

fn solicit(gas: u64, r: &[u64], c: &mut AccCtx) -> (HostStatus, u64, u64) {
    let mut m = mem();
    let mut rr = regs(r);
    let (st, g) = host_solicit::<B, _>(gas, &mut rr, &mut m, SLOT, c);
    (st, g, rr[7])
}

#[test]
fn solicit_new_and_again() {
    let mut c = ctx();
    let a = A as u64;
    let (st, g, r) = solicit(3000, &[SELF, a, 5], &mut c);
    assert!(matches!(st, HostStatus::Cont));
    assert_eq!((g, r), (807, OK));
    assert_eq!(req(&c, 1, &H, 5), Some(vec![]));
    let me = c.x.state.accounts.get(&1).unwrap();
    assert_eq!((me.items, me.octets), (2, 86));
    assert!(c.x.modified.contains(&1));
    // [] cannot be solicited again
    assert_eq!(solicit(3000, &[SELF, a, 5], &mut c).2, HUH);
    // [p, q] becomes [p, q, t], footprint unchanged
    set_req(&mut c, 1, &H, 5, &[7, 8]);
    assert_eq!(solicit(3000, &[SELF, a, 5], &mut c).2, OK);
    assert_eq!(req(&c, 1, &H, 5), Some(vec![7, 8, SLOT]));
    let me = c.x.state.accounts.get(&1).unwrap();
    assert_eq!((me.items, me.octets), (2, 86));
    // [p] and [p, q, t] cannot
    for t in [&[7u32][..], &[7, 8, 9][..]] {
        set_req(&mut c, 1, &H, 5, t);
        assert_eq!(solicit(3000, &[SELF, a, 5], &mut c).2, HUH);
    }
    // a supervised service
    assert_eq!(solicit(3000, &[2, a, 5], &mut c).2, OK);
}

#[test]
fn solicit_rejections_each_alone() {
    let a = A as u64;
    let cases: &[(&[u64], u64)] = &[
        (&[SELF, a, REQUEST_LEN_BOUND], HUH), // z outside the request lengths
        (&[9, a, 5], WHO),                     // not a service
        (&[1 << 40, a, 5], WHO),               // not a service id
        (&[3, a, 5], HUH),                     // 1 may not modify 3
        (&[2, a, 2000], FULL),                 // a_t = 100 + 20 + 2081 > 1000 + 500
    ];
    for (r, want) in cases {
        let mut c = ctx();
        assert_eq!(solicit_k(3000, r, &mut c), ('c', 807, *want), "{r:?}");
        assert!(c.x.modified.as_slice().is_empty());
    }
    // the threshold is met exactly: 100 + 20 + 81 + z = 1500
    let mut c = ctx();
    assert_eq!(solicit(3000, &[2, a, 1299], &mut c).2, OK);
    let mut c = ctx();
    assert_eq!(solicit(3000, &[2, a, 1300], &mut c).2, FULL);
    // the footprint does not fit
    let mut c = ctx();
    c.x.state.accounts.get_mut(&1).unwrap().items = u32::MAX - 1;
    c.x.state.accounts.get_mut(&1).unwrap().gratis = u64::MAX;
    assert_eq!(solicit(3000, &[SELF, a, 5], &mut c).2, FULL);
    let mut c = ctx();
    assert!(matches!(solicit(3000, &[SELF, 0x50000, 5], &mut c).0, HostStatus::Panic));
    assert!(matches!(solicit(2192, &[SELF, a, 5], &mut c), (HostStatus::Oog, 0, _)));
    assert_eq!(req(&c, 1, &H, 5), None);
}

// ---- forget ----

fn forget(r: &[u64], c: &mut AccCtx) -> (HostStatus, u64, u64) {
    let mut m = mem();
    let mut rr = regs(r);
    let (st, g) = host_forget::<B, _>(4000, &mut rr, &mut m, SLOT, &params(), c);
    (st, g, rr[7])
}

#[test]
fn forget_each_history() {
    let a = A as u64;
    // SLOT - D = 68: y = 67 is old, 68 is not
    let mut c = ctx();
    set_req(&mut c, 1, &H, 5, &[]);
    assert_eq!(forget_k(&[SELF, a, 5], &mut c), ('c', 750, OK));
    assert_eq!(req(&c, 1, &H, 5), None);
    assert_eq!(c.x.state.accounts.get(&1).unwrap().items, 0);
    assert!(c.x.modified.contains(&1));

    let mut c = ctx();
    set_req(&mut c, 1, &H, 5, &[7]);
    assert_eq!(forget(&[SELF, a, 5], &mut c).2, OK);
    assert_eq!(req(&c, 1, &H, 5), Some(vec![7, SLOT]));

    let mut c = ctx();
    set_req(&mut c, 1, &H, 5, &[7, 67]);
    c.x.state.accounts.get_mut(&1).unwrap().preimages.insert(H, vec![1, 2, 3, 4, 5]);
    assert_eq!(forget(&[SELF, a, 5], &mut c).2, OK);
    assert_eq!(req(&c, 1, &H, 5), None);
    assert!(c.x.state.accounts.get(&1).unwrap().preimages.get(&H).is_none());

    let mut c = ctx();
    set_req(&mut c, 1, &H, 5, &[7, 67, 90]);
    assert_eq!(forget(&[SELF, a, 5], &mut c).2, OK);
    assert_eq!(req(&c, 1, &H, 5), Some(vec![90, SLOT]));

    let mut c = ctx();
    set_req(&mut c, 2, &H, 5, &[]);
    assert_eq!(forget(&[2, a, 5], &mut c).2, OK);
}

#[test]
fn forget_rejections_each_alone() {
    let a = A as u64;
    let cases: &[(&[u32], &[u64], u64)] = &[
        (&[], &[SELF, a, REQUEST_LEN_BOUND], HUH), // z outside the request lengths
        (&[], &[9, a, 5], WHO),                    // not a service
        (&[], &[1 << 40, a, 5], WHO),              // not a service id
        (&[7, 68], &[SELF, a, 5], HUH),            // [x, y] not yet expired
        (&[7, 68, 90], &[SELF, a, 5], HUH),        // [x, y, w] not yet expired
    ];
    for (t, r, want) in cases {
        let mut c = ctx();
        set_req(&mut c, 1, &H, 5, t);
        assert_eq!(forget_k(r, &mut c), ('c', 750, *want), "{r:?}");
        assert_eq!(req(&c, 1, &H, 5).as_deref(), Some(*t));
        assert!(c.x.modified.as_slice().is_empty());
    }
    // no request at all
    let mut c = ctx();
    assert_eq!(forget(&[SELF, a, 5], &mut c).2, HUH);
    // 1 may not modify 3, whose request could be forgotten
    let mut c = ctx();
    set_req(&mut c, 3, &H, 5, &[]);
    assert_eq!(forget(&[3, a, 5], &mut c).2, HUH);
    assert_eq!(req(&c, 3, &H, 5), Some(vec![]));
    let mut c = ctx();
    assert!(matches!(forget(&[SELF, 0x50000, 5], &mut c).0, HostStatus::Panic));
    let mut m = mem();
    let mut rr = regs(&[SELF, a, 5]);
    assert!(matches!(host_forget::<B, _>(3249, &mut rr, &mut m, SLOT, &params(), &mut c), (HostStatus::Oog, 0)));
}

// ---- provide ----

fn provide(r: &[u64], blob: &[u8], c: &mut AccCtx) -> (HostStatus, u64, u64) {
    let mut m = mem();
    jam_pvm::mem::write_n(&mut m, A, blob);
    let mut rr = regs(r);
    let (st, g) = host_provide::<B, _>(10_000, &mut rr, &mut m, c);
    (st, g, rr[7])
}

#[test]
fn provide_ok_keeps_order() {
    let a = A as u64;
    let mut c = ctx();
    for b in [&[3u8, 1][..], &[2u8, 9, 9][..], &[3u8][..]] {
        set_req(&mut c, 2, &B::hash256(b), b.len() as u32, &[]);
        set_req(&mut c, 1, &B::hash256(b), b.len() as u32, &[]);
    }
    assert_eq!(provide_k(&[2, a, 2], &[3, 1], &mut c), ('c', 10_000 - 3980 - mem_gas(2264, 2).unwrap(), OK));
    assert_eq!(provide(&[SELF, a, 3], &[2, 9, 9], &mut c).2, OK);
    assert_eq!(provide(&[2, a, 1], &[3], &mut c).2, OK);
    assert_eq!(provide(&[2, a, 3], &[2, 9, 9], &mut c).2, OK);
    let got: Vec<(u32, Vec<u8>)> = c.x.provisions.iter().map(|p| (p.service, p.blob.clone())).collect();
    assert_eq!(got, vec![(1, vec![2, 9, 9]), (2, vec![2, 9, 9]), (2, vec![3]), (2, vec![3, 1])]);
    assert!(c.x.modified.as_slice().is_empty());
}

#[test]
fn provide_rejections_each_alone() {
    let a = A as u64;
    let blob = [5u8, 6, 7];
    let h = B::hash256(&blob);
    let fresh = || {
        let mut c = ctx();
        set_req(&mut c, 2, &h, 3, &[]);
        c
    };
    let mut c = fresh();
    // z outside the request lengths (the charge for z comes first)
    let mut m = mem();
    let mut rr = regs(&[2, a, REQUEST_LEN_BOUND]);
    assert!(matches!(host_provide::<B, _>(u64::MAX, &mut rr, &mut m, &mut c).0, HostStatus::Cont));
    assert_eq!(rr[7], HUH);
    assert_eq!(provide(&[9, a, 3], &blob, &mut c).2, WHO); // not a service
    assert_eq!(provide(&[1 << 40, a, 3], &blob, &mut c).2, WHO); // not a service id
    assert_eq!(provide(&[SELF, a, 3], &blob, &mut c).2, HUH); // no request for (H(i), z) at 1
    assert_eq!(provide(&[2, a, 2], &blob, &mut c).2, HUH); // a different length z
    assert!(c.x.provisions.is_empty());
    let mut c = fresh();
    set_req(&mut c, 2, &h, 3, &[7]);
    assert_eq!(provide(&[2, a, 3], &blob, &mut c).2, HUH); // the request is not []
    let mut c = fresh();
    assert_eq!(provide(&[2, a, 3], &blob, &mut c).2, OK);
    assert_eq!(provide(&[2, a, 3], &blob, &mut c).2, HUH); // already provided
    assert_eq!(c.x.provisions.len(), 1);
    let mut c = fresh();
    let mut m = mem();
    let mut rr = regs(&[2, 0x50000, 3]);
    assert!(matches!(host_provide::<B, _>(10_000, &mut rr, &mut m, &mut c).0, HostStatus::Panic));
    let mut rr = regs(&[2, a, 3]);
    assert!(matches!(host_provide::<B, _>(3980 + mem_gas(2264, 3).unwrap() - 1, &mut rr, &mut m, &mut c), (HostStatus::Oog, 0)));
    assert!(c.x.provisions.is_empty());
}

fn solicit_k(gas: u64, r: &[u64], c: &mut AccCtx) -> (char, u64, u64) {
    let (st, g, x) = solicit(gas, r, c);
    (k(st), g, x)
}

fn forget_k(r: &[u64], c: &mut AccCtx) -> (char, u64, u64) {
    let (st, g, x) = forget(r, c);
    (k(st), g, x)
}

fn provide_k(r: &[u64], blob: &[u8], c: &mut AccCtx) -> (char, u64, u64) {
    let (st, g, x) = provide(r, blob, c);
    (k(st), g, x)
}

// ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

/// `ctx()` with service 2's footprint set so that its threshold a_t is `t` (gratis 0, items 0).
fn ctx_threshold2(t: u64) -> AccCtx {
    let mut c = ctx();
    c.x.state.accounts.get_mut(&2).unwrap().octets = t - 100;
    c
}

#[test]
fn transfer_service_id_bound() {
    // ids above 2^32 - 1 are WHO even when their low 32 bits name a service
    for r in [&[(1u64 << 32) + 2, 1, 0, 1, 0, 0][..], &[SELF, (1 << 32) + 2, 0, 1, 0, 0]] {
        let mut c = ctx();
        assert_eq!(transfer(1000, r, &mut c).2, WHO, "{r:?}");
    }
    // 2^32 - 1 is a service id, as source and as destination
    let mut c = ctx();
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    assert_eq!(transfer(1000, &[u32::MAX as u64, 1, 0, 1, 0, 0], &mut c).2, OK);
    assert_eq!(transfer(1000, &[SELF, u32::MAX as u64, 0, 1, 0, 0], &mut c).2, OK);
}

#[test]
fn transfer_mode_3_is_valid() {
    // 2 → 1, supervisor balance → supervisor balance; x_s = 1 is 2's effective supervisor
    let mut c = ctx();
    assert_eq!(transfer(1000, &[2, SELF, 3, 40, 0, 0], &mut c).2, OK);
    assert_eq!(bal(&c, 2), (1000, 460));
    assert_eq!(bal(&c, 1), (100_000, 40));
}

#[test]
fn transfer_memo_gas_bound_is_inclusive() {
    // l = 3's minimum memo gas (20) is enough
    let mut c = ctx();
    assert_eq!(transfer(1000, &[SELF, 3, 0, 1, 20, A as u64], &mut c).2, OK);
}

#[test]
fn transfer_cash_boundaries() {
    // the whole balance may be debited when a_t = 0 (gratis covers it)
    let mut c = ctx();
    c.x.state.accounts.get_mut(&2).unwrap().gratis = u64::MAX;
    assert_eq!(transfer(1000, &[2, SELF, 0, 1000, 0, 0], &mut c).2, OK);
    assert_eq!(bal(&c, 2), (0, 500));
    // likewise the whole supervisor balance (mode 1)
    let mut c = ctx();
    c.x.state.accounts.get_mut(&2).unwrap().gratis = u64::MAX;
    assert_eq!(transfer(1000, &[2, SELF, 1, 500, 0, 0], &mut c).2, OK);
    assert_eq!(bal(&c, 2), (1000, 0));
    // CASH compares b + b' (1000 + 500, less the debit) with a_t
    let mut c = ctx_threshold2(600);
    assert_eq!(transfer(1000, &[2, SELF, 0, 1, 0, 0], &mut c).2, OK); // 1499 ≥ 600
    let mut c = ctx_threshold2(1300);
    assert_eq!(transfer(1000, &[2, SELF, 1, 2, 0, 0], &mut c).2, OK); // 1498 ≥ 1300
    let mut c = ctx_threshold2(1100);
    assert_eq!(transfer(1000, &[2, SELF, 1, 450, 0, 0], &mut c).2, CASH); // 1050 < 1100
    // s = d with o = 0: the credit counts, so the sum is unchanged (1500 ≥ 1450)
    let mut c = ctx_threshold2(1450);
    assert_eq!(transfer(1000, &[2, 2, 1, 100, 0, 0], &mut c).2, OK);
    assert_eq!(bal(&c, 2), (1100, 400));
}

#[test]
fn query_service_id_bound() {
    let mut c = ctx();
    let a = A as u64;
    set_req(&mut c, 2, &H, 5, &[7]);
    let (_, _, r7, r8) = query(1000, &[(1 << 32) + 2, a, 5], &mut c);
    assert_eq!((r7, r8), (WHO, a));
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let (_, _, r7, _) = query(1000, &[u32::MAX as u64, a, 5], &mut c);
    assert_eq!(r7, 1 + (7 << 32));
}

#[test]
fn solicit_forget_provide_service_id_bound() {
    let a = A as u64;
    // above 2^32 - 1: WHO, though the low 32 bits name a service the call would otherwise succeed on
    let mut c = ctx();
    assert_eq!(solicit(3000, &[(1 << 32) + 1, a, 5], &mut c).2, WHO);
    set_req(&mut c, 1, &H, 5, &[]);
    assert_eq!(forget(&[(1 << 32) + 1, a, 5], &mut c).2, WHO);
    let blob = [5u8, 6, 7];
    set_req(&mut c, 2, &B::hash256(&blob), 3, &[]);
    assert_eq!(provide(&[(1 << 32) + 2, a, 3], &blob, &mut c).2, WHO);
    // 2^32 - 1 is a service id (a copy of 2, which 1 supervises)
    let mut c = ctx();
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let id = u32::MAX as u64;
    assert_eq!(solicit(3000, &[id, a, 5], &mut c).2, OK);
    assert_eq!(forget(&[id, a, 5], &mut c).2, OK);
    set_req(&mut c, u32::MAX, &B::hash256(&blob), 3, &[]);
    assert_eq!(provide(&[id, a, 3], &blob, &mut c).2, OK);
}
