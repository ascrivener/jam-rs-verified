//! Tests for `new`, `upgrade`, `supervisor` and `eject`: each rejection path caught alone.

use super::accumulate::*;
use super::general::{CASH, FULL, HUH, OK, WHO};
use crate::ctx::{AccCtx, Implications, PartialState};
use jam_account::{Accounts, ServiceAccount};
use jam_collections::{SortedMap, SortedSet};
use jam_pvm::mem::Mem;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::psi_h::HostStatus;

type B = jam_hash::Blake2b;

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

/// Service 1 (balance 100000) accumulating; service 2 (balance 1000) supervised by 1;
/// service 3 (balance 1000) on its own. Manager and registrar are 1; next free id 70000.
fn ctx() -> AccCtx {
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, account(100_000));
    let mut a2 = account(1000);
    a2.supervisor = 1;
    a2.supervisor_created = 3;
    a2.supervisor_balance = 500;
    d.insert(2, a2);
    d.insert(3, account(1000));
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

fn mem() -> Memory {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, A, Perm::Write);
    m
}

/// The 60 octets of `new` at `A`: code hash 9…, length `l`, gas limits 5 and 6, gratis `f`.
fn new_mem(l: u32, f: u64) -> Memory {
    let mut m = mem();
    let mut e = vec![9u8; 32];
    e.extend_from_slice(&l.to_le_bytes());
    e.extend_from_slice(&5u64.to_le_bytes());
    e.extend_from_slice(&6u64.to_le_bytes());
    e.extend_from_slice(&f.to_le_bytes());
    jam_pvm::mem::write_n(&mut m, A, &e);
    m
}

fn regs(r7: u64, r8: u64, r9: u64, r10: u64) -> [u64; 13] {
    let mut r = [0u64; 13];
    r[7] = r7;
    r[8] = r8;
    r[9] = r9;
    r[10] = r10;
    r
}

// ---- upgrade ----

#[test]
fn upgrade_ok_sets_hash_and_limits() {
    let mut c = ctx();
    let mut m = mem();
    jam_pvm::mem::write_n(&mut m, A, &[4u8; 32]);
    let mut r = regs(2, A as u64, 11, 12);
    assert!(matches!(host_upgrade(10_000, &mut r, &mut m, &mut c).0, HostStatus::Cont));
    assert_eq!(r[7], OK);
    let a = c.x.state.accounts.get(&2).unwrap();
    assert_eq!((a.code_hash, a.min_acc_gas, a.min_memo_gas), ([4u8; 32], 11, 12));
    assert!(c.x.modified.contains(&2));
}

#[test]
fn upgrade_who_huh_panic_oog() {
    let mut m = mem();
    let mut c = ctx();
    let mut r = regs(9, A as u64, 0, 0);
    host_upgrade(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    let mut r = regs(1 << 40, A as u64, 0, 0);
    host_upgrade(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    let mut r = regs(3, A as u64, 0, 0); // 3 is neither 1 nor supervised by 1
    host_upgrade(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], HUH);
    let mut r = regs(2, 0x50000, 0, 0);
    assert!(matches!(host_upgrade(10_000, &mut r, &mut m, &mut c).0, HostStatus::Panic));
    let mut r = regs(2, A as u64, 0, 0);
    assert!(matches!(host_upgrade(1027, &mut r, &mut m, &mut c), (HostStatus::Oog, 0)));
    assert!(c.x.modified.as_slice().is_empty());
}

// ---- supervisor ----

#[test]
fn supervisor_ok_and_rejections() {
    let mut c = ctx();
    let mut r = regs(2, 3, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], OK);
    let a = c.x.state.accounts.get(&2).unwrap();
    assert_eq!((a.supervisor, a.supervisor_created), (3, 3));
    let mut c = ctx();
    let mut r = regs(9, 3, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], WHO); // d absent
    let mut r = regs(2, 9, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], WHO); // u absent
    let mut r = regs(3, 1, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], HUH); // 1 is not 3's effective supervisor
    assert!(c.x.modified.as_slice().is_empty());
}

// ---- new ----

#[test]
fn new_public_id_from_balance() {
    let mut c = ctx();
    let mut m = new_mem(10, 0);
    let mut r = regs(u64::MAX, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
    let t = 100 + 10 * 2 + 81 + 10;
    let a = c.x.state.accounts.get(&70_000).unwrap();
    assert_eq!((a.balance, a.supervisor_balance, a.items, a.octets, a.created, a.supervisor), (t, 0, 2, 91, 8, 1));
    assert_eq!(c.x.state.accounts.get(&1).unwrap().balance, 100_000 - t);
    assert!(c.x.next_free != 70_000);
    assert!(c.x.modified.contains(&1));
}

#[test]
fn new_registrar_id_and_full() {
    let mut c = ctx();
    let mut m = new_mem(10, 0);
    let mut r = regs(u64::MAX, 40, 2, A as u64); // registrar picks 40; mode 2 lands in supervisor balance
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 40);
    assert_eq!(c.x.state.accounts.get(&40).unwrap().supervisor_balance, 211);
    assert_eq!(c.x.next_free, 70_000);
    let mut r = regs(u64::MAX, 2, 0, A as u64); // 2 is taken
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], FULL);
}

#[test]
fn new_rejections_each_alone() {
    let run = |m: &mut Memory, r7: u64, mode: u64, c: &mut AccCtx| {
        let mut r = regs(r7, 1 << 20, mode, A as u64);
        host_new::<B, _>(10_000, &mut r, m, 8, c);
        r[7]
    };
    let mut c = ctx();
    assert_eq!(run(&mut new_mem(u32::MAX - 1, 0), u64::MAX, 0, &mut c), HUH); // l too large
    assert_eq!(run(&mut new_mem(10, 0), 9, 0, &mut c), WHO); // payer absent
    assert_eq!(run(&mut new_mem(10, 0), u64::MAX, 4, &mut c), HUH); // bad mode
    assert_eq!(run(&mut new_mem(10, 0), 3, 0, &mut c), HUH); // may not modify 3
    assert_eq!(run(&mut new_mem(10, 0), 3, 1, &mut c), HUH); // not 3's supervisor
    c.x.state.manager = 7;
    assert_eq!(run(&mut new_mem(10, 5), u64::MAX, 0, &mut c), HUH); // gratis from a non-manager
    assert!(c.x.state.accounts.get(&70_000).is_none());
}

#[test]
fn new_cash_alone() {
    let mut c = ctx();
    c.x.state.accounts.get_mut(&2).unwrap().balance = 100; // below a_t = 211
    let mut m = new_mem(10, 0);
    let mut r = regs(2, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], CASH);
    let mut r = regs(2, 1 << 20, 1, A as u64); // from supervisor balance 500 ≥ 211: allowed
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
}

#[test]
fn check_id_skips_taken() {
    let mut d: Accounts = SortedMap::empty();
    d.insert(65_536, account(0));
    d.insert(65_537, account(0));
    assert_eq!(check_id(&d, 3, 65_536), 65_538);
    assert_eq!(check_id(&d, 1, 65_536), 65_537);
    assert_eq!(check_id(&d, 0, 65_536), 65_536);
}

// ---- eject ----

#[test]
fn eject_ok_credits_and_removes() {
    let mut c = ctx();
    let mut r = regs(2, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], OK);
    assert!(c.x.state.accounts.get(&2).is_none());
    assert_eq!(c.x.state.accounts.get(&1).unwrap().balance, 100_000 + 1000 + 500);
    assert!(c.x.modified.contains(&1) && c.x.modified.contains(&2));
}

#[test]
fn eject_rejections_each_alone() {
    let mut c = ctx();
    let mut r = regs(9, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], WHO);
    let mut r = regs(1, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], HUH); // d = x_s
    let mut r = regs(3, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], HUH); // not 3's supervisor
    let mut r = regs(2, 0, 0, 0);
    host_eject(10_000, &mut r, 3, &mut c);
    assert_eq!(r[7], HUH); // created in this slot
    c.x.state.accounts.get_mut(&2).unwrap().items = 2;
    let mut r = regs(2, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], HUH); // still has items
    assert!(c.x.modified.as_slice().is_empty());
    assert!(matches!(host_eject(457, &mut regs(2, 0, 0, 0), 8, &mut c), (HostStatus::Oog, 0)));
}

// Mutation triage (docs/audits/2026-12-mutation-triage.md): a service id above 2^32 - 1 is WHO even
// when its low 32 bits name a service, and 2^32 - 1 itself is a service id.

#[test]
fn eject_service_id_bound() {
    let mut c = ctx();
    let mut r = regs((1 << 32) + 2, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], WHO);
    assert!(c.x.state.accounts.get(&2).is_some());
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let mut r = regs(u32::MAX as u64, 0, 0, 0);
    host_eject(10_000, &mut r, 8, &mut c);
    assert_eq!(r[7], OK);
    assert!(c.x.state.accounts.get(&u32::MAX).is_none());
}

#[test]
fn supervisor_service_id_bound() {
    // either id above 2^32 - 1 is WHO, though its low bits name a service
    for (d, u) in [((1u64 << 32) + 2, 3u64), (2, (1 << 32) + 3)] {
        let mut c = ctx();
        let mut r = regs(d, u, 0, 0);
        host_supervisor(10_000, &mut r, &mut c);
        assert_eq!(r[7], WHO, "{d} {u}");
    }
    // 2^32 - 1 is a service id, as d and as u
    let mut c = ctx();
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let mut r = regs(u32::MAX as u64, 3, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], OK);
    let mut r = regs(2, u32::MAX as u64, 0, 0);
    host_supervisor(10_000, &mut r, &mut c);
    assert_eq!(r[7], OK);
    assert_eq!(c.x.state.accounts.get(&2).unwrap().supervisor, u32::MAX);
}

/// The range of public ids: [S, 2^32 - 2^8), S = 2^16.
const PUB_MOD: u64 = (1u64 << 32) - (1 << 8) - 65_536;

#[test]
fn check_id_wraps_and_bounds() {
    let top = 65_536 + PUB_MOD - 1; // the last public id
    let mut d: Accounts = SortedMap::empty();
    d.insert(top as u32, account(0));
    assert_eq!(check_id(&d, 1, top), 65_536);
    // 2^32 - 1 is an id; anything above 2^32 - 1 never is
    d.insert(u32::MAX, account(0));
    assert_eq!(check_id(&d, 1, u32::MAX as u64), 65_536 + (u32::MAX as u64 - 65_536 + 1) % PUB_MOD);
    d.insert(5, account(0));
    assert_eq!(check_id(&d, 1, (1 << 32) + 5), (1 << 32) + 5);
}

#[test]
fn new_sets_next_free_and_supervisor_created() {
    let mut c = ctx();
    let mut m = new_mem(10, 0);
    let mut r = regs(u64::MAX, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
    // i* = S + (70000 - S + 42) mod (2^32 - S - 2^8), then the first free id from there
    assert_eq!(c.x.next_free, 70_042);
    let a = c.x.state.accounts.get(&70_000).unwrap();
    assert_eq!((a.supervisor, a.supervisor_created, a.parent), (1, 3, 1));
    // next_free near the top wraps to the bottom of the public range
    let mut c = ctx();
    c.x.next_free = (65_536 + PUB_MOD - 10) as u32;
    let mut r = regs(u64::MAX, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(c.x.next_free, 65_536 + 32);
}

#[test]
fn new_mode_3_and_registrar_bound() {
    // mode 3: from 2's supervisor balance into the new account's supervisor balance
    let mut c = ctx();
    let mut m = new_mem(10, 0);
    let mut r = regs(2, 1 << 20, 3, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
    assert_eq!(c.x.state.accounts.get(&70_000).unwrap().supervisor_balance, 211);
    assert_eq!(c.x.state.accounts.get(&2).unwrap().supervisor_balance, 500 - 211);
    // the registrar's i = S is public, not a protected pick
    let mut c = ctx();
    let mut r = regs(u64::MAX, 65_536, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
    // payer id above 2^32 - 1 is WHO; 2^32 - 1 is a payer
    let mut c = ctx();
    let mut r = regs((1 << 32) + 2, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], WHO);
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let mut r = regs(u32::MAX as u64, 1 << 20, 0, A as u64);
    host_new::<B, _>(10_000, &mut r, &mut m, 8, &mut c);
    assert_eq!(r[7], 70_000);
}

#[test]
fn new_pay_boundaries() {
    // a_t of the new account is 211; the payer is 2 (balance 1000, supervisor balance 500)
    let run = |c: &mut AccCtx, mode: u64| {
        let mut m = new_mem(10, 0);
        let mut r = regs(2, 1 << 20, mode, A as u64);
        host_new::<B, _>(10_000, &mut r, &mut m, 8, c);
        r[7]
    };
    // the whole balance or supervisor balance may pay when the payer's own a_t is 0
    let mut c = ctx();
    { let a = c.x.state.accounts.get_mut(&2).unwrap(); a.gratis = u64::MAX; a.balance = 211; }
    assert_eq!(run(&mut c, 0), 70_000);
    let mut c = ctx();
    { let a = c.x.state.accounts.get_mut(&2).unwrap(); a.gratis = u64::MAX; a.supervisor_balance = 211; }
    assert_eq!(run(&mut c, 1), 70_000);
    // a supervisor balance short of 211 is CASH
    let mut c = ctx();
    c.x.state.accounts.get_mut(&2).unwrap().supervisor_balance = 100;
    assert_eq!(run(&mut c, 1), CASH);
    // after paying 211 from the supervisor balance, 1000 + 289 = 1289 is compared with the payer's a_t
    for (at, want) in [(1200u64, 70_000u64), (1289, 70_000), (1290, CASH), (1500, CASH)] {
        let mut c = ctx();
        c.x.state.accounts.get_mut(&2).unwrap().octets = at - 100;
        assert_eq!(run(&mut c, 1), want, "a_t = {at}");
    }
}

#[test]
fn upgrade_service_id_bound() {
    let mut m = mem();
    jam_pvm::mem::write_n(&mut m, A, &[4u8; 32]);
    let mut c = ctx();
    let mut r = regs((1 << 32) + 2, A as u64, 11, 12);
    host_upgrade(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    let a2 = c.x.state.accounts.get(&2).unwrap().clone();
    c.x.state.accounts.insert(u32::MAX, a2);
    let mut r = regs(u32::MAX as u64, A as u64, 11, 12);
    host_upgrade(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], OK);
    assert_eq!(c.x.state.accounts.get(&u32::MAX).unwrap().code_hash, [4u8; 32]);
}
