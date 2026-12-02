use super::accumulate::*;
use super::general::{FULL, HUH, NONE, OK, WHO};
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
        created: 0,
        last_acc: 0,
        parent: 0,
    }
}

fn implications(id: u32, d: Accounts) -> Implications {
    Implications {
        id,
        state: PartialState {
            accounts: d,
            staging: Vec::new(),
            auth_queue: Vec::new(),
            manager: 0,
            assigners: Vec::new(),
            delegator: 0,
            registrar: 0,
            always_acc: SortedMap::empty(),
        },
        next_free: 0,
        xfers: Vec::new(),
        yield_: None,
        provisions: Vec::new(),
        modified: SortedSet::empty(),
    }
}

/// Service 1 (balance 1000) accumulating; service 2 (balance 1000) another service.
fn ctx() -> AccCtx {
    let mut d: Accounts = SortedMap::empty();
    d.insert(1, account(1000));
    d.insert(2, account(1000));
    AccCtx { x: implications(1, d), y: implications(1, SortedMap::empty()) }
}

/// Page 0x10000 read-write with the key "k" at 0x10000 and the value "value" at 0x10010.
fn mem() -> Memory {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, 0x10000, Perm::Write);
    jam_pvm::mem::write_n(&mut m, 0x10000, b"k");
    jam_pvm::mem::write_n(&mut m, 0x10010, b"value");
    m
}

fn write_regs(d: u64, vz: u64) -> [u64; 13] {
    let mut r = [0u64; 13];
    r[7] = d;
    r[8] = 0x10000;
    r[9] = 1;
    r[10] = 0x10010;
    r[11] = vz;
    r
}

fn get(c: &AccCtx, d: u32, k: &[u8]) -> Option<Vec<u8>> {
    c.x.state.accounts.get(&d).unwrap().storage_get::<B>(k).cloned()
}

#[test]
fn write_sets_then_replaces_then_deletes() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(u64::MAX, 5);
    let (s, g) = host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(g, 10_000 - 2442 - 4 - 2); // 𝒢(3358, 1) = 4, 𝒢(216, 5) = 2
    assert_eq!(r[7], NONE);
    assert_eq!(get(&c, 1, b"k"), Some(b"value".to_vec()));
    assert!(c.x.modified.contains(&1));
    let a = c.x.state.accounts.get(&1).unwrap();
    assert_eq!((a.items, a.octets), (1, 34 + 1 + 5));
    let mut r = write_regs(1, 3);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], 5);
    assert_eq!(get(&c, 1, b"k"), Some(b"val".to_vec()));
    let mut r = write_regs(1, 0);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], 3);
    assert_eq!(get(&c, 1, b"k"), None);
    let a = c.x.state.accounts.get(&1).unwrap();
    assert_eq!((a.items, a.octets), (0, 0));
}

#[test]
fn write_unknown_service_is_who() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(9, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    let mut r = write_regs(1 << 40, 5); // beyond service ids
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    assert!(c.x.modified.is_empty());
}

#[test]
fn write_other_service_is_huh() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(2, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], HUH);
    assert_eq!(get(&c, 2, b"k"), None);
}

#[test]
fn write_supervised_service_is_allowed() {
    let (mut c, mut m) = (ctx(), mem());
    // service 2 names 1 as supervisor, recorded with 1's creation slot (0)
    let mut a2 = account(1000);
    a2.supervisor = 1;
    c.x.state.accounts.insert(2, a2);
    let mut r = write_regs(2, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], NONE);
    assert_eq!(get(&c, 2, b"k"), Some(b"value".to_vec()));
    assert!(c.x.modified.contains(&2) && !c.x.modified.contains(&1));
}

#[test]
fn write_below_threshold_is_full() {
    let (mut c, mut m) = (ctx(), mem());
    // a_t after the write = 100 + 10 + 40 = 150 > 149
    c.x.state.accounts.insert(1, account(149));
    let mut r = write_regs(u64::MAX, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], FULL);
    assert_eq!(get(&c, 1, b"k"), None);
    // the supervisor balance counts too
    let mut a = account(100);
    a.supervisor_balance = 50;
    c.x.state.accounts.insert(1, a);
    let mut r = write_regs(u64::MAX, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], NONE);
}

#[test]
fn write_footprint_overflow_is_full() {
    let (mut c, mut m) = (ctx(), mem());
    let mut a = account(u64::MAX);
    a.items = u32::MAX; // one more item does not fit in ℕ_{2^32}
    a.gratis = u64::MAX;
    c.x.state.accounts.insert(1, a);
    let mut r = write_regs(u64::MAX, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], FULL);
    assert!(c.x.modified.is_empty());
}

#[test]
fn write_unreadable_key_or_value_panics() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(u64::MAX, 5);
    r[8] = 0x30000;
    let (s, _) = host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Panic));
    let mut r = write_regs(u64::MAX, 5);
    r[10] = 0x30000;
    let (s, _) = host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Panic));
    assert_eq!(get(&c, 1, b"k"), None);
}

#[test]
fn write_out_of_gas() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(u64::MAX, 5);
    let (s, g) = host_write::<B, _>(2447, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
    assert_eq!(r[7], u64::MAX);
    // 𝒢(3358, 2^64 - 1) ≥ 2^64: out of gas, not an overflow
    let mut r = write_regs(u64::MAX, 5);
    r[9] = u64::MAX;
    let (s, _) = host_write::<B, _>(u64::MAX, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Oog));
}

#[test]
fn checkpoint_copies_x_into_y() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs(u64::MAX, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    let mut r = [0u64; 13];
    let (s, g) = host_checkpoint(1000, &mut r, &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!((g, r[7]), (897, 897));
    assert_eq!(c.y.state.accounts.get(&1).unwrap().storage_get::<B>(b"k"), Some(&b"value".to_vec()));
    assert!(c.y.modified.contains(&1));
    let (s, g) = host_checkpoint(102, &mut r, &mut c);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!((g, r[7]), (0, 897));
}

#[test]
fn yield_sets_the_hash() {
    let (mut c, mut m) = (ctx(), mem());
    let h = [5u8; 32];
    jam_pvm::mem::write_n(&mut m, 0x10100, &h);
    let mut r = [0u64; 13];
    r[7] = 0x10100;
    let (s, g) = host_yield(1000, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!((g, r[7]), (902, OK));
    assert_eq!(c.x.yield_, Some(h));
    assert_eq!(c.y.yield_, None);
}

#[test]
fn yield_unreadable_panics() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = [0u64; 13];
    r[7] = 0x10ff0; // runs off the page
    let (s, _) = host_yield(1000, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Panic));
    assert_eq!(c.x.yield_, None);
    let (s, g) = host_yield(97, &mut r, &mut m, &mut c);
    assert!(matches!(s, HostStatus::Oog) && g == 0);
}

// ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

#[test]
fn write_service_id_bound() {
    let (mut c, mut m) = (ctx(), mem());
    let mut r = write_regs((1 << 32) + 1, 5); // low bits name 1 itself
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], WHO);
    let mut a = account(1000);
    a.supervisor = 1;
    c.x.state.accounts.insert(u32::MAX, a);
    let mut r = write_regs(u32::MAX as u64, 5);
    host_write::<B, _>(10_000, &mut r, &mut m, &mut c);
    assert_eq!(r[7], NONE);
    assert_eq!(get(&c, u32::MAX, b"k"), Some(b"value".to_vec()));
}

#[test]
fn mul_gas_bound() {
    assert_eq!(mul_gas(2, u64::MAX / 2), Some(u64::MAX - 1));
    assert_eq!(mul_gas(2, u64::MAX / 2 + 1), None);
    assert_eq!(mul_gas(0, u64::MAX), Some(0));
    assert_eq!(mul_gas(3, 5), Some(15));
}

#[test]
fn maps_equal_compares_keys_and_values() {
    let m = |kv: &[(u32, u64)]| {
        let mut s: SortedMap<u32, u64> = SortedMap::empty();
        for (k, v) in kv {
            s.insert(*k, *v);
        }
        s
    };
    assert!(maps_equal(&m(&[]), &m(&[])));
    assert!(maps_equal(&m(&[(1, 2), (3, 4)]), &m(&[(1, 2), (3, 4)])));
    assert!(!maps_equal(&m(&[(1, 2), (3, 4)]), &m(&[(1, 2), (3, 5)])));
    assert!(!maps_equal(&m(&[(1, 2), (3, 4)]), &m(&[(1, 2), (5, 4)])));
    assert!(!maps_equal(&m(&[(1, 2)]), &m(&[(1, 2), (3, 4)])));
}

#[test]
fn assigners_ok_each_core() {
    // unchanged, or changed by its holder (7); cores beyond the vectors read 0
    assert!(assigners_ok(&[1, 2], &[1, 2], 2, 7));
    assert!(assigners_ok(&[1, 9], &[1, 7], 2, 7));
    assert!(!assigners_ok(&[1, 9], &[1, 2], 2, 7));
    assert!(!assigners_ok(&[9, 2], &[1, 2], 2, 7));
    // only the first `cores` entries count
    assert!(assigners_ok(&[1, 9], &[1, 2], 1, 7));
    assert!(!assigners_ok(&[1, 2, 5], &[1, 2], 3, 7));
    assert!(assigners_ok(&[1, 2, 5], &[1, 2], 3, 0));
}
