use super::general::*;
use jam_account::{Accounts, ServiceAccount};
use jam_hash::Blake2b256;
use jam_collections::SortedMap;
use jam_pvm::mem::Mem;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::psi_h::HostStatus;
use jam_work::{AccumulateInput, Params};

type B = jam_hash::Blake2b;

fn account() -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items: 0,
        octets: 0,
        gratis: 0,
        code_hash: [7; 32],
        balance: 1000,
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

fn params() -> Params {
    Params {
        item_deposit: 10, byte_deposit: 1, base_deposit: 100, core_count: 2, expunge_period: 32,
        epoch_len: 12, report_acc_gas: 1, package_auth_gas: 1, package_ref_gas: 1, block_acc_gas: 1,
        recent_history_len: 8, max_package_items: 16, max_report_deps: 8, max_block_tickets: 3,
        max_lookup_anchor_age: 24, auth_pool_size: 8, slot_seconds: 6, auth_queue_size: 80,
        rotation_period: 4, max_package_xts: 128, assurance_timeout: 5, max_auth_code_size: 1,
        max_input_size: 1, max_service_code_size: 1, max_package_imports: 1, max_report_var_size: 1,
        memo_size: 128, max_package_exports: 1, epoch_tail_start: 10,
    }
}

/// Pages 0x10000.. read-write, 0x20000.. read-only.
fn mem() -> Memory {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, 0x10000, Perm::Write);
    Mem::set_page(&mut m, 0x11000, Perm::Write);
    Mem::set_page(&mut m, 0x20000, Perm::Read);
    m
}

fn read(m: &Memory, a: u32, n: usize) -> Vec<u8> {
    (0..n).map(|k| Mem::read(m, a + k as u32)).collect()
}

#[test]
fn mem_gas_is_ceiling() {
    assert_eq!(mem_gas(96, 0), Some(0));
    assert_eq!(mem_gas(96, 1), Some(1));
    assert_eq!(mem_gas(96, 1024), Some(96));
    assert_eq!(mem_gas(96, 1025), Some(97));
    assert_eq!(mem_gas(400, u64::MAX), Some(((400u128 * u64::MAX as u128 + 1023) / 1024) as u64));
    assert_eq!(mem_gas(0, u64::MAX), Some(0));
}

#[test]
fn mem_gas_beyond_u64_is_none() {
    // ⌈1736 ℓ / 1024⌉ for ℓ = 2^64 - 1 is about 1.7 · 2^64
    assert_eq!(mem_gas(1736, u64::MAX), None);
    // the largest ℓ with 𝒢(1736, ℓ) < 2^64, and the next one
    let lim = ((1u128 << 64) * 1024 / 1736) as u64; // 1736·lim/1024 < 2^64 ≤ 1736·(lim+1)/1024 up to the ceiling
    let fits = |x: u64| (1736u128 * x as u128 + 1023) / 1024 < (1u128 << 64);
    let mut x = lim - 2;
    while fits(x + 1) {
        x += 1;
    }
    assert!(mem_gas(1736, x).is_some() && mem_gas(1736, x + 1).is_none());
    assert_eq!(mem_gas(1736, x), Some(((1736u128 * x as u128 + 1023) / 1024) as u64));
}

#[test]
fn ranges() {
    let m = mem();
    assert!(range_readable(&m, 0x10ffe, 4)); // spans two writable pages
    assert!(range_readable(&m, 0x20000, 10));
    assert!(!range_writable(&m, 0x20000, 10)); // read-only
    assert!(!range_readable(&m, 0x12fff, 2)); // runs off the mapped pages
    assert!(range_readable(&m, 0, 0) && range_writable(&m, u64::MAX, 0)); // empty range
    assert!(!range_readable(&m, (1 << 32) - 1, 2)); // past 2^32
}

#[test]
fn gas_reports_and_charges() {
    let mut r = [0u64; 13];
    assert!(matches!(host_gas(100, &mut r), (HostStatus::Cont, 52)));
    assert_eq!(r[7], 52);
}

#[test]
fn gas_out_of_gas() {
    let mut r = [5u64; 13];
    assert!(matches!(host_gas(47, &mut r), (HostStatus::Oog, 0)));
    assert_eq!(r[7], 5);
}

#[test]
fn fetch_params_and_entropy() {
    let mut m = mem();
    let mut r = [0u64; 13];
    r[7] = 0x10000; // o
    r[8] = 0; // f
    r[9] = 1000; // z
    r[10] = 0; // case 0: parameters
    let (s, g) = host_fetch(10_000, &mut r, &mut m, &params(), &[9; 32], &[]);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(g, 10_000 - 390);
    assert_eq!(r[7], 122);
    let mut want = Vec::new();
    params().encode(&mut want);
    assert_eq!(read(&m, 0x10000, 122), want);
    r[7] = 0x10000;
    r[8] = 30; // offset into the value
    r[9] = 1;
    r[10] = 1; // entropy
    host_fetch(10_000, &mut r, &mut m, &params(), &[1, 2, 3], &[]);
    assert_eq!(r[7], 3);
    assert_eq!(read(&m, 0x10000, 1), vec![want[0]]); // f = min(30, 3) = 3, l = 0: nothing written
}

#[test]
fn fetch_unknown_case_is_none() {
    let mut m = mem();
    let mut r = [0u64; 13];
    r[7] = 0x20000; // read-only, but l = 0 so no panic
    r[10] = 7;
    let (s, _) = host_fetch(10_000, &mut r, &mut m, &params(), &[], &[]);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], NONE);
}

#[test]
fn fetch_unwritable_output_panics() {
    let mut m = mem();
    let mut r = [0u64; 13];
    r[7] = 0x20000; // read-only
    r[9] = 4;
    r[10] = 1;
    let (s, g) = host_fetch(10_000, &mut r, &mut m, &params(), &[1, 2, 3, 4], &[]);
    assert!(matches!(s, HostStatus::Panic));
    assert_eq!(g, 10_000 - 103);
}

#[test]
fn fetch_out_of_gas_on_length_charge() {
    let mut m = mem();
    let mut r = [0u64; 13];
    r[9] = 1 << 30; // 𝒢(96, 2^30) = 96·2^20 > 10_000
    r[10] = 2;
    let (s, g) = host_fetch(10_000, &mut r, &mut m, &params(), &[], &[]);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
}

#[test]
fn lookup_finds_preimage() {
    let mut m = mem();
    let mut a = account();
    let h = B::hash256(b"code");
    a.preimages.insert(h, b"code".to_vec());
    jam_pvm::mem::write_n(&mut m, 0x10000, &h);
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[7] = u64::MAX; // self
    r[8] = 0x10000;
    r[9] = 0x11000;
    r[11] = 10;
    let (s, _) = host_lookup(10_000, &mut r, &mut m, &a, &d);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], 4);
    assert_eq!(read(&m, 0x11000, 4), b"code".to_vec());
}

#[test]
fn lookup_unreadable_hash_panics() {
    let mut m = mem();
    let a = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[7] = u64::MAX;
    r[8] = 0x30000; // unmapped
    let (s, _) = host_lookup(10_000, &mut r, &mut m, &a, &d);
    assert!(matches!(s, HostStatus::Panic));
}

#[test]
fn lookup_unknown_service_is_none() {
    let mut m = mem();
    let a = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[7] = 5; // no such service
    r[8] = 0x10000;
    let (s, _) = host_lookup(10_000, &mut r, &mut m, &a, &d);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], NONE);
    r[7] = 1 << 40; // beyond service ids
    r[8] = 0x10000;
    host_lookup(10_000, &mut r, &mut m, &a, &d);
    assert_eq!(r[7], NONE);
}

#[test]
fn read_storage() {
    let mut m = mem();
    let mut a = account();
    assert!(a.storage_write::<B>(b"k", b"value"));
    let mut d: Accounts = SortedMap::empty();
    d.insert(3, a);
    let this = account();
    jam_pvm::mem::write_n(&mut m, 0x10000, b"k");
    let mut r = [0u64; 13];
    r[7] = 3;
    r[8] = 0x10000;
    r[9] = 1;
    r[10] = 0x11000;
    r[11] = 1;
    r[12] = 3;
    let (s, _) = host_read::<B, _>(10_000, &mut r, &mut m, &this, &d);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], 5);
    assert_eq!(read(&m, 0x11000, 3), b"alu".to_vec());
}

#[test]
fn read_unreadable_key_panics() {
    let mut m = mem();
    let this = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[7] = u64::MAX;
    r[8] = 0x30000;
    r[9] = 1;
    let (s, _) = host_read::<B, _>(10_000, &mut r, &mut m, &this, &d);
    assert!(matches!(s, HostStatus::Panic));
}

#[test]
fn read_out_of_gas() {
    let mut m = mem();
    let this = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    let (s, g) = host_read::<B, _>(2406, &mut r, &mut m, &this, &d);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
}

#[test]
fn read_huge_key_length_is_out_of_gas() {
    // 𝒢(1736, φ_9) ≥ 2^64: out of gas, not an overflow
    let mut m = mem();
    let this = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[9] = u64::MAX;
    let (s, g) = host_read::<B, _>(u64::MAX, &mut r, &mut m, &this, &d);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
}

#[test]
fn info_encodes_account() {
    let mut m = mem();
    let this = account();
    let d: Accounts = SortedMap::empty();
    let mut r = [0u64; 13];
    r[7] = u64::MAX;
    r[8] = 0x10000;
    r[10] = 200;
    let (s, g) = host_info(10_000, &mut r, &mut m, &this, &d);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(g, 10_000 - 703);
    let v = info_value(&this);
    assert_eq!(r[7], v.len() as u64);
    assert_eq!(v.len(), 32 + 4 + 4 + 8 * 6 + 4 + 8 + 4 * 3);
    assert_eq!(read(&m, 0x10000, v.len()), v);
    // a_t = 100 for the empty account
    assert_eq!(&v[56..64], &100u64.to_le_bytes());
}

#[test]
fn info_out_of_gas() {
    let mut m = mem();
    let mut r = [0u64; 13];
    let (s, g) = host_info(702, &mut r, &mut m, &account(), &SortedMap::empty());
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
}

#[test]
fn grow_heap_grows_and_charges() {
    let mut m = Memory::empty();
    let code: [u8; 0] = []; // does not parse: a = 32, b from an empty stack
    let (a, b) = heap_bounds(&code);
    assert_eq!(a, 32);
    // (2^32 - 3 Z_Z - Z_I) / Z_P (mutation triage: pins Z_I)
    assert_eq!(b, ((1u64 << 32) - 3 * 65536 - (1 << 24)) / 4096);
    let mut r = [0u64; 13];
    r[7] = a + 3;
    let (s, g) = host_grow_heap(10_000, &mut r, &mut m, &code);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], a + 3);
    assert_eq!(g, 10_000 - (275 + 3 * 121));
    assert!(Mem::writable(&m, (a * 4096) as u32) && Mem::writable(&m, ((a + 2) * 4096) as u32));
    assert!(!Mem::writable(&m, ((a + 3) * 4096) as u32));
    // no growth below the top or beyond b: φ'_7 = h, charged 𝖬_♊,c
    r[7] = 1;
    let (_, g) = host_grow_heap(10_000, &mut r, &mut m, &code);
    assert_eq!(r[7], a + 3);
    assert_eq!(g, 10_000 - 275);
    r[7] = b + 1;
    host_grow_heap(10_000, &mut r, &mut m, &code);
    assert_eq!(r[7], a + 3);
}

#[test]
fn grow_heap_out_of_gas() {
    let mut m = Memory::empty();
    let mut r = [0u64; 13];
    r[7] = 40;
    let (s, g) = host_grow_heap(274, &mut r, &mut m, &[]);
    assert!(matches!(s, HostStatus::Oog));
    assert_eq!(g, 0);
    assert_eq!(r[7], 40);
    assert!(!Mem::writable(&m, 32 * 4096));
}

/// The host-call result constants of GP Appendix B, written out (mutation triage: tests elsewhere
/// compare against the constants themselves, so a wrong constant would go unnoticed).
#[test]
fn result_constants() {
    let m = u64::MAX;
    assert_eq!([NONE, WHAT, OOB, WHO, FULL, CORE, CASH, LOW, HUH, OK], [m, m - 1, m - 2, m - 3, m - 4, m - 5, m - 6, m - 7, m - 8, 0]);
    assert_eq!(WHAT, 0xFFFF_FFFF_FFFF_FFFE);
    assert_eq!(HUH, 0xFFFF_FFFF_FFFF_FFF7);
}

// ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

#[test]
fn add_gas_and_charge_at_the_bounds() {
    assert_eq!(add_gas(1, Some(u64::MAX - 1)), Some(u64::MAX));
    assert_eq!(add_gas(2, Some(u64::MAX - 1)), None);
    assert_eq!(add_gas(5, Some(7)), Some(12));
    assert_eq!(add_gas(5, None), None);
    assert_eq!(charge(10, Some(10)), Some(0));
    assert_eq!(charge(9, Some(10)), None);
    assert_eq!(charge(10, None), None);
}

#[test]
fn ranges_at_2_32() {
    let mut m = Memory::empty();
    Mem::set_page(&mut m, 0xffff_f000, Perm::Write);
    // the last page: [2^32 - 4096, 2^32) is in range, one octet more is not
    assert!(range_readable(&m, 0xffff_f000, 4096));
    assert!(!range_readable(&m, 0xffff_f000, 4097));
    assert!(range_readable(&m, 0xffff_fff0, 16));
    // a start of exactly 2^32 with n > 0 is out of range (as is anything past it)
    assert!(!range_readable(&m, 1 << 32, 1));
    assert!(range_readable(&m, 1 << 32, 0));
    assert!(!range_readable(&m, (1 << 32) + 1, 1));
    // n alone beyond 2^32 - a
    assert!(!range_readable(&m, 0xffff_f000, 1 << 32));
    // the last page of a range is checked: [0x10000, 0x12000) needs pages 0x10 and 0x11 only
    let m = mem();
    assert!(range_writable(&m, 0x10000, 0x2000));
    assert!(!range_writable(&m, 0x10000, 0x2001));
    assert_eq!(read_mem(&m, 0x11ff0, 16).map(|v| v.len()), Some(16));
    assert_eq!(read_mem(&m, 0x11ff0, 17), None);
}

#[test]
fn write_value_offset_and_length_clamps() {
    let v: &[u8] = &[1, 2, 3, 4];
    // f0 = |v|: nothing to write, so even a read-only o does not panic
    let mut m = mem();
    let mut r = [0u64; 13];
    let (s, _) = write_value(7, &mut r, &mut m, Some(v), 0x20000, 4, 10);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(r[7], 4);
    // f0 = |v| - 1 and z = 1: writes the last octet
    let (s, _) = write_value(7, &mut r, &mut m, Some(v), 0x10000, 3, 1);
    assert!(matches!(s, HostStatus::Cont));
    assert_eq!(read(&m, 0x10000, 2), vec![4, 0]);
    // z = |v| - f exactly: the whole tail; z larger is clamped to it
    let (_, _) = write_value(7, &mut r, &mut m, Some(v), 0x10000, 1, 3);
    assert_eq!(read(&m, 0x10000, 4), vec![2, 3, 4, 0]);
    let (_, _) = write_value(7, &mut r, &mut m, Some(v), 0x10100, 1, 9);
    assert_eq!(read(&m, 0x10100, 4), vec![2, 3, 4, 0]);
    // z = 2 below |v| - f = 3: two octets only
    let (_, _) = write_value(7, &mut r, &mut m, Some(v), 0x10200, 1, 2);
    assert_eq!(read(&m, 0x10200, 3), vec![2, 3, 0]);
    // l = 1 at a read-only address panics
    let (s, _) = write_value(7, &mut r, &mut m, Some(v), 0x20000, 3, 1);
    assert!(matches!(s, HostStatus::Panic));
}

/// A standard program blob with `ro` read-only octets, no read-write data, `z` heap pages, stack size
/// `s` and empty code (the GP §A.7 layout).
fn std_blob(ro: &[u8], z: u16, s: u32) -> Vec<u8> {
    let mut b = vec![0u8]; // metadata length 0
    b.extend_from_slice(&(ro.len() as u32).to_le_bytes()[..3]);
    b.extend_from_slice(&[0, 0, 0]);
    b.extend_from_slice(&z.to_le_bytes());
    b.extend_from_slice(&s.to_le_bytes()[..3]);
    b.extend_from_slice(ro);
    b.extend_from_slice(&0u32.to_le_bytes());
    b
}

#[test]
fn heap_bounds_round_to_zones() {
    let zone = 65536u64;
    let top = (1u64 << 32) - 3 * zone - (1 << 24);
    assert_eq!(heap_bounds(&std_blob(&[], 0, 0)), (32, top / 4096));
    assert_eq!(heap_bounds(&std_blob(&[7], 0, 1)), (48, (top - zone) / 4096));
    assert_eq!(heap_bounds(&std_blob(&[7; 3], 0, zone as u32 + 1)), (48, (top - 2 * zone) / 4096));
}

#[test]
fn count_writable_excludes_b() {
    let mut m = Memory::empty();
    for p in 0..3u32 {
        Mem::set_page(&mut m, p * 4096, Perm::Write);
    }
    assert_eq!(count_writable(&m, 0, 2), 2);
    assert_eq!(count_writable(&m, 1, 3), 2);
    assert_eq!(count_writable(&m, 2, 2), 0);
}

#[test]
fn fetch_gas_table() {
    let want: [(u64, u64); 17] = [
        (390, 0), (103, 0), (80, 96), (85, 96), (85, 96), (171, 0), (171, 0), (85, 96), (84, 0),
        (88, 0), (111, 0), (317, 0), (250, 0), (95, 96), (287, 400), (355, 344), (80, 0),
    ];
    for (c, w) in want.iter().enumerate() {
        assert_eq!(fetch_gas(c as u64), *w, "case {c}");
    }
    assert_eq!(fetch_gas(u64::MAX), (80, 0));
}

#[test]
fn fetch_value_inputs() {
    use jam_codec::Encode;
    let t = |a: u64| {
        AccumulateInput::Transfer(jam_work::DeferredTransfer {
            source: 1, dest: 2, dest_supervisor: false, amount: a, memo: vec![0; 128], gas: 5,
        })
    };
    let inputs = [t(10), t(20)];
    let enc = |i: &AccumulateInput| {
        let mut o = Vec::new();
        i.encode(&mut o);
        o
    };
    let mut all = Vec::new();
    jam_codec::encode_var_seq(&inputs[..], &mut all);
    assert_eq!(fetch_value(&params(), &[], &inputs, 14, 0), Some(all));
    assert_eq!(fetch_value(&params(), &[], &inputs, 15, 0), Some(enc(&inputs[0])));
    assert_eq!(fetch_value(&params(), &[], &inputs, 15, 1), Some(enc(&inputs[1])));
    assert_eq!(fetch_value(&params(), &[], &inputs, 15, 2), None);
    assert_eq!(fetch_value(&params(), &[], &inputs, 13, 0), None);
    assert_eq!(fetch_value(&params(), &[], &[], 14, 0), Some(vec![0]));
}

#[test]
fn named_account_ids() {
    let mut d: Accounts = SortedMap::empty();
    let mut a = account();
    a.balance = 7;
    d.insert(2, a.clone());
    a.balance = 9;
    d.insert(u32::MAX, a);
    let me = account();
    assert_eq!(named_account(&me, &d, 2).map(|x| x.balance), Some(7));
    assert_eq!(named_account(&me, &d, u32::MAX as u64).map(|x| x.balance), Some(9));
    assert!(named_account(&me, &d, (1 << 32) + 2).is_none());
    assert_eq!(named_account(&me, &d, u64::MAX).map(|x| x.balance), Some(1000));
}
