use super::*;

type B = jam_hash::Blake2b;

fn account() -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items: 0,
        octets: 0,
        gratis: 0,
        code_hash: [0; 32],
        balance: 0,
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

fn blake(m: &[u8]) -> [u8; 32] {
    B::hash256(m)
}

#[test]
fn key27_order_is_lexicographic() {
    let mut a = [0u8; 27];
    let mut b = [0u8; 27];
    assert!(matches!(Key27(a).key_cmp(&Key27(b)), Ordering::Equal));
    a[26] = 1;
    assert!(matches!(Key27(a).key_cmp(&Key27(b)), Ordering::Greater));
    b[0] = 1;
    assert!(matches!(Key27(a).key_cmp(&Key27(b)), Ordering::Less));
}

#[test]
fn storage_and_request_keys_hash_the_state_key_preimage() {
    let k = [7u8, 8, 9];
    let mut x = vec![0xff, 0xff, 0xff, 0xff];
    x.extend_from_slice(&k);
    assert_eq!(storage_key::<B>(&k).0[..], blake(&x)[..27]);
    let h = [3u8; 32];
    let mut y = vec![0x04, 0x03, 0x02, 0x01];
    y.extend_from_slice(&h);
    assert_eq!(request_key::<B>(&h, 0x0102_0304).0[..], blake(&y)[..27]);
}

#[test]
fn encode_slots_round_trips() {
    for t in [vec![], vec![5u32], vec![1, u32::MAX], vec![0, 1, 2]] {
        let e = encode_slots(&t);
        assert_eq!(e.len(), 1 + 4 * t.len());
        assert_eq!(e[0] as usize, t.len());
        assert_eq!(decode_slots(&e), Some(t));
    }
}

// Each rejection of decode_slots, alone.
#[test]
fn decode_slots_rejects_empty() {
    assert_eq!(decode_slots(&[]), None);
}

#[test]
fn decode_slots_rejects_count_length_mismatch() {
    // right lengths, wrong count octet
    assert_eq!(decode_slots(&[1]), None);
    assert_eq!(decode_slots(&[0, 1, 2, 3, 4]), None);
    assert_eq!(decode_slots(&[3, 0, 0, 0, 0, 0, 0, 0, 0]), None);
    assert_eq!(decode_slots(&[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), None);
}

#[test]
fn decode_slots_rejects_other_lengths() {
    // right count octet, wrong length
    assert_eq!(decode_slots(&[0, 0]), None);
    assert_eq!(decode_slots(&[1, 0, 0, 0]), None);
    assert_eq!(decode_slots(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), None);
}

#[test]
fn write_footprint_follows_deposits() {
    // new non-empty value: +1 item, 34 + |k| + |v| octets
    assert_eq!(write_footprint(0, 0, 3, None, 5), Some((1, 42)));
    // replace: old leaves, new joins
    assert_eq!(write_footprint(1, 42, 3, Some(5), 7), Some((1, 44)));
    // delete: old leaves
    assert_eq!(write_footprint(1, 42, 3, Some(5), 0), Some((0, 0)));
    // delete of an absent key: unchanged
    assert_eq!(write_footprint(4, 9, 3, None, 0), Some((4, 9)));
    // natural subtraction truncates at 0 (states not built by the model)
    assert_eq!(write_footprint(0, 10, 3, Some(5), 0), Some((0, 0)));
}

// Each "does not fit" of write_footprint, alone.
#[test]
fn write_footprint_rejects_item_overflow() {
    assert_eq!(write_footprint(u32::MAX, 0, 0, None, 1), None);
    assert_eq!(write_footprint(u32::MAX - 1, 0, 0, None, 1), Some((u32::MAX, 35)));
}

#[test]
fn write_footprint_rejects_key_length_overflow() {
    assert_eq!(write_footprint(0, 0, u64::MAX - 33, None, 1), None);
}

#[test]
fn write_footprint_rejects_value_length_overflow() {
    assert_eq!(write_footprint(0, 0, 0, None, u64::MAX - 33), None);
}

#[test]
fn write_footprint_rejects_octet_overflow() {
    assert_eq!(write_footprint(0, u64::MAX - 34, 0, None, 1), None);
    assert_eq!(write_footprint(0, u64::MAX - 34, 0, None, 0), Some((0, u64::MAX - 34)));
    assert_eq!(write_footprint(0, u64::MAX - 35, 0, None, 1), Some((1, u64::MAX)));
}

#[test]
fn request_footprint_follows_deposits() {
    assert_eq!(request_footprint(3, 4, true, 9), Some((3, 4)));
    assert_eq!(request_footprint(3, 4, false, 9), Some((5, 94)));
}

#[test]
fn request_footprint_rejects_item_overflow() {
    assert_eq!(request_footprint(u32::MAX - 1, 0, false, 0), None);
    assert_eq!(request_footprint(u32::MAX - 1, 0, true, 0), Some((u32::MAX - 1, 0)));
}

#[test]
fn request_footprint_rejects_octet_overflow() {
    assert_eq!(request_footprint(0, u64::MAX - 80, false, 0), None);
    assert_eq!(request_footprint(0, u64::MAX - 81, false, 0), Some((2, u64::MAX)));
}

#[test]
fn threshold_is_max_zero() {
    assert_eq!(threshold(0, 0, 0), 100);
    assert_eq!(threshold(2, 5, 0), 125);
    assert_eq!(threshold(2, 5, 125), 0);
    assert_eq!(threshold(2, 5, 200), 0);
    assert_eq!(threshold(2, 5, 124), 1);
    // above 2^64
    assert_eq!(threshold(u32::MAX, u64::MAX, 0), 100 + 10 * u32::MAX as u128 + u64::MAX as u128);
}

#[test]
fn storage_write_get_and_footprint() {
    let mut a = account();
    assert!(a.storage_write::<B>(b"key", b"value"));
    assert_eq!(a.storage_get::<B>(b"key").map(|v| v.as_slice()), Some(&b"value"[..]));
    assert_eq!((a.items, a.octets), (1, 34 + 3 + 5));
    assert!(a.storage_write::<B>(b"key", b"vv"));
    assert_eq!((a.items, a.octets), (1, 34 + 3 + 2));
    assert!(a.storage_write::<B>(b"key", b""));
    assert_eq!(a.storage_get::<B>(b"key"), None);
    assert_eq!((a.items, a.octets), (0, 0));
    assert_eq!(a.entries.len(), 0);
}

#[test]
fn storage_write_full_leaves_the_account_unchanged() {
    let mut a = account();
    a.items = u32::MAX;
    assert!(!a.storage_write::<B>(b"key", b"value"));
    assert_eq!(a.entries.len(), 0);
    assert_eq!((a.items, a.octets), (u32::MAX, 0));
}

#[test]
fn request_set_get_erase() {
    let mut a = account();
    let h = [9u8; 32];
    assert_eq!(a.request_get::<B>(&h, 4), None);
    assert!(a.request_set::<B>(&h, 4, &[]));
    assert_eq!(a.request_get::<B>(&h, 4), Some(vec![]));
    assert_eq!((a.items, a.octets), (2, 85));
    assert!(a.request_set::<B>(&h, 4, &[1, 2]));
    assert_eq!(a.request_get::<B>(&h, 4), Some(vec![1, 2]));
    assert_eq!((a.items, a.octets), (2, 85));
    a.request_erase::<B>(&h, 4);
    assert_eq!(a.request_get::<B>(&h, 4), None);
    assert_eq!((a.items, a.octets), (0, 0));
    // erasing an absent request changes nothing
    a.items = 7;
    a.request_erase::<B>(&h, 4);
    assert_eq!(a.items, 7);
}

#[test]
fn request_get_rejects_lengths_outside_bound() {
    let mut a = account();
    let h = [9u8; 32];
    let z = (REQUEST_LEN_BOUND) as u32;
    // set it anyway (as jam-lean's requestSet would), then the bound hides it
    a.entries.insert(request_key::<B>(&h, z), encode_slots(&[]));
    assert_eq!(a.request_get::<B>(&h, z as u64), None);
    a.entries.insert(request_key::<B>(&h, z - 1), encode_slots(&[]));
    assert_eq!(a.request_get::<B>(&h, (z - 1) as u64), Some(vec![]));
}

#[test]
fn request_get_rejects_undecodable_values() {
    let mut a = account();
    let h = [9u8; 32];
    a.entries.insert(request_key::<B>(&h, 1), vec![7]);
    assert_eq!(a.request_get::<B>(&h, 1), None);
    // and an undecodable value counts as absent for set and erase
    assert!(a.request_set::<B>(&h, 1, &[]));
    assert_eq!((a.items, a.octets), (2, 82));
    a.entries.insert(request_key::<B>(&h, 1), vec![7]);
    a.request_erase::<B>(&h, 1);
    assert_eq!((a.items, a.octets), (2, 82));
}

#[test]
fn request_set_full_leaves_the_account_unchanged() {
    let mut a = account();
    a.octets = u64::MAX;
    assert!(!a.request_set::<B>(&[1; 32], 0, &[]));
    assert_eq!(a.entries.len(), 0);
}

#[test]
fn available_at_cases() {
    assert!(!available_at(&[], 5));
    assert!(available_at(&[5], 5));
    assert!(!available_at(&[6], 5));
    assert!(available_at(&[1, 6], 5));
    assert!(!available_at(&[1, 5], 5));
    assert!(!available_at(&[6, 9], 5));
    assert!(available_at(&[1, 2, 5], 5));
    assert!(!available_at(&[1, 2, 6], 5));
    assert!(available_at(&[1, 9, 20], 5));
    assert!(!available_at(&[1, 2, 3, 4], 5));
}

fn with_preimage(p: &[u8], hist: &[u32]) -> (ServiceAccount, [u8; 32]) {
    let mut a = account();
    let h = blake(p);
    a.preimages.insert(h, p.to_vec());
    a.entries.insert(request_key::<B>(&h, p.len() as u32), encode_slots(hist));
    (a, h)
}

#[test]
fn historical_lookup_available() {
    let (a, h) = with_preimage(b"code", &[3]);
    assert_eq!(a.historical_lookup::<B>(5, &h).map(|v| v.as_slice()), Some(&b"code"[..]));
}

#[test]
fn historical_lookup_rejects_missing_preimage() {
    let a = account();
    assert_eq!(a.historical_lookup::<B>(5, &[0; 32]), None);
}

#[test]
fn historical_lookup_rejects_missing_request() {
    let mut a = account();
    let h = blake(b"code");
    a.preimages.insert(h, b"code".to_vec());
    assert_eq!(a.historical_lookup::<B>(5, &h), None);
}

#[test]
fn historical_lookup_rejects_unavailable() {
    let (a, h) = with_preimage(b"code", &[6]);
    assert_eq!(a.historical_lookup::<B>(5, &h), None);
}

#[test]
fn effective_supervisor_cases() {
    let mut d: Accounts = SortedMap::empty();
    // s not an account: s
    assert_eq!(effective_supervisor(&d, 1), 1);
    let mut a = account();
    a.supervisor = 2;
    a.supervisor_created = 7;
    d.insert(1, a);
    // supervisor not an account: s
    assert_eq!(effective_supervisor(&d, 1), 1);
    let mut u = account();
    u.created = 8;
    d.insert(2, u);
    // supervisor recreated (creation slot differs): s
    assert_eq!(effective_supervisor(&d, 1), 1);
    let mut u = account();
    u.created = 7;
    d.insert(2, u);
    assert_eq!(effective_supervisor(&d, 1), 2);
}

#[test]
fn clone_copies_every_field() {
    let mut a = account();
    assert!(a.storage_write::<B>(b"k", b"v"));
    a.preimages.insert([1; 32], vec![9]);
    a.balance = 77;
    a.supervisor = 3;
    let mut c = a.clone();
    assert_eq!(c.storage_get::<B>(b"k"), Some(&b"v".to_vec()));
    assert_eq!(c.preimages.get(&[1; 32]), Some(&vec![9]));
    assert_eq!((c.items, c.octets, c.balance, c.supervisor), (a.items, a.octets, 77, 3));
    assert!(c.storage_write::<B>(b"k2", b"w"));
    assert_eq!(a.storage_get::<B>(b"k2"), None);
}

// Mutation triage (docs/audits/2026-12-mutation-triage.md): boundary cases the tests above missed.

#[test]
fn request_footprint_item_bound_is_strict() {
    // a_i may reach u32::MAX (a_i < 2^32), so items = u32::MAX - 2 still fits.
    assert_eq!(request_footprint(u32::MAX - 2, 0, false, 0), Some((u32::MAX, 81)));
    assert_eq!(request_footprint(u32::MAX / 2 + 1, 0, false, 0), Some((u32::MAX / 2 + 3, 81)));
}

#[test]
fn request_erase_subtracts_81_plus_z() {
    let mut a = account();
    let h = [9u8; 32];
    a.octets = 1000;
    assert!(a.request_set::<B>(&h, 4, &[]));
    assert_eq!((a.items, a.octets), (2, 1085));
    a.request_erase::<B>(&h, 4);
    assert_eq!((a.items, a.octets), (0, 1000));
}

#[test]
fn available_at_three_slots_end_is_exclusive() {
    // [1, 5, 9] at 5: unavailable from 5 until 9.
    assert!(!available_at(&[1, 5, 9], 5));
    assert!(available_at(&[1, 5, 9], 4));
    assert!(available_at(&[1, 5, 9], 9));
}

#[test]
fn request_len_bound_is_2_32_minus_2() {
    assert_eq!(REQUEST_LEN_BOUND, 4_294_967_294);
}

#[test]
fn write_footprint_length_bounds() {
    // klen = 2^64 - 1 - 34 still leaves room for 34 + klen; one more does not
    assert_eq!(write_footprint(0, 0, u64::MAX - 34, None, 0), Some((0, 0)));
    assert_eq!(write_footprint(0, 0, u64::MAX - 35, None, 1), Some((1, u64::MAX)));
    assert_eq!(write_footprint(0, 0, u64::MAX - 34, None, 1), None);
    // large but representable lengths fit
    assert_eq!(write_footprint(0, 0, 1 << 60, None, 1 << 60), Some((1, 34 + (1 << 61))));
    // vlen = 2^64 - 1 - (34 + klen) exactly fits; one more does not
    assert_eq!(write_footprint(0, 0, 6, None, u64::MAX - 40), Some((1, u64::MAX)));
    assert_eq!(write_footprint(0, 0, 6, None, u64::MAX - 39), None);
}
