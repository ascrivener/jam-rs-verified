use super::*;

#[test]
fn keys_layout() {
    assert_eq!(key_of_index(7).0[..2], [7, 0]);
    let k = key_of_service(255, 0x0403_0201);
    assert_eq!(k.0[..9], [255, 1, 0, 2, 0, 3, 0, 4, 0]);
    let mut a = [0u8; 27];
    for (i, b) in a.iter_mut().enumerate() {
        *b = 100 + i as u8;
    }
    let k = key_of_service_hash(0x0403_0201, &Key27(a));
    assert_eq!(k.0[..10], [1, 100, 2, 101, 3, 102, 4, 103, 104, 105]);
    assert_eq!(k.0[30], 126);
}

#[test]
fn simple_components() {
    let mut out = Vec::new();
    put_seq(&[vec![[1; 32]], vec![]], &mut out);
    assert_eq!(out.len(), 1 + 32 + 1);
    assert_eq!(out[0], 1);
    let mut out = Vec::new();
    encode_auth_queue(&[vec![[1; 32], [2; 32]], vec![[3; 32]]], &mut out);
    assert_eq!(out.len(), 3 * 32);
    assert_eq!((out[0], out[32], out[64]), (1, 2, 3));
    let mut out = Vec::new();
    put_var_seq(&[(5u32, [2u8; 32])], &mut out);
    assert_eq!(out[..5], [1, 5, 0, 0, 0]);
    assert_eq!(out.len(), 1 + 4 + 32);
    let mut out = Vec::new();
    put_seq::<Option<AvailAssignment>>(&[None, None], &mut out);
    assert_eq!(out, vec![0, 0]);
    let mut out = Vec::new();
    put_var_seq(&[[9u8; 336]], &mut out);
    assert_eq!(out.len(), 1 + 336);
    let set = HashSet::from_sorted(vec![[1; 32], [2; 32]]).unwrap();
    let mut out = Vec::new();
    encode_hash_set(&set, &mut out);
    assert_eq!((out.len(), out[0], out[1], out[33]), (65, 2, 1, 2));
}

#[test]
fn privileges_layout() {
    let mut z: SortedMap<u32, u64> = SortedMap::empty();
    z.insert(7, 0x0102);
    let mut out = Vec::new();
    encode_privileges(1, &[2, 3], 4, 5, &z, &mut out);
    assert_eq!(out[..20], [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0]);
    assert_eq!(out[20..], [1, 7, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0]);
}

#[test]
fn recent_and_records_layout() {
    let mut reported: SortedMap<Hash, Hash> = SortedMap::empty();
    reported.insert([4; 32], [5; 32]);
    let b = RecentBlock { header_hash: [1; 32], state_root: [3; 32], acc_root: [2; 32], slot: 9, reported };
    let mut out = Vec::new();
    encode_recent_history(&[b], &mut out);
    assert_eq!(out.len(), 1 + 96 + 4 + 1 + 64);
    assert_eq!((out[0], out[1], out[33], out[65], out[97], out[101], out[102], out[134]), (1, 1, 2, 3, 9, 1, 4, 5));
    let r = ValidatorRecord { blocks: 1, tickets: 2, preimages: 3, preimages_size: 4, guarantees: 5, assurances: 6 };
    let mut out = Vec::new();
    encode_val_records(&[r], &mut out);
    assert_eq!(out, vec![1, 1, 2, 3, 4, 5, 6]);
    let c = CoreRecord { da_load: 1, popularity: 2, imports: 3, xt_count: 4, xt_size: 5, exports: 6, bundle_len: 7, gas_used: 200 };
    let mut out = Vec::new();
    encode_core_records(&[c], &mut out);
    assert_eq!(out, vec![1, 2, 3, 4, 5, 6, 7, 0x80, 200]);
    let mut s: SortedSet<Hash> = SortedSet::empty();
    s.insert([7; 32]);
    let e: SortedSet<Hash> = SortedSet::empty();
    let mut out = Vec::new();
    encode_disputes(&e, &s, &e, &e, &mut out);
    assert_eq!((out.len(), out[0], out[1], out[2], out[34]), (36, 0, 1, 7, 0));
}

#[test]
fn dict_entries_in_key_order() {
    let mut d: SortedMap<Key31, Vec<u8>> = SortedMap::empty();
    d.insert(key_of_index(3), vec![3]);
    d.insert(key_of_index(1), vec![1, 1]);
    let e = dict_entries(&d);
    assert_eq!(e.len(), 2);
    assert_eq!((e[0].0[0], e[0].1.clone()), (1, vec![1, 1]));
    assert_eq!((e[1].0[0], e[1].1.clone()), (3, vec![3]));
}

#[test]
fn put_account_inserts_info_entries_preimages() {
    struct Toy;
    impl jam_hash::Blake2b256 for Toy {
        fn hash256(data: &[u8]) -> [u8; 32] {
            let mut h = [data.len() as u8; 32];
            for (i, b) in data.iter().enumerate() {
                h[i % 32] = h[i % 32].wrapping_add(*b);
            }
            h
        }
    }
    let mut a = ServiceAccount {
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
    };
    a.entries.insert(Key27([9; 27]), vec![1, 2]);
    a.preimages.insert([5; 32], vec![3]);
    let mut d: SortedMap<Key31, Vec<u8>> = SortedMap::empty();
    put_account::<Toy>(&mut d, 7, &a);
    assert_eq!(d.len(), 3);
    assert_eq!(d.get(&key_of_service(255, 7)).map(|v| v.len()), Some(account_info(&a).len()));
    assert_eq!(d.get(&key_of_service_hash(7, &Key27([9; 27]))), Some(&vec![1, 2]));
    assert_eq!(d.get(&key_of_preimage::<Toy>(7, &[5; 32])), Some(&vec![3]));
}

/// The proved Blake2b.
struct B2;
impl jam_hash::Blake2b256 for B2 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        <jam_hash::Blake2b as jam_hash::Blake2b256>::hash256(m)
    }
}

fn empty_state() -> State {
    State {
        auth_pools: vec![],
        auth_queue: vec![],
        recent_history: vec![],
        belt: vec![],
        last_acc_out: vec![],
        pending: vec![],
        ring_root: vec![],
        seal_keys: SealKeys::Keys(vec![]),
        accumulator: vec![],
        accounts: SortedMap::empty(),
        eta: [[0; 32]; 4],
        staging: vec![],
        active: vec![],
        prev: vec![],
        avail: vec![],
        tau: 0,
        manager: 0,
        assigners: vec![],
        delegator: 0,
        registrar: 0,
        always_acc: SortedMap::empty(),
        disputes: jam_disputes::DisputesState {
            good: SortedSet::empty(),
            bad: SortedSet::empty(),
            wonky: SortedSet::empty(),
            offenders: SortedSet::empty(),
        },
        val_stats: vec![],
        val_stats_last: vec![],
        core_stats: vec![],
        service_stats: SortedMap::empty(),
        ready: vec![],
        accumulated: vec![],
    }
}

#[test]
fn gamma_layout() {
    let mut out = Vec::new();
    encode_gamma(&[[7; 336]], &[1, 2, 3], &SealKeys::Keys(vec![[4; 32]]), &[], &mut out);
    assert_eq!(out.len(), 1 + 336 + 3 + 1 + 32 + 1);
    assert_eq!((out[0], out[337], out[340], out[373]), (1, 1, 1, 0));
    let t = Ticket { id: [5; 32], attempt: 2 };
    let mut out = Vec::new();
    encode_gamma(&[], &[], &SealKeys::Tickets(vec![t, t]), &[t], &mut out);
    // pending 0, tag 0, two tickets without count, accumulator count 1 and one ticket
    assert_eq!(out.len(), 1 + 1 + 2 * 33 + 1 + 33);
    assert_eq!((out[0], out[1], out[34], out[67], out[68], out[69]), (0, 0, 2, 2, 1, 5));
}

#[test]
fn service_stats_layout() {
    let mut m: SortedMap<u32, ServiceRecord> = SortedMap::empty();
    let r = ServiceRecord {
        provided_count: 1,
        provided_size: 2,
        refinement_count: 3,
        refinement_gas: 4,
        imports: 5,
        xt_count: 6,
        xt_size: 7,
        exports: 8,
        acc_count: 9,
        acc_transfers: 10,
        acc_gas: 11,
    };
    m.insert(0x0102_0304, r);
    let mut out = Vec::new();
    encode_service_stats(&m, &mut out);
    assert_eq!(out, vec![1, 4, 3, 2, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
}

#[test]
fn empty_state_serialization() {
    let s = empty_state();
    let d = serialize_state::<B2>(&s);
    assert_eq!(d.len(), 16);
    assert_eq!(d.get(&key_of_index(4)), Some(&vec![0, 1, 0]));
    assert_eq!(d.get(&key_of_index(6)).map(|v| v.len()), Some(128));
    assert_eq!(d.get(&key_of_index(11)), Some(&vec![0, 0, 0, 0]));
    assert_eq!(d.get(&key_of_index(13)), Some(&vec![0, 0, 0]));
    assert_eq!(d.get(&key_of_index(12)), Some(&vec![0; 13]));
}

#[test]
fn state_root_depends_on_every_field_tried() {
    let s = empty_state();
    let r0 = state_root::<B2>(&s);
    assert_eq!(r0, state_root::<B2>(&empty_state()));
    let mut s1 = empty_state();
    s1.tau = 1;
    assert_ne!(state_root::<B2>(&s1), r0);
    let mut s2 = empty_state();
    s2.accounts.insert(3, jam_account::ServiceAccount {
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
    });
    assert_eq!(serialize_state::<B2>(&s2).len(), 17);
    assert_ne!(state_root::<B2>(&s2), r0);
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): C(15), ξ, is each set with its count.
#[test]
fn accumulated_encodes_every_set() {
    let s1 = HashSet::from_sorted(vec![[1u8; 32]]).unwrap();
    let s2 = HashSet::from_sorted(vec![[2u8; 32], [3u8; 32]]).unwrap();
    let mut out = Vec::new();
    encode_accumulated(&[s1, HashSet::empty(), s2], &mut out);
    let mut want = vec![1u8];
    want.extend_from_slice(&[1u8; 32]);
    want.push(0);
    want.push(2);
    want.extend_from_slice(&[2u8; 32]);
    want.extend_from_slice(&[3u8; 32]);
    assert_eq!(out, want);
}
