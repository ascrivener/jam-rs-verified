use super::*;
use jam_account::ServiceAccount;
use jam_collections::SortedMap;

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

fn p(s: u32, d: &[u8]) -> Preimage {
    Preimage { requester: s, blob: d.to_vec() }
}

/// Accounts where service `s` requests each of `ds` (request history `[]`).
fn accounts(reqs: &[(u32, &[u8])]) -> Accounts {
    let mut d: Accounts = SortedMap::empty();
    for (s, data) in reqs {
        if !d.contains(s) {
            d.insert(*s, account());
        }
        let a = d.get_mut(s).unwrap();
        assert!(a.request_set::<B>(&B::hash256(data), data.len() as u32, &[]));
    }
    d
}

fn err(r: Result<Accounts, PreimageError>) -> &'static str {
    match r {
        Ok(_) => "ok",
        Err(PreimageError::NotSortedUnique) => "not_sorted_unique",
        Err(PreimageError::Unneeded) => "unneeded",
        Err(PreimageError::TooMany) => "too_many",
        Err(PreimageError::TooMuchData) => "too_much_data",
    }
}

#[test]
fn integrates_requested_preimages() {
    let reqs: [(u32, &[u8]); 3] = [(1, b"ab"), (1, b"c"), (2, b"xyz")];
    let xs = [p(1, b"ab"), p(1, b"c"), p(2, b"xyz")];
    let d = preimages::<B>(&accounts(&reqs), accounts(&reqs), &xs, 42).ok().unwrap();
    for x in &xs {
        let a = d.get(&x.requester).unwrap();
        let h = B::hash256(&x.blob);
        assert_eq!(a.preimages.get(&h), Some(&x.blob));
        assert_eq!(a.request_get::<B>(&h, x.blob.len() as u64), Some(vec![42]));
    }
    // An empty extrinsic changes nothing.
    assert_eq!(err(preimages::<B>(&accounts(&reqs), accounts(&reqs), &[], 1)), "ok");
}

#[test]
fn integration_reads_the_post_accumulation_state() {
    // Providable in the prior state but no longer requested after accumulation: not integrated.
    let reqs: [(u32, &[u8]); 1] = [(1, b"ab")];
    let mut post = accounts(&reqs);
    post.get_mut(&1).unwrap().request_set::<B>(&B::hash256(b"ab"), 2, &[5]);
    let d = preimages::<B>(&accounts(&reqs), post, &[p(1, b"ab")], 9).ok().unwrap();
    let a = d.get(&1).unwrap();
    assert!(a.preimages.get(&B::hash256(b"ab")).is_none());
    assert_eq!(a.request_get::<B>(&B::hash256(b"ab"), 2), Some(vec![5]));
    // The service gone after accumulation: nothing to integrate into.
    let d = preimages::<B>(&accounts(&reqs), SortedMap::empty(), &[p(1, b"ab")], 9).ok().unwrap();
    assert!(d.get(&1).is_none());
}

/// Each rejection path on its own: only that check fails.
#[test]
fn each_error_alone() {
    let reqs: [(u32, &[u8]); 2] = [(1, b"ab"), (1, b"c")];
    let d = accounts(&reqs);
    // too many: 257 pairs (also unordered and unneeded, but the count is checked first)
    let many: Vec<Preimage> = (0..257).map(|_| p(1, b"ab")).collect();
    assert_eq!(err(preimages::<B>(&d, accounts(&reqs), &many, 0)), "too_many");
    // 256 ordered, distinct, providable pairs pass the count check
    let reqs256: Vec<(u32, Vec<u8>)> = (0..256u32).map(|i| (i, vec![1])).collect();
    let r256: Vec<(u32, &[u8])> = reqs256.iter().map(|(s, v)| (*s, &v[..])).collect();
    let xs256: Vec<Preimage> = (0..256u32).map(|i| p(i, &[1])).collect();
    assert_eq!(err(preimages::<B>(&accounts(&r256), accounts(&r256), &xs256, 0)), "ok");
    // too much data: one pair over the bound, everything else fine
    let big = vec![0u8; MAX_DATA as usize + 1];
    let rb: [(u32, &[u8]); 1] = [(1, &big)];
    assert_eq!(err(preimages::<B>(&accounts(&rb), accounts(&rb), &[p(1, &big)], 0)), "too_much_data");
    // exactly at the bound passes
    let edge = vec![0u8; MAX_DATA as usize];
    let re: [(u32, &[u8]); 1] = [(1, &edge)];
    assert_eq!(err(preimages::<B>(&accounts(&re), accounts(&re), &[p(1, &edge)], 0)), "ok");
    // not sorted: providable pairs in the wrong order
    assert_eq!(err(preimages::<B>(&d, accounts(&reqs), &[p(1, b"c"), p(1, b"ab")], 0)), "not_sorted_unique");
    // not unique: a repeated pair
    assert_eq!(err(preimages::<B>(&d, accounts(&reqs), &[p(1, b"ab"), p(1, b"ab")], 0)), "not_sorted_unique");
    // unneeded: ordered, but not requested (wrong service, then wrong data)
    assert_eq!(err(preimages::<B>(&d, accounts(&reqs), &[p(2, b"ab")], 0)), "unneeded");
    assert_eq!(err(preimages::<B>(&d, accounts(&reqs), &[p(1, b"zz")], 0)), "unneeded");
    // unneeded: requested but already provided (history not [])
    let mut provided = accounts(&reqs);
    provided.get_mut(&1).unwrap().request_set::<B>(&B::hash256(b"ab"), 2, &[3]);
    assert_eq!(err(preimages::<B>(&provided, accounts(&reqs), &[p(1, b"ab")], 0)), "unneeded");
}

#[test]
fn order_is_service_then_data() {
    let x = |s, d: &[u8]| p(s, d);
    assert!(preimage_lt(&x(1, b"zz"), &x(2, b"a")));
    assert!(preimage_lt(&x(1, b"a"), &x(1, b"b")));
    assert!(preimage_lt(&x(1, b"a"), &x(1, b"ab")));
    assert!(preimage_lt(&x(1, b""), &x(1, b"\x00")));
    assert!(!preimage_lt(&x(1, b"ab"), &x(1, b"ab")));
    assert!(!preimage_lt(&x(2, b"a"), &x(1, b"b")));
}

// Mutation triage (docs/audits/2026-12-mutation-triage.md).

#[test]
fn preimage_order_compares_past_equal_octets() {
    let p = |s: u32, b: &[u8]| jam_codec::Preimage { requester: s, blob: b.to_vec() };
    assert!(!preimage_lt(&p(1, &[1, 2]), &p(1, &[1, 1])));
    assert!(preimage_lt(&p(1, &[1, 1]), &p(1, &[1, 2])));
    assert!(preimage_lt(&p(1, &[1]), &p(1, &[1, 0])));
    assert!(!preimage_lt(&p(1, &[1, 0]), &p(1, &[1])));
}

#[test]
fn data_fits_sums_every_blob() {
    let p = |n: usize| jam_codec::Preimage { requester: 1, blob: vec![0; n] };
    let half = (MAX_DATA / 2) as usize;
    assert!(data_fits(&[p(half), p(half)]));
    assert!(!data_fits(&[p(half), p(half + 1)]));
    assert!(!data_fits(&[p(half + 1), p(half), p(1)]));
}
