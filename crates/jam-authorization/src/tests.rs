use super::*;

fn h(x: u8) -> Hash {
    [x; 32]
}

/// The paper's definitions transcribed literally on fresh vectors (GP §8).
fn ref_minus(xs: &[Hash], v: &Hash) -> Vec<Hash> {
    match xs.iter().position(|x| x == v) {
        Some(i) => {
            let mut o = xs.to_vec();
            o.remove(i);
            o
        }
        None => xs.to_vec(),
    }
}

fn ref_next(o: usize, pool: &[Hash], queue: &[Hash], c: usize, slot: u32, used: &[UsedAuth]) -> Vec<Hash> {
    let mut p = pool.to_vec();
    for u in used.iter().filter(|u| u.core as usize == c) {
        p = ref_minus(&p, &u.authorizer);
    }
    if !queue.is_empty() {
        p.push(queue[slot as usize % queue.len()]);
    }
    p[p.len().saturating_sub(o)..].to_vec()
}

#[test]
fn hash_eq_each_octet() {
    for i in 0..32 {
        let mut b = h(7);
        b[i] = 8;
        assert!(!hash_eq(&h(7), &b));
    }
    assert!(hash_eq(&h(7), &h(7)));
}

#[test]
fn minus_left_most_only() {
    assert_eq!(seq_minus_left(&[h(1), h(2), h(1)], &h(1)), vec![h(2), h(1)]);
    assert_eq!(seq_minus_left(&[h(2), h(1), h(1)], &h(1)), vec![h(2), h(1)]);
    assert_eq!(seq_minus_left(&[h(2), h(3)], &h(1)), vec![h(2), h(3)]);
    assert_eq!(seq_minus_left(&[], &h(1)), Vec::<Hash>::new());
}

#[test]
fn pool_used_filters_by_core() {
    let used = [UsedAuth { core: 1, authorizer: h(1) }, UsedAuth { core: 0, authorizer: h(2) }];
    assert_eq!(pool_used(&[h(1), h(2)], 0, &used), vec![h(1)]);
    assert_eq!(pool_used(&[h(1), h(2)], 1, &used), vec![h(2)]);
    assert_eq!(pool_used(&[h(1), h(2)], 2, &used), vec![h(1), h(2)]);
    // two guarantees on one core remove both, in turn
    let used2 = [UsedAuth { core: 0, authorizer: h(1) }, UsedAuth { core: 0, authorizer: h(1) }];
    assert_eq!(pool_used(&[h(1), h(1), h(1)], 0, &used2), vec![h(1)]);
}

#[test]
fn keep_last_cases() {
    let p = [h(1), h(2), h(3)];
    assert_eq!(keep_last(&p, None, 0), Vec::<Hash>::new());
    assert_eq!(keep_last(&p, Some(h(9)), 0), Vec::<Hash>::new());
    assert_eq!(keep_last(&p, None, 2), vec![h(2), h(3)]);
    assert_eq!(keep_last(&p, Some(h(9)), 2), vec![h(3), h(9)]);
    assert_eq!(keep_last(&p, Some(h(9)), 1), vec![h(9)]);
    assert_eq!(keep_last(&p, Some(h(9)), 4), vec![h(1), h(2), h(3), h(9)]);
    assert_eq!(keep_last(&p, Some(h(9)), 10), vec![h(1), h(2), h(3), h(9)]);
    assert_eq!(keep_last(&p, None, 3), p.to_vec());
}

#[test]
fn pool_next_queue_is_cyclic() {
    let q = [h(10), h(11), h(12)];
    assert_eq!(pool_next(8, &[], &q, 0, 0, &[]), vec![h(10)]);
    assert_eq!(pool_next(8, &[], &q, 0, 4, &[]), vec![h(11)]);
    assert_eq!(pool_next(8, &[], &q, 0, u32::MAX, &[]), vec![q[u32::MAX as usize % 3]]);
    assert_eq!(pool_next(8, &[h(1)], &[], 0, 5, &[]), vec![h(1)]);
}

#[test]
fn authorizations_short_inputs_read_empty() {
    let out = authorizations(3, 2, &[vec![h(1), h(2)]], &[vec![], vec![h(5)]], 0, &[]);
    assert_eq!(out, vec![vec![h(1), h(2)], vec![h(5)], vec![]]);
    assert_eq!(authorizations(0, 2, &[vec![h(1)]], &[], 0, &[]), Vec::<Vec<Hash>>::new());
}

#[test]
fn matches_reference() {
    let mut x: u64 = 1;
    let mut next = || {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (x >> 33) as u32
    };
    for _ in 0..3000 {
        let cores = (next() % 4) as usize;
        let o = (next() % 5) as usize;
        let mut gen = |n: u32| -> Vec<Vec<Hash>> {
            (0..next() % n).map(|_| (0..next() % 6).map(|_| h((next() % 4) as u8)).collect()).collect()
        };
        let pools = gen(5);
        let queues = gen(5);
        let used: Vec<UsedAuth> = (0..next() % 5)
            .map(|_| UsedAuth { core: (next() % 4) as u16, authorizer: h((next() % 4) as u8) })
            .collect();
        let slot = next();
        let out = authorizations(cores, o, &pools, &queues, slot, &used);
        let e: Vec<Hash> = vec![];
        let want: Vec<Vec<Hash>> = (0..cores)
            .map(|c| ref_next(o, pools.get(c).unwrap_or(&e), queues.get(c).unwrap_or(&e), c, slot, &used))
            .collect();
        assert_eq!(out, want);
    }
}
