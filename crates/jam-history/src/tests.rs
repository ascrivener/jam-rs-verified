use super::*;

/// A toy 32-octet hash for the tests (not Keccak): position-weighted sums, so that order and
/// content both matter.
struct Toy;
impl Keccak256 for Toy {
    fn keccak256(m: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        for (i, &b) in m.iter().enumerate() {
            let k = i % 32;
            h[k] = h[k].wrapping_mul(31).wrapping_add(b).wrapping_add(i as u8);
        }
        h[0] ^= m.len() as u8;
        h
    }
}

fn th(x: u8) -> Hash {
    [x; 32]
}

fn cat(parts: &[&[u8]]) -> Vec<u8> {
    parts.iter().flat_map(|p| p.iter().copied()).collect()
}

/// The paper's MMR append, transcribed recursively.
fn ref_place(mut r: Vec<Option<Hash>>, l: Hash, n: usize) -> Vec<Option<Hash>> {
    if n < r.len() {
        match r[n] {
            None => {
                r[n] = Some(l);
                r
            }
            Some(p) => {
                r[n] = None;
                ref_place(r, Toy::keccak256(&cat(&[&p, &l])), n + 1)
            }
        }
    } else {
        r.push(Some(l));
        r
    }
}

fn ref_super_rev(hs: &[Hash]) -> Hash {
    match hs.len() {
        0 => [0; 32],
        1 => hs[0],
        _ => Toy::keccak256(&cat(&[&PEAK, &ref_super_rev(&hs[1..]), &hs[0]])),
    }
}

fn ref_super(b: &[Option<Hash>]) -> Hash {
    let mut hs: Vec<Hash> = b.iter().filter_map(|x| *x).collect();
    hs.reverse();
    ref_super_rev(&hs)
}

fn ref_node(fuel: usize, v: &[Vec<u8>]) -> Vec<u8> {
    match (v.len(), fuel) {
        (0, _) => vec![0; 32],
        (1, _) => v[0].clone(),
        (_, 0) => vec![0; 32],
        (n, f) => {
            let h = (n + 1) / 2;
            Toy::keccak256(&cat(&[&NODE, &ref_node(f - 1, &v[..h]), &ref_node(f - 1, &v[h..])])).to_vec()
        }
    }
}

fn ref_root(v: &[Vec<u8>]) -> Vec<u8> {
    if v.len() == 1 {
        Toy::keccak256(&v[0]).to_vec()
    } else {
        ref_node(v.len(), v)
    }
}

#[test]
fn mmr_append_matches_reference() {
    let mut r: Vec<Option<Hash>> = Vec::new();
    let mut want = r.clone();
    for k in 0..70u8 {
        r = mmr_append::<Toy>(r, th(k));
        want = ref_place(want, th(k), 0);
        assert_eq!(r, want);
        assert_eq!(super_peak::<Toy>(&r), ref_super(&r));
    }
    // appending to a belt with holes and a trailing None
    let b = vec![None, Some(th(1)), None];
    assert_eq!(mmr_append::<Toy>(b.clone(), th(9)), ref_place(b, th(9), 0));
}

#[test]
fn super_peak_cases() {
    assert_eq!(super_peak::<Toy>(&[]), [0; 32]);
    assert_eq!(super_peak::<Toy>(&[None, None]), [0; 32]);
    assert_eq!(super_peak::<Toy>(&[None, Some(th(3))]), th(3));
    let b = [Some(th(1)), None, Some(th(2)), Some(th(3))];
    assert_eq!(super_peak::<Toy>(&b), ref_super(&b));
}

#[test]
fn merkle_root_matches_reference() {
    for n in 0..40usize {
        let v: Vec<Vec<u8>> = (0..n).map(|i| vec![i as u8; 1 + i % 5]).collect();
        assert_eq!(merkle_root::<Toy>(&v).to_vec(), ref_root(&v), "n = {n}");
    }
}

#[test]
fn acc_out_items() {
    let o = AccOutput { service: 0x0403_0201, hash: th(7) };
    assert_eq!(acc_output_item(&o), cat(&[&[1, 2, 3, 4], &th(7)]));
    let theta = [o, AccOutput { service: 5, hash: th(8) }];
    let items: Vec<Vec<u8>> = theta.iter().map(acc_output_item).collect();
    assert_eq!(acc_out_root::<Toy>(&theta).to_vec(), ref_root(&items));
}

fn block(x: u8) -> RecentBlock {
    RecentBlock { header_hash: th(x), state_root: th(x), acc_root: th(x), slot: x as u32, reported: SortedMap::empty() }
}

#[test]
fn parent_root_sets_last_only() {
    let h = with_parent_root(vec![block(1), block(2)], th(9));
    assert_eq!(h[0].state_root, th(1));
    assert_eq!(h[1].state_root, th(9));
    assert!(with_parent_root(vec![], th(9)).is_empty());
}

#[test]
fn keep_last_cases() {
    let slots = |v: &[RecentBlock]| v.iter().map(|b| b.slot).collect::<Vec<_>>();
    assert_eq!(slots(&keep_last(vec![block(1), block(2), block(3)], block(4), 2)), vec![3, 4]);
    assert_eq!(slots(&keep_last(vec![block(1)], block(4), 8)), vec![1, 4]);
    assert_eq!(slots(&keep_last(vec![block(1)], block(4), 1)), vec![4]);
    assert!(keep_last(vec![block(1)], block(4), 0).is_empty());
    assert_eq!(slots(&keep_last(vec![block(1), block(2)], block(4), usize::MAX)), vec![1, 2, 4]);
}

#[test]
fn reported_last_wins() {
    let r = [
        Reported { package: th(2), segment_root: th(1) },
        Reported { package: th(1), segment_root: th(5) },
        Reported { package: th(2), segment_root: th(3) },
    ];
    let m = reported_map(&r);
    let e = m.as_slice();
    assert_eq!(e.len(), 2);
    assert_eq!((e[0].key, e[0].value), (th(1), th(5)));
    assert_eq!((e[1].key, e[1].value), (th(2), th(3)));
}

#[test]
fn recent_history_entry() {
    let i = HistoryInput {
        header_hash: th(5),
        parent_state_root: th(6),
        acc_root: th(7),
        slot: 9,
        reported: vec![Reported { package: th(1), segment_root: th(2) }],
    };
    let (h, belt) = recent_history_of::<Toy>(2, vec![block(1), block(2)], vec![Some(th(3))], &i);
    assert_eq!(belt, ref_place(vec![Some(th(3))], th(7), 0));
    assert_eq!(h.len(), 2);
    assert_eq!(h[0].slot, 2);
    let e = &h[1];
    assert_eq!((e.header_hash, e.state_root, e.acc_root, e.slot), (th(5), [0; 32], ref_super(&belt), 9));
    assert_eq!(e.reported.as_slice().len(), 1);
}

#[test]
fn encode_mmr_layout() {
    let mut out = vec![9u8];
    encode_mmr(&[None, Some([3u8; 32]), None], &mut out);
    let mut want = vec![9u8, 3, 0, 1];
    want.extend_from_slice(&[3u8; 32]);
    want.push(0);
    assert_eq!(out, want);
    let mut e = Vec::new();
    encode_mmr(&[], &mut e);
    assert_eq!(e, vec![0]);
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): E_4 of the largest service id.
#[test]
fn acc_output_item_max_service() {
    let m = acc_output_item(&AccOutput { service: u32::MAX, hash: [7; 32] });
    assert_eq!(&m[..4], &[0xff; 4]);
    assert_eq!(&m[4..], &[7u8; 32][..]);
    let m = acc_output_item(&AccOutput { service: 0x0102_0304, hash: [0; 32] });
    assert_eq!(&m[..4], &[4, 3, 2, 1]);
}
