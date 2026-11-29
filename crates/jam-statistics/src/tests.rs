use super::*;

const MAX: u64 = u64::MAX;

fn h(x: u8) -> Hash {
    [x; 32]
}

fn rec(x: u64) -> ValidatorRecord {
    ValidatorRecord { blocks: x, tickets: x, preimages: x, preimages_size: x, guarantees: x, assurances: x }
}

/// jam-lean's `validatorStats`, transcribed over u128 (wide enough for every test input).
#[allow(clippy::too_many_arguments)]
fn ref_validator(
    e: u32,
    curr: &[ValidatorRecord],
    last: &[ValidatorRecord],
    prior: u32,
    slot: u32,
    assurers: &[u16],
    author: u16,
    tickets: u64,
    pre: &[Preimage],
    active: &[Hash],
    reporters: &[Hash],
) -> (Vec<[u128; 6]>, Vec<[u128; 6]>) {
    let w = |r: &ValidatorRecord| {
        [r.blocks, r.tickets, r.preimages, r.preimages_size, r.guarantees, r.assurances].map(|x| x as u128)
    };
    let dagger: Vec<[u128; 6]> = curr
        .iter()
        .enumerate()
        .map(|(v, r)| {
            let mut x = w(r);
            if assurers.iter().any(|&a| a as usize == v) {
                x[5] += 1;
            }
            x
        })
        .collect();
    let same = if e == 0 { true } else { prior / e == slot / e };
    let (dd, last2) = if same {
        (dagger.clone(), last.iter().map(w).collect())
    } else {
        (vec![[0u128; 6]; active.len()], dagger)
    };
    let size: u128 = pre.iter().map(|p| p.blob.len() as u128).sum();
    let next = (0..active.len())
        .map(|v| {
            let mut r = dd.get(v).copied().unwrap_or([0; 6]);
            if v == author as usize {
                r[0] += 1;
                r[1] += tickets as u128;
                r[2] += pre.len() as u128;
                r[3] += size;
            }
            if reporters.contains(&active[v]) {
                r[4] += 1;
            }
            r
        })
        .collect();
    (next, last2)
}

fn narrow(x: &[[u128; 6]]) -> Option<Vec<ValidatorRecord>> {
    x.iter()
        .map(|r| {
            if r.iter().all(|&f| f <= MAX as u128) {
                Some(ValidatorRecord {
                    blocks: r[0] as u64,
                    tickets: r[1] as u64,
                    preimages: r[2] as u64,
                    preimages_size: r[3] as u64,
                    guarantees: r[4] as u64,
                    assurances: r[5] as u64,
                })
            } else {
                None
            }
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn check(
    e: u32,
    curr: &[ValidatorRecord],
    last: &[ValidatorRecord],
    prior: u32,
    slot: u32,
    assurers: &[u16],
    author: u16,
    tickets: u64,
    pre: &[Preimage],
    active: &[Hash],
    reporters: &[Hash],
) -> Option<(Vec<ValidatorRecord>, Vec<ValidatorRecord>)> {
    let set = HashSet::from_sorted({
        let mut r = reporters.to_vec();
        r.sort();
        r.dedup();
        r
    })
    .unwrap();
    let got = validator_stats(e, curr, last, prior, slot, assurers, author, tickets, pre, active, &set);
    let (a, b) = ref_validator(e, curr, last, prior, slot, assurers, author, tickets, pre, active, reporters);
    let want = match (narrow(&a), narrow(&b)) {
        (Some(x), Some(y)) => Some((x, y)),
        _ => None,
    };
    assert_eq!(got, want);
    got
}

#[test]
fn validator_matches_reference() {
    let mut x: u64 = 7;
    let mut next = || {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        x >> 20
    };
    for _ in 0..3000 {
        let mut val = |nx: &mut dyn FnMut() -> u64| match nx() % 4 {
            0 => MAX - nx() % 2,
            _ => nx() % 5,
        };
        let curr: Vec<ValidatorRecord> = (0..next() % 5).map(|_| rec(val(&mut next))).collect();
        let last: Vec<ValidatorRecord> = (0..next() % 5).map(|_| rec(next() % 9)).collect();
        let active: Vec<Hash> = (0..next() % 5).map(|_| h((next() % 4) as u8)).collect();
        let reporters: Vec<Hash> = (0..next() % 3).map(|_| h((next() % 4) as u8)).collect();
        let assurers: Vec<u16> = (0..next() % 4).map(|_| (next() % 6) as u16).collect();
        let pre: Vec<Preimage> =
            (0..next() % 3).map(|_| Preimage { requester: 0, blob: vec![0; (next() % 4) as usize] }).collect();
        let e = (next() % 4) as u32;
        let tickets = val(&mut next);
        check(e, &curr, &last, (next() % 9) as u32, (next() % 9) as u32, &assurers, (next() % 6) as u16, tickets, &pre, &active, &reporters);
    }
}

/// Each overflow alone makes the update fail, and only when jam-lean's result would hold it.
#[test]
fn validator_overflow_paths() {
    let a = [h(1), h(2)];
    let one = |f: fn(&mut ValidatorRecord)| {
        let mut r = rec(0);
        f(&mut r);
        vec![r, rec(0)]
    };
    // Within an epoch (e = 0 reads as one epoch).
    // assurance credit
    assert!(check(0, &one(|r| r.assurances = MAX), &[], 0, 0, &[0], 9, 0, &[], &a, &[]).is_none());
    // the author's block
    assert!(check(0, &one(|r| r.blocks = MAX), &[], 0, 0, &[], 0, 0, &[], &a, &[]).is_none());
    // the author's tickets
    assert!(check(0, &one(|r| r.tickets = 1), &[], 0, 0, &[], 0, MAX, &[], &a, &[]).is_none());
    // the author's preimage count
    let p = [Preimage { requester: 0, blob: vec![1] }];
    assert!(check(0, &one(|r| r.preimages = MAX), &[], 0, 0, &[], 0, 0, &p, &a, &[]).is_none());
    // the author's preimage octets
    assert!(check(0, &one(|r| r.preimages_size = MAX), &[], 0, 0, &[], 0, 0, &p, &a, &[]).is_none());
    // a guarantee
    assert!(check(0, &one(|r| r.guarantees = MAX), &[], 0, 0, &[], 9, 0, &[], &a, &[h(1)]).is_none());
    // Not credited, not failing: the same records without the credit.
    assert!(check(0, &one(|r| r.assurances = MAX), &[], 0, 0, &[1], 9, 0, &[], &a, &[]).is_some());
    assert!(check(0, &one(|r| r.blocks = MAX), &[], 0, 0, &[], 1, 0, &[], &a, &[]).is_some());
    assert!(check(0, &one(|r| r.guarantees = MAX), &[], 0, 0, &[], 9, 0, &[], &a, &[h(2)]).is_some());
    // A dagger entry past |κ'| is dropped within an epoch, so its overflow does not count…
    let curr3 = [rec(0), rec(0), ValidatorRecord { assurances: MAX, ..rec(0) }];
    assert!(check(0, &curr3, &[], 0, 0, &[2], 9, 0, &[], &a, &[]).is_some());
    // …but on an epoch change π′_L = π_V^† keeps it.
    assert!(check(10, &curr3, &[], 0, 10, &[2], 9, 0, &[], &a, &[]).is_none());
    // An author outside κ′ credits nothing, so a huge preimage total is not computed.
    assert!(check(0, &[], &[], 0, 0, &[], 7, MAX, &p, &a, &[]).is_some());
}

fn digest(g: u64, i: u64, x: u64, z: u64, e: u64) -> jam_codec::WorkDigest {
    jam_codec::WorkDigest {
        service: 0,
        code_hash: h(0),
        payload_hash: h(0),
        gas_limit: 0,
        result: jam_codec::WorkResult::Ok(vec![]),
        gas_used: g,
        import_count: i,
        extrinsic_count: x,
        extrinsic_size: z,
        export_count: e,
    }
}

fn report(core: u16, bundle: u32, segs: u16, digests: Vec<jam_codec::WorkDigest>) -> WorkReport {
    WorkReport {
        spec: jam_codec::AvailabilitySpec {
            package_hash: h(0),
            bundle_length: bundle,
            erasure_root: h(0),
            erasure_shards: 0,
            segment_root: h(0),
            segment_count: segs,
        },
        context: jam_codec::RefineContext {
            anchor_hash: h(0),
            anchor_slot: 0,
            anchor_state_root: h(0),
            anchor_acc_out_log: h(0),
            lookup_anchor_hash: h(0),
            lookup_anchor_slot: 0,
            lookup_anchor_state_root: h(0),
            prerequisites: HashSet::empty(),
        },
        core,
        authorizer_hash: h(0),
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: jam_codec::HashDict::empty(),
        digests,
    }
}

/// jam-lean's `coreStats`, over u128, as [d, p, i, x, z, e, l, u].
fn ref_core(cores: usize, inc: &[WorkReport], av: &[WorkReport], bf: &[Vec<bool>]) -> Vec<[u128; 8]> {
    (0..cores)
        .map(|c| {
            let ds: Vec<&jam_codec::WorkDigest> =
                inc.iter().filter(|r| r.core as usize == c).flat_map(|r| r.digests.iter()).collect();
            let s = |f: fn(&jam_codec::WorkDigest) -> u64| ds.iter().map(|d| f(d) as u128).sum::<u128>();
            let l: u128 = inc.iter().filter(|r| r.core as usize == c).map(|r| r.spec.bundle_length as u128).sum();
            let d: u128 = av
                .iter()
                .filter(|r| r.core as usize == c)
                .map(|r| r.spec.bundle_length as u128 + 4104 * ((r.spec.segment_count as u128 * 65 + 63) / 64))
                .sum();
            let p: u128 = bf.iter().filter(|f| f.get(c).copied().unwrap_or(false)).count() as u128;
            [d, p, s(|d| d.import_count), s(|d| d.extrinsic_count), s(|d| d.extrinsic_size), s(|d| d.export_count), l, s(|d| d.gas_used)]
        })
        .collect()
}

fn check_core(cores: usize, inc: &[WorkReport], av: &[WorkReport], bf: &[Vec<bool>]) -> Option<Vec<CoreRecord>> {
    let got = core_stats(cores, inc, av, bf);
    let want: Option<Vec<CoreRecord>> = ref_core(cores, inc, av, bf)
        .iter()
        .map(|r| {
            if r.iter().all(|&f| f <= MAX as u128) {
                Some(CoreRecord {
                    da_load: r[0] as u64,
                    popularity: r[1] as u64,
                    imports: r[2] as u64,
                    xt_count: r[3] as u64,
                    xt_size: r[4] as u64,
                    exports: r[5] as u64,
                    bundle_len: r[6] as u64,
                    gas_used: r[7] as u64,
                })
            } else {
                None
            }
        })
        .collect();
    assert_eq!(got, want);
    got
}

#[test]
fn core_matches_reference() {
    let mut x: u64 = 11;
    let mut next = || {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        x >> 20
    };
    for _ in 0..2000 {
        let mut val = |nx: &mut dyn FnMut() -> u64| match nx() % 5 {
            0 => MAX - nx() % 2,
            _ => nx() % 7,
        };
        let mut gen = |nx: &mut dyn FnMut() -> u64| -> Vec<WorkReport> {
            (0..nx() % 4)
                .map(|_| {
                    let ds = (0..nx() % 3)
                        .map(|_| digest(val(nx), val(nx), val(nx), val(nx), val(nx)))
                        .collect();
                    let bundle = if nx() % 3 == 0 { u32::MAX } else { (nx() % 100) as u32 };
                    let segs = if nx() % 3 == 0 { u16::MAX } else { (nx() % 100) as u16 };
                    report((nx() % 4) as u16, bundle, segs, ds)
                })
                .collect()
        };
        let inc = gen(&mut next);
        let av = gen(&mut next);
        let bf: Vec<Vec<bool>> = (0..next() % 4).map(|_| (0..next() % 5).map(|_| next() % 2 == 0).collect()).collect();
        check_core((next() % 4) as usize, &inc, &av, &bf);
    }
}

/// Each sum alone overflows, and only on the core it belongs to.
#[test]
fn core_overflow_paths() {
    let big = |f: fn(&mut jam_codec::WorkDigest)| {
        let mut d = digest(0, 0, 0, 0, 0);
        f(&mut d);
        vec![report(1, 0, 0, vec![d.clone_d(), d])]
    };
    assert!(check_core(2, &big(|d| d.gas_used = MAX), &[], &[]).is_none());
    assert!(check_core(2, &big(|d| d.import_count = MAX), &[], &[]).is_none());
    assert!(check_core(2, &big(|d| d.extrinsic_count = MAX), &[], &[]).is_none());
    assert!(check_core(2, &big(|d| d.extrinsic_size = MAX), &[], &[]).is_none());
    assert!(check_core(2, &big(|d| d.export_count = MAX), &[], &[]).is_none());
    // Core 1 is outside a one-core chain, so its sums are never formed.
    assert!(check_core(1, &big(|d| d.gas_used = MAX), &[], &[]).is_some());
}

trait CloneD {
    fn clone_d(&self) -> Self;
}
impl CloneD for jam_codec::WorkDigest {
    fn clone_d(&self) -> Self {
        digest(self.gas_used, self.import_count, self.extrinsic_count, self.extrinsic_size, self.export_count)
    }
}
