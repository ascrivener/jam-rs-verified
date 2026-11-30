//! Differential cases for `jam_statistics` (GP §13). Each line is checked by the `stat_*` arms of
//! `lean/DiffTest/JamStatistics.lean`.
//!
//! Counters are drawn near 0 and near `u64::MAX`, so that both the `Some` and the `None` (overflow)
//! results occur.

use std::io::{self, Write};

use jam_codec::{
    AvailabilitySpec, Hash, HashDict, HashSet, RefineContext, WorkDigest, WorkReport, WorkResult,
};
use jam_statistics::{core_stats, service_stats, validator_stats, CoreRecord, Preimage, ServiceRecord, ValidatorRecord};
use jam_work::AccStat;

use crate::{hex, Lcg};

fn join<T>(xs: &[T], sep: &str, f: impl Fn(&T) -> String) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(f).collect::<Vec<_>>().join(sep)
    }
}

fn counter(rng: &mut Lcg) -> u64 {
    match rng.next() % 4 {
        0 => u64::MAX - rng.next() % 3,
        _ => rng.next() % 5,
    }
}

fn vrec(r: &ValidatorRecord) -> String {
    format!("{}.{}.{}.{}.{}.{}", r.blocks, r.tickets, r.preimages, r.preimages_size, r.guarantees, r.assurances)
}

fn crec(r: &CoreRecord) -> String {
    format!(
        "{}.{}.{}.{}.{}.{}.{}.{}",
        r.da_load, r.popularity, r.imports, r.xt_count, r.xt_size, r.exports, r.bundle_len, r.gas_used
    )
}

/// `stat_val <e> <prior> <slot> <author> <tickets> <curr> <last> <assurers> <preimage lens>
/// <active> <reporters> <out>`: `out` is `-` for `None`, else the two record lists joined by `/`.
fn val_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let rec = |rng: &mut Lcg| ValidatorRecord {
        blocks: counter(rng),
        tickets: counter(rng),
        preimages: counter(rng),
        preimages_size: counter(rng),
        guarantees: counter(rng),
        assurances: counter(rng),
    };
    let curr: Vec<ValidatorRecord> = (0..rng.next() % 5).map(|_| rec(rng)).collect();
    let last: Vec<ValidatorRecord> = (0..rng.next() % 4).map(|_| rec(rng)).collect();
    let assurers: Vec<u16> = (0..rng.next() % 4).map(|_| (rng.next() % 6) as u16).collect();
    let lens: Vec<usize> = (0..rng.next() % 3).map(|_| (rng.next() % 4) as usize).collect();
    let pre: Vec<Preimage> = lens.iter().map(|&l| Preimage { requester: 0, blob: vec![7; l] }).collect();
    let active: Vec<Hash> = (0..rng.next() % 5).map(|_| alphabet[(rng.next() % 4) as usize]).collect();
    let mut reps: Vec<Hash> = (0..rng.next() % 3).map(|_| alphabet[(rng.next() % 4) as usize]).collect();
    reps.sort();
    reps.dedup();
    let reporters = HashSet::from_sorted(reps.clone()).unwrap();
    let e = (rng.next() % 4) as u32;
    let prior = (rng.next() % 9) as u32;
    let slot = match rng.next() % 4 {
        0 => u32::MAX,
        _ => (rng.next() % 9) as u32,
    };
    let author = (rng.next() % 6) as u16;
    let tickets = counter(rng);
    let out = validator_stats(e, &curr, &last, prior, slot, &assurers, author, tickets, &pre, &active, &reporters);
    let out_s = match &out {
        None => "-".to_string(),
        Some((c, l)) => format!("{}/{}", join(c, ",", vrec), join(l, ",", vrec)),
    };
    writeln!(
        w,
        "stat_val {e} {prior} {slot} {author} {tickets} {} {} {} {} {} {} {out_s}",
        join(&curr, ",", vrec),
        join(&last, ",", vrec),
        join(&assurers, ",", |a| a.to_string()),
        join(&lens, ",", |l| l.to_string()),
        join(&active, ",", |h| hex(h)),
        join(&reps, ",", |h| hex(h)),
    )
}

fn digest(rng: &mut Lcg) -> WorkDigest {
    WorkDigest {
        service: 0,
        code_hash: [0; 32],
        payload_hash: [0; 32],
        gas_limit: 0,
        result: WorkResult::Ok(vec![]),
        gas_used: counter(rng),
        import_count: counter(rng),
        extrinsic_count: counter(rng),
        extrinsic_size: counter(rng),
        export_count: counter(rng),
    }
}

fn report(rng: &mut Lcg) -> WorkReport {
    let digests: Vec<WorkDigest> = (0..rng.next() % 3).map(|_| digest(rng)).collect();
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: [0; 32],
            bundle_length: if rng.next() % 3 == 0 { u32::MAX } else { (rng.next() % 100) as u32 },
            erasure_root: [0; 32],
            erasure_shards: 0,
            segment_root: [0; 32],
            segment_count: if rng.next() % 3 == 0 { u16::MAX } else { (rng.next() % 100) as u16 },
        },
        context: RefineContext {
            anchor_hash: [0; 32],
            anchor_slot: 0,
            anchor_state_root: [0; 32],
            anchor_acc_out_log: [0; 32],
            lookup_anchor_hash: [0; 32],
            lookup_anchor_slot: 0,
            lookup_anchor_state_root: [0; 32],
            prerequisites: HashSet::empty(),
        },
        core: (rng.next() % 4) as u16,
        authorizer_hash: [0; 32],
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: HashDict::empty(),
        digests,
    }
}

/// A report as `core:bundle:segments:digests`, digests `g.i.x.z.e` joined by `;`.
fn report_s(r: &WorkReport) -> String {
    let ds = join(&r.digests, ";", |d| {
        format!("{}.{}.{}.{}.{}", d.gas_used, d.import_count, d.extrinsic_count, d.extrinsic_size, d.export_count)
    });
    format!("{}:{}:{}:{}", r.core, r.spec.bundle_length, r.spec.segment_count, ds)
}

/// `stat_core <cores> <incoming> <available> <bitfields> <out>`: bitfields as `0`/`1` strings
/// (`.` for an empty one), `out` `-` for `None`.
fn core_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let cores = (rng.next() % 4) as usize;
    let inc: Vec<WorkReport> = (0..rng.next() % 4).map(|_| report(rng)).collect();
    let av: Vec<WorkReport> = (0..rng.next() % 4).map(|_| report(rng)).collect();
    let bf: Vec<Vec<bool>> = (0..rng.next() % 4).map(|_| (0..rng.next() % 5).map(|_| rng.next() % 2 == 0).collect()).collect();
    let out = core_stats(cores, &inc, &av, &bf);
    let bits = |f: &Vec<bool>| {
        if f.is_empty() {
            ".".to_string()
        } else {
            f.iter().map(|&b| if b { '1' } else { '0' }).collect()
        }
    };
    let out_s = match &out {
        None => "-".to_string(),
        Some(c) => format!("+{}", join(c, ",", crec)),
    };
    writeln!(
        w,
        "stat_core {cores} {} {} {} {out_s}",
        join(&inc, ",", report_s),
        join(&av, ",", report_s),
        join(&bf, ",", bits)
    )
}

fn srec(r: &ServiceRecord) -> String {
    format!(
        "{}.{}.{}.{}.{}.{}.{}.{}.{}.{}.{}",
        r.provided_count,
        r.provided_size,
        r.refinement_count,
        r.refinement_gas,
        r.imports,
        r.xt_count,
        r.xt_size,
        r.exports,
        r.acc_count,
        r.acc_transfers,
        r.acc_gas
    )
}

/// `stat_svc <incoming> <preimages> <acc> <out>`: reports as their digests `s.g.i.x.z.e` joined by
/// `;` (`.` for none), preimages `s:len`, accumulation entries `s.n.t.g`; `out` `-` for `None`, else
/// `+` and the entries `s=record` in key order.
fn svc_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let svc = |rng: &mut Lcg| if rng.next() % 8 == 0 { u32::MAX - (rng.next() % 2) as u32 } else { (rng.next() % 5) as u32 };
    let inc: Vec<WorkReport> = (0..rng.next() % 4)
        .map(|_| {
            let mut r = report(rng);
            for d in r.digests.iter_mut() {
                d.service = svc(rng);
            }
            r
        })
        .collect();
    let pre: Vec<Preimage> = (0..rng.next() % 4).map(|_| Preimage { requester: svc(rng), blob: vec![7; (rng.next() % 4) as usize] }).collect();
    let acc: Vec<AccStat> = (0..rng.next() % 4)
        .map(|_| AccStat { service: svc(rng), count: rng.next() as u32, transfers: rng.next() as u32, gas: counter(rng) })
        .collect();
    let out = service_stats(&inc, &pre, &acc);
    let out_s = match &out {
        None => "-".to_string(),
        Some(m) => format!("+{}", join(m.as_slice(), ",", |e| format!("{}={}", e.key, srec(&e.value)))),
    };
    let rep = |r: &WorkReport| {
        if r.digests.is_empty() {
            ".".to_string()
        } else {
            r.digests
                .iter()
                .map(|d| format!("{}.{}.{}.{}.{}.{}", d.service, d.gas_used, d.import_count, d.extrinsic_count, d.extrinsic_size, d.export_count))
                .collect::<Vec<_>>()
                .join(";")
        }
    };
    writeln!(
        w,
        "stat_svc {} {} {} {out_s}",
        join(&inc, ",", rep),
        join(&pre, ",", |p| format!("{}:{}", p.requester, p.blob.len())),
        join(&acc, ",", |a| format!("{}.{}.{}.{}", a.service, a.count, a.transfers, a.gas))
    )
}

/// All statistics cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let alphabet: Vec<Hash> = (0..4)
        .map(|_| {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = rng.next() as u8;
            }
            h
        })
        .collect();
    for _ in 0..n / 10 {
        val_case(w, rng, &alphabet)?;
    }
    for _ in 0..n / 10 {
        core_case(w, rng)?;
    }
    for _ in 0..n / 10 {
        svc_case(w, rng)?;
    }
    Ok(())
}
