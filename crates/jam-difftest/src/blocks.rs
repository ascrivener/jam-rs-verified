//! Differential cases for jam-codec's block and state entries (`Credential`, `Guarantee`,
//! `Assurance`, `AvailAssignment`, `encode_bits`). Each line is checked by
//! `lean/DiffTest/JamBlocks.lean`. The text forms here are shared with the assurances and reports
//! cases.

use std::io::{self, Write};

use jam_codec::{
    Assurance, AvailAssignment, AvailabilitySpec, Credential, Encode, Guarantee, HashDict, HashPair,
    HashSet, RefineContext, WorkDigest, WorkError, WorkReport, WorkResult,
};

use crate::{hex, Lcg};

/// A choice in `0..k` from the generator's high bits (its low bits have short periods, which skews
/// small moduli).
pub fn rr(rng: &mut Lcg, k: u64) -> u64 {
    (rng.next() >> 32) % k
}

pub fn hash(rng: &mut Lcg) -> [u8; 32] {
    core::array::from_fn(|_| rng.next() as u8)
}

pub fn sig(rng: &mut Lcg) -> [u8; 64] {
    core::array::from_fn(|_| rng.next() as u8)
}

/// `-` for an empty list, else the items joined by `sep`.
pub fn join(items: Vec<String>, sep: &str) -> String {
    if items.is_empty() {
        "-".to_string()
    } else {
        items.join(sep)
    }
}

/// Bits as a string of `0`/`1` (`-` if empty).
pub fn bits_text(bs: &[bool]) -> String {
    join(bs.iter().map(|&b| if b { "1" } else { "0" }.to_string()).collect(), "")
}

/// A digest as text: its 10 fields joined by `/` (the `work_digest` order of `codec.rs`).
pub fn digest_text(d: &WorkDigest) -> String {
    let r = match &d.result {
        WorkResult::Ok(o) => format!("ok:{}", hex(o)),
        WorkResult::Err(e) => format!(
            "err:{}",
            match e {
                WorkError::OutOfGas => 1,
                WorkError::Panic => 2,
                WorkError::BadExports => 3,
                WorkError::Oversize => 4,
                WorkError::Bad => 5,
                WorkError::Big => 6,
            }
        ),
    };
    [
        d.service.to_string(),
        hex(&d.code_hash),
        hex(&d.payload_hash),
        d.gas_limit.to_string(),
        r,
        d.gas_used.to_string(),
        d.import_count.to_string(),
        d.extrinsic_count.to_string(),
        d.extrinsic_size.to_string(),
        d.export_count.to_string(),
    ]
    .join("/")
}

/// A report as one token: `spec|context|core|authorizer|auth_gas|trace|lookup|digests`, with `spec`
/// and `context` fields joined by `/` (prerequisites comma-separated), `lookup` as comma-separated
/// `key:value`, and `digests` comma-separated (`-` for an empty list).
pub fn report_text(r: &WorkReport) -> String {
    let s = &r.spec;
    let sf = [
        hex(&s.package_hash),
        s.bundle_length.to_string(),
        hex(&s.erasure_root),
        s.erasure_shards.to_string(),
        hex(&s.segment_root),
        s.segment_count.to_string(),
    ]
    .join("/");
    let c = &r.context;
    let cf = [
        hex(&c.anchor_hash),
        c.anchor_slot.to_string(),
        hex(&c.anchor_state_root),
        hex(&c.anchor_acc_out_log),
        hex(&c.lookup_anchor_hash),
        c.lookup_anchor_slot.to_string(),
        hex(&c.lookup_anchor_state_root),
        join(c.prerequisites.as_slice().iter().map(|h| hex(h)).collect(), ","),
    ]
    .join("/");
    let lf = join(
        r.segment_root_lookup.as_slice().iter().map(|p| format!("{}:{}", hex(&p.key), hex(&p.value))).collect(),
        ",",
    );
    let df = join(r.digests.iter().map(digest_text).collect(), ",");
    [sf, cf, r.core.to_string(), hex(&r.authorizer_hash), r.auth_gas_used.to_string(), hex(&r.auth_trace), lf, df]
        .join("|")
}

/// A guarantee as one token: `report#slot#credentials`, credentials comma-separated `v:sig`.
pub fn guarantee_text(g: &Guarantee) -> String {
    let cs = join(g.credential.iter().map(|c| format!("{}:{}", c.validator, hex(&c.signature))).collect(), ",");
    format!("{}#{}#{}", report_text(&g.report), g.slot, cs)
}

/// An assignment of ρ as one token: `-` for none, else `guarantee@time`.
pub fn assignment_text(a: &Option<AvailAssignment>) -> String {
    match a {
        None => "-".to_string(),
        Some(a) => format!("{}@{}", guarantee_text(&a.guarantee), a.time),
    }
}

/// ρ as one token: assignments joined by `~` (`.` for an empty ρ).
pub fn rho_text(rho: &[Option<AvailAssignment>]) -> String {
    if rho.is_empty() {
        ".".to_string()
    } else {
        rho.iter().map(assignment_text).collect::<Vec<_>>().join("~")
    }
}

/// Encodings of ρ: each assignment's encoding in hex, `-` for none, joined by `,` (`.` if empty).
pub fn rho_encoding(rho: &[Option<AvailAssignment>]) -> String {
    if rho.is_empty() {
        return ".".to_string();
    }
    rho.iter()
        .map(|a| match a {
            None => "-".to_string(),
            Some(a) => {
                let mut e = Vec::new();
                a.encode(&mut e);
                hex(&e)
            }
        })
        .collect::<Vec<_>>()
        .join(",")
}

pub fn gen_digest(rng: &mut Lcg) -> WorkDigest {
    let k = rr(rng, 7);
    let result = if k == 0 {
        WorkResult::Ok((0..(rr(rng, 60)) as usize).map(|_| rng.next() as u8).collect())
    } else {
        WorkResult::Err(match k {
            1 => WorkError::OutOfGas,
            2 => WorkError::Panic,
            3 => WorkError::BadExports,
            4 => WorkError::Oversize,
            5 => WorkError::Bad,
            _ => WorkError::Big,
        })
    };
    WorkDigest {
        service: rng.next() as u32,
        code_hash: hash(rng),
        payload_hash: hash(rng),
        gas_limit: rng.next(),
        result,
        gas_used: rng.spread(),
        import_count: rng.spread(),
        extrinsic_count: rng.spread(),
        extrinsic_size: rng.spread(),
        export_count: rng.spread(),
    }
}

pub fn gen_report(rng: &mut Lcg) -> WorkReport {
    let mut p: Vec<[u8; 32]> = (0..(rr(rng, 3)) as usize).map(|_| hash(rng)).collect();
    p.sort();
    p.dedup();
    let mut keys: Vec<[u8; 32]> = (0..(rr(rng, 3)) as usize).map(|_| hash(rng)).collect();
    keys.sort();
    keys.dedup();
    let pairs: Vec<HashPair> = keys.into_iter().map(|k| HashPair { key: k, value: hash(rng) }).collect();
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: hash(rng),
            bundle_length: rng.next() as u32,
            erasure_root: hash(rng),
            erasure_shards: rng.next() as u16,
            segment_root: hash(rng),
            segment_count: rng.next() as u16,
        },
        context: RefineContext {
            anchor_hash: hash(rng),
            anchor_slot: rng.next() as u32,
            anchor_state_root: hash(rng),
            anchor_acc_out_log: hash(rng),
            lookup_anchor_hash: hash(rng),
            lookup_anchor_slot: rng.next() as u32,
            lookup_anchor_state_root: hash(rng),
            prerequisites: HashSet::from_sorted(p).unwrap(),
        },
        core: rng.next() as u16,
        authorizer_hash: hash(rng),
        auth_gas_used: rng.spread(),
        auth_trace: (0..(rr(rng, 40)) as usize).map(|_| rng.next() as u8).collect(),
        segment_root_lookup: HashDict::from_sorted(pairs).unwrap(),
        digests: (0..(rr(rng, 3))).map(|_| gen_digest(rng)).collect(),
    }
}

pub fn gen_guarantee(rng: &mut Lcg) -> Guarantee {
    Guarantee {
        report: gen_report(rng),
        slot: rng.next() as u32,
        credential: (0..(rr(rng, 4))).map(|_| Credential { validator: rng.next() as u16, signature: sig(rng) }).collect(),
    }
}

fn enc<T: Encode>(x: &T) -> String {
    let mut e = Vec::new();
    x.encode(&mut e);
    hex(&e)
}

/// All block-entry cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // `encode_bits <bits> <prefix> <out>`; `credential <v> <sig> <out>`;
    // `assurance <bits> <v> <sig> <out>`.
    for _ in 0..n / 20 {
        let bs: Vec<bool> = (0..(rr(rng, 40)) as usize).map(|_| rr(rng, 2) == 0).collect();
        let pre: Vec<u8> = (0..(rr(rng, 4)) as usize).map(|_| rng.next() as u8).collect();
        let mut out = pre.clone();
        jam_codec::encode_bits(&bs, &mut out);
        writeln!(w, "encode_bits {} {} {}", bits_text(&bs), hex(&pre), hex(&out))?;
        let c = Credential { validator: rng.next() as u16, signature: sig(rng) };
        writeln!(w, "credential {} {} {}", c.validator, hex(&c.signature), enc(&c))?;
        let a = Assurance { bitfield: bs, assurer: rng.next() as u16, signature: sig(rng) };
        writeln!(w, "assurance {} {} {} {}", bits_text(&a.bitfield), a.assurer, hex(&a.signature), enc(&a))?;
    }
    // `guarantee <g> <out>`; `avail_assignment <a> <out>`.
    for _ in 0..n / 200 {
        let g = gen_guarantee(rng);
        writeln!(w, "guarantee {} {}", guarantee_text(&g), enc(&g))?;
        let a = AvailAssignment { guarantee: g, time: rng.next() as u32 };
        let e = enc(&a);
        writeln!(w, "avail_assignment {} {}", assignment_text(&Some(a)), e)?;
    }
    Ok(())
}
