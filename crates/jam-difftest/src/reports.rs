//! Differential cases for `jam_reports` (GP §11.3–11.5, jam-lean `JAM.guarantees`). Each line is
//! checked by `lean/DiffTest/JamReports.lean`.
//!
//! Crypto: Blake2b-256 from the `blake2` crate (jam-lean's on the Lean side), the stub `EdVerify` of
//! `assurances.rs`, and a stub `LookupAnchor` (known unless the lookup-anchor slot is a multiple of
//! 7), the same on both sides. Inputs are built to pass the checks (the signers assigned to the
//! report's core under $\mathbf{M}$, anchors and authorizers present, services funded); then one
//! field is perturbed with some probability, so each check's rejection path also runs.

use std::io::{self, Write};

use jam_account::ServiceAccount;
use jam_codec::{
    AvailAssignment, AvailabilitySpec, Credential, Guarantee, HashDict, HashSet, RefineContext,
    WorkDigest, WorkReport, WorkResult,
};
use jam_collections::{Entry, SortedMap, SortedSet};
use jam_reports::{guarantees, LookupAnchor, RecentBlock, ReportsInput};
use jam_work::Params;

use crate::assurances::{Blake2b256, StubEd};
use crate::blocks::{rr, gen_guarantee, guarantee_text, hash, join, rho_encoding, rho_text, sig};
use crate::{hex, Lcg};

/// Known unless the lookup-anchor slot is a multiple of 7.
pub struct StubAnchor;
impl LookupAnchor for StubAnchor {
    fn known(&self, x: &RefineContext) -> bool {
        x.lookup_anchor_slot % 7 != 0
    }
}

/// Tiny-like parameters (2 cores, rotation 4, epoch 12), as `work_params`' 29 fields.
/// Not jam-lean's `Params.tiny`: 𝖶_A and 𝖶_I differ (64,000 and 13,000,000 here; docs/findings.md R2).
fn params() -> (Params, String) {
    let p = Params {
        item_deposit: 10, byte_deposit: 1, base_deposit: 100, core_count: 2, expunge_period: 32,
        epoch_len: 12, report_acc_gas: 10_000_000, package_auth_gas: 50_000_000,
        package_ref_gas: 1_000_000_000, block_acc_gas: 20_000_000, recent_history_len: 8,
        max_package_items: 16, max_report_deps: 8, max_block_tickets: 3, max_lookup_anchor_age: 24,
        auth_pool_size: 8, slot_seconds: 6, auth_queue_size: 80, rotation_period: 4,
        max_package_xts: 128, assurance_timeout: 5, max_auth_code_size: 64_000,
        max_input_size: 13_000_000, max_service_code_size: 4_000_000, max_package_imports: 3072,
        max_report_var_size: 49_152, memo_size: 128, max_package_exports: 3072, epoch_tail_start: 10,
    };
    let f = [
        p.item_deposit, p.byte_deposit, p.base_deposit, p.core_count as u64, p.expunge_period as u64,
        p.epoch_len as u64, p.report_acc_gas, p.package_auth_gas, p.package_ref_gas, p.block_acc_gas,
        p.recent_history_len as u64, p.max_package_items as u64, p.max_report_deps as u64,
        p.max_block_tickets as u64, p.max_lookup_anchor_age as u64, p.auth_pool_size as u64,
        p.slot_seconds as u64, p.auth_queue_size as u64, p.rotation_period as u64,
        p.max_package_xts as u64, p.assurance_timeout as u64, p.max_auth_code_size as u64,
        p.max_input_size as u64, p.max_service_code_size as u64, p.max_package_imports as u64,
        p.max_report_var_size as u64, p.memo_size as u64, p.max_package_exports as u64,
        p.epoch_tail_start as u64,
    ];
    (p, f.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

fn account(code_hash: [u8; 32], min_acc_gas: u64) -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(), preimages: SortedMap::empty(), items: 0, octets: 0, gratis: 0,
        code_hash, balance: 0, supervisor: 0, supervisor_created: 0, supervisor_balance: 0,
        min_acc_gas, min_memo_gas: 0, created: 0, last_acc: 0, parent: 0,
    }
}

fn hashes(xs: &[[u8; 32]]) -> String {
    join(xs.iter().map(|h| hex(h)).collect(), ",")
}

/// `guarantees <params> <slot> <active> <previous> <e2> <e3> <offenders> <recent> <pools> <known>
/// <delta> <rho> <xs> <out>`: hash lists comma-separated; `recent` `~`-separated blocks
/// `h/s/a/slot/k:v,…`; `pools` `~`-separated hash lists; `delta` comma-separated
/// `id:code_hash:min_acc_gas`; `xs` `~`-separated guarantees (`blocks.rs`); `out` is
/// `err:<index>` or `ok:<rho′>;<reporters>;<reported>`.
fn guarantees_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (p, pf) = params();
    let v = 6usize;
    let slot = 100 + (rr(rng, 30)) as u32;
    let active: Vec<[u8; 32]> = (0..v).map(|_| hash(rng)).collect();
    let previous: Vec<[u8; 32]> = (0..v).map(|_| hash(rng)).collect();
    let mut offenders: Vec<[u8; 32]> = if rr(rng, 4) == 0 { vec![active[(rr(rng, 6)) as usize]] } else { vec![] };
    offenders.sort();
    // Recent blocks, with a reported package or two.
    let mut recent = Vec::new();
    let mut recent_s = Vec::new();
    for _ in 0..1 + rr(rng, 2) {
        let (h, s, a) = (hash(rng), hash(rng), hash(rng));
        let mut keys: Vec<[u8; 32]> = (0..rr(rng, 3)).map(|_| hash(rng)).collect();
        keys.sort();
        keys.dedup();
        let ents: Vec<Entry<[u8; 32], [u8; 32]>> = keys.iter().map(|k| Entry { key: *k, value: hash(rng) }).collect();
        let es = join(ents.iter().map(|e| format!("{}:{}", hex(&e.key), hex(&e.value))).collect(), ",");
        let bslot = slot - (rr(rng, 5)) as u32;
        recent_s.push(format!("{}/{}/{}/{}/{}", hex(&h), hex(&s), hex(&a), bslot, es));
        recent.push(RecentBlock { header_hash: h, state_root: s, acc_root: a, slot: bslot, reported: SortedMap::from_sorted(ents).unwrap() });
    }
    let pools: Vec<Vec<[u8; 32]>> = (0..2).map(|_| (0..1 + rr(rng, 3)).map(|_| hash(rng)).collect()).collect();
    let mut known: Vec<[u8; 32]> = (0..rr(rng, 3)).map(|_| hash(rng)).collect();
    known.sort();
    known.dedup();
    // Services.
    let svc: Vec<(u32, [u8; 32], u64)> = (0..1 + rr(rng, 2)).map(|k| (k as u32 * 7 + 1, hash(rng), rr(rng, 1000))).collect();
    let mut delta = SortedMap::empty();
    for (id, c, g) in &svc {
        delta.insert(*id, account(*c, *g));
    }
    let delta_s = join(svc.iter().map(|(id, c, g)| format!("{id}:{}:{g}", hex(c))).collect(), ",");
    let i = ReportsInput {
        slot,
        active_ed: active.clone(),
        previous_ed: previous.clone(),
        entropy2: hash(rng),
        entropy3: hash(rng),
        offenders: SortedSet::from_sorted(offenders.clone()).unwrap(),
        recent: recent,
        auth_pools: pools.clone(),
        known: SortedSet::from_sorted(known.clone()).unwrap(),
    };
    let cur = jam_reports::assign::assignments::<Blake2b256>(&p, &i);
    // ρ: mostly free cores.
    let rho: Vec<Option<AvailAssignment>> = (0..2)
        .map(|_| if rr(rng, 4) == 0 { Some(AvailAssignment { guarantee: gen_guarantee(rng), time: slot - 3 }) } else { None })
        .collect();
    // Guarantees on increasing cores.
    let cores: Vec<u16> = (0..2u16).filter(|_| rr(rng, 3) != 0).collect();
    let mut xs: Vec<Guarantee> = Vec::new();
    let mut pkgs: Vec<[u8; 32]> = Vec::new();
    for &c in &cores {
        let rb = &i.recent[(rr(rng, i.recent.len() as u64)) as usize];
        let nd = 1 + rr(rng, 2);
        let mut digests = Vec::new();
        let mut exports = 0u16;
        for _ in 0..nd {
            let (id, ch, g) = svc[(rr(rng, svc.len() as u64)) as usize];
            let e = (rr(rng, 3)) as u16;
            exports += e;
            digests.push(WorkDigest {
                service: id, code_hash: ch, payload_hash: hash(rng), gas_limit: g + rr(rng, 100),
                result: WorkResult::Ok((0..rr(rng, 8)).map(|_| rng.next() as u8).collect()),
                gas_used: rr(rng, 1000), import_count: rr(rng, 3), extrinsic_count: rr(rng, 3),
                extrinsic_size: rr(rng, 100), export_count: e as u64,
            });
        }
        let pkg = hash(rng);
        pkgs.push(pkg);
        let report = WorkReport {
            spec: AvailabilitySpec { package_hash: pkg, bundle_length: (rr(rng, 1000)) as u32,
                erasure_root: hash(rng), erasure_shards: v as u16, segment_root: hash(rng), segment_count: exports },
            context: RefineContext {
                anchor_hash: rb.header_hash, anchor_slot: rb.slot, anchor_state_root: rb.state_root,
                anchor_acc_out_log: rb.acc_root, lookup_anchor_hash: hash(rng),
                lookup_anchor_slot: slot - (rr(rng, 10)) as u32, lookup_anchor_state_root: hash(rng),
                prerequisites: HashSet::empty(),
            },
            core: c,
            authorizer_hash: pools[c as usize][(rr(rng, pools[c as usize].len() as u64)) as usize],
            auth_gas_used: rr(rng, 1000),
            auth_trace: (0..rr(rng, 8)).map(|_| rng.next() as u8).collect(),
            segment_root_lookup: HashDict::empty(),
            digests,
        };
        let mut signers: Vec<u16> = (0..v as u16).filter(|&k| cur.cores[k as usize] == c as u64).collect();
        signers.truncate(2 + (rr(rng, 2)) as usize);
        let credential = signers
            .iter()
            .map(|&k| {
                let mut s = sig(rng);
                s[0] = cur.keys[k as usize][0];
                Credential { validator: k, signature: s }
            })
            .collect();
        xs.push(Guarantee { report, slot, credential });
    }
    // One perturbation, with some probability.
    if !xs.is_empty() && rr(rng, 2) == 0 {
        let j = (rr(rng, xs.len() as u64)) as usize;
        let g = &mut xs[j];
        match rr(rng, 12) {
            0 => g.report.core = 2 + (rr(rng, 3)) as u16,
            1 => g.slot = slot + 1,
            2 => g.report.spec.erasure_shards += 1,
            3 => if let Some(c) = g.credential.first_mut() { c.signature[0] ^= 1 },
            4 => g.report.digests[0].gas_limit = 0,
            5 => g.report.digests[0].service = 999,
            6 => g.report.digests[0].code_hash[0] ^= 1,
            7 => g.report.context.anchor_hash[0] ^= 1,
            8 => g.report.context.lookup_anchor_slot = 7 * ((slot / 7) - 1),
            9 => g.report.authorizer_hash[0] ^= 1,
            10 => g.report.spec.segment_count = g.report.spec.segment_count.wrapping_add(1),
            _ => g.credential.reverse(),
        }
    }
    if xs.len() == 2 && rr(rng, 10) == 0 {
        xs.swap(0, 1);
    }
    let xs_s = if xs.is_empty() { ".".to_string() } else { xs.iter().map(guarantee_text).collect::<Vec<_>>().join("~") };
    let rho_s = rho_text(&rho);
    let recent_text = recent_s.join("~");
    let pools_s = pools.iter().map(|p| hashes(p)).collect::<Vec<_>>().join("~");
    let head = format!(
        "guarantees {pf} {slot} {} {} {} {} {} {recent_text} {pools_s} {} {delta_s} {rho_s} {xs_s}",
        hashes(&active), hashes(&previous), hex(&i.entropy2), hex(&i.entropy3), hashes(&offenders), hashes(&known)
    );
    let out = match guarantees::<Blake2b256, StubEd, StubAnchor>(&p, &StubAnchor, &i, &delta, rho, xs) {
        Err(e) => format!("err:{}", e as u8),
        Ok(o) => format!(
            "ok:{};{};{}",
            rho_encoding(&o.assignments),
            hashes(o.reporters.as_slice()),
            join(o.reported.as_slice().iter().map(|e| format!("{}:{}", hex(&e.key), hex(&e.value))).collect(), ",")
        ),
    };
    let _ = pkgs;
    writeln!(w, "{head} {out}")
}

/// All reports cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 200 {
        guarantees_case(w, rng)?;
    }
    Ok(())
}
