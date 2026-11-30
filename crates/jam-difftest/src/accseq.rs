//! Differential cases for Δ* and Δ+ (`crates/jam-accumulate/src/delta.rs`, `seq.rs`), checked by
//! `lean/DiffTest/JamAccSeq.lean`: the generated `seq.acc_seq` on the interpreter (`Interp`) against the
//! compiled Rust, on small generated states.
//!
//! `acc_seq <fuel> <g> <slot> <accounts> <priv> <xfers> <reports> <out>`
//!
//! - `accounts`: `;`-separated `<id>:<sup>:<supc>:<bal>:<sbal>:<memogas>:<code>`, where `<code>` is the
//!   hex of the code blob (a preimage, and the code hash is its hash) or `-` for no code. Programs:
//!   none, halt, yield (outputs 32 octets of read-only data, so 𝐛 gets an entry) and transfer (Ω_T to
//!   another service, so transfers cross rounds). Ψ_A enters at PC 5, so each program starts with five
//!   `fallthrough`s.
//! - `priv`: `<manager>:<delegator>:<registrar>:<assigners>:<always>` (`always`: `id.gas`, comma-separated).
//! - `xfers`: the initial deferred transfers, `/`-separated `<src>.<dst>.<sup>.<amount>.<gas>` (empty memo).
//! - `reports`: `/`-separated reports, each `,`-separated digests `<service>.<gas_limit>.<o|e>`.
//! - `out`: `ok|<j>|<accounts>|<priv>|<yields>|<gas uses>|<transfers>`, or `conflict.<id>` / `fuel`.

use std::io::{self, Write};

use jam_account::ServiceAccount;
use jam_hash::Blake2b256;
use jam_accumulate::accumulation::AccumulationError;
use jam_accumulate::ctx::PartialState;
use jam_accumulate::invoke::Interp;
use jam_accumulate::seq::acc_seq;
use jam_codec::{
    AvailabilitySpec, HashDict, HashSet, RefineContext, WorkDigest, WorkError, WorkReport, WorkResult,
};
use jam_collections::SortedMap;
use jam_pvm::blob::{encode_fixed, encode_nat};
use jam_pvm::memory::Memory;
use jam_work::{DeferredTransfer, Params};

use crate::{hex, Lcg};

/// Blake2b-256 from the `blake2` crate; the Lean side uses jam-lean's own `JAM.Blake2b.hash256`.
struct RefBlake2b;
impl Blake2b256 for RefBlake2b {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}
type B = RefBlake2b;

const MEMO: u32 = 8;

fn below(rng: &mut Lcg, n: u64) -> u64 {
    (rng.next() >> 32) % n
}

/// The chain parameters of every case (the Lean side builds the same, `DiffTest.JamAccSeq.params`).
pub fn params() -> Params {
    Params {
        item_deposit: 0, byte_deposit: 0, base_deposit: 0, core_count: 1, expunge_period: 32,
        epoch_len: 0, report_acc_gas: 0, package_auth_gas: 0, package_ref_gas: 0, block_acc_gas: 0,
        recent_history_len: 0, max_package_items: 0, max_report_deps: 0, max_block_tickets: 0,
        max_lookup_anchor_age: 0, auth_pool_size: 0, slot_seconds: 0, auth_queue_size: 0,
        rotation_period: 0, max_package_xts: 0, assurance_timeout: 0, max_auth_code_size: 0,
        max_input_size: 0, max_service_code_size: 4_000_000, max_package_imports: 0, max_report_var_size: 0,
        memo_size: MEMO, max_package_exports: 0, epoch_tail_start: 0,
    }
}

fn empty_account() -> ServiceAccount {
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

/// `load_imm φ_r ← v` (sign-extended from 32 bits).
fn load_imm(code: &mut Vec<u8>, mask: &mut Vec<bool>, r: u8, v: u32) {
    code.extend_from_slice(&[51, r]);
    code.extend_from_slice(&v.to_le_bytes());
    mask.extend_from_slice(&[true, false, false, false, false, false]);
}

/// A standard program blob: no metadata, read-only data `ro`, no stack, the instructions `code`.
fn std_blob(code: &[u8], mask: &[bool], ro: &[u8]) -> Vec<u8> {
    let mut p = Vec::new();
    encode_nat(0, &mut p);
    p.push(1);
    encode_nat(code.len() as u64, &mut p);
    p.extend_from_slice(code);
    let mut packed = vec![0u8; (mask.len() + 7) / 8];
    for (k, &m) in mask.iter().enumerate() {
        if m {
            packed[k / 8] |= 1 << (k % 8);
        }
    }
    p.extend_from_slice(&packed);
    let mut b = Vec::new();
    encode_nat(0, &mut b);
    encode_fixed(3, ro.len() as u64, &mut b);
    encode_fixed(3, 0, &mut b);
    encode_fixed(2, 0, &mut b);
    encode_fixed(3, 0, &mut b);
    b.extend_from_slice(ro);
    encode_fixed(4, p.len() as u64, &mut b);
    b.extend_from_slice(&p);
    b
}

/// A service's code: `None` (no code), halt, yield, or a transfer to `dst`.
fn program(rng: &mut Lcg, nacc: u64) -> Option<Vec<u8>> {
    let mut code = vec![1u8; 5];
    let mut mask = vec![true; 5];
    let mut ro = Vec::new();
    match below(rng, 5) {
        0 => return None,
        1 => {}
        2 => {
            // φ7 ← the read-only data at 2^16, φ8 ← 32: the output is 32 octets, a yield.
            ro = (0..32).map(|_| (rng.next() >> 56) as u8).collect();
            load_imm(&mut code, &mut mask, 7, 0x10000);
            load_imm(&mut code, &mut mask, 8, 32);
        }
        _ => {
            // Ω_T from self (φ7 = -1) to φ8, mode φ9, amount φ10, gas φ11, memo at φ12 (read-only data).
            ro = (0..MEMO).map(|_| (rng.next() >> 56) as u8).collect();
            load_imm(&mut code, &mut mask, 7, u32::MAX);
            load_imm(&mut code, &mut mask, 8, if below(rng, 6) == 0 { nacc as u32 } else { below(rng, nacc) as u32 });
            load_imm(&mut code, &mut mask, 9, if below(rng, 6) == 0 { below(rng, 5) as u32 } else { 0 });
            load_imm(&mut code, &mut mask, 10, if below(rng, 4) == 0 { 100_000 } else { below(rng, 300) as u32 });
            load_imm(&mut code, &mut mask, 11, below(rng, 200) as u32);
            load_imm(&mut code, &mut mask, 12, 0x10000);
            code.extend_from_slice(&[10, 22]);
            mask.extend_from_slice(&[true, false]);
        }
    }
    // jump_ind φ0: φ0 is 2^32 − 2^16 from the standard initialization, so this halts.
    code.extend_from_slice(&[50, 0]);
    mask.extend_from_slice(&[true, false]);
    Some(std_blob(&code, &mask, &ro))
}

fn join<T, F: Fn(&T) -> String>(xs: &[T], sep: &str, f: F) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(f).collect::<Vec<_>>().join(sep)
    }
}

fn report(digests: Vec<WorkDigest>) -> WorkReport {
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: [0; 32],
            bundle_length: 0,
            erasure_root: [0; 32],
            erasure_shards: 0,
            segment_root: [0; 32],
            segment_count: 0,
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
        core: 0,
        authorizer_hash: [0; 32],
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: HashDict::empty(),
        digests,
    }
}

/// The post-state summary (see `stateStr` in `lean/DiffTest/JamAccSeq.lean`).
fn state_str(e: &PartialState) -> String {
    let accs = join(e.accounts.as_slice(), ",", |en| {
        let a = &en.value;
        format!(
            "{}.{}.{}.{}.{}.{}.{}.{}",
            en.key, a.balance, a.supervisor_balance, a.items, a.octets, a.created, a.last_acc,
            a.preimages.as_slice().len()
        )
    });
    let al = join(e.always_acc.as_slice(), ",", |en| format!("{}.{}", en.key, en.value));
    let asg = join(&e.assigners, ",", |x| x.to_string());
    format!("{}|{}:{}:{}:{}:{}", accs, e.manager, e.delegator, e.registrar, asg, al)
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let params = params();
    let count = if crate::full_scale() { n / 40 } else { n / 400 };
    for _ in 0..count.max(4) {
        let nacc = 2 + below(rng, 3);
        let mut d: jam_account::Accounts = SortedMap::empty();
        let mut accs = Vec::new();
        for id in 0..nacc as u32 {
            let mut a = empty_account();
            let code = program(rng, nacc);
            if let Some(c) = &code {
                let h = B::hash256(c);
                a.preimages.insert(h, c.clone());
                a.code_hash = h;
            }
            a.supervisor = below(rng, nacc + 1) as u32;
            a.supervisor_created = below(rng, 3) as u32;
            a.balance = match below(rng, 3) {
                0 => below(rng, 50),
                1 => below(rng, 5000),
                _ => 1_000_000,
            };
            a.supervisor_balance = below(rng, 100);
            a.min_memo_gas = if below(rng, 3) == 0 { below(rng, 60) } else { 0 };
            accs.push(format!(
                "{id}:{}:{}:{}:{}:{}:{}",
                a.supervisor, a.supervisor_created, a.balance, a.supervisor_balance, a.min_memo_gas,
                code.as_ref().map_or("-".to_string(), |c| hex(c))
            ));
            d.insert(id, a);
        }
        let who = |rng: &mut Lcg| below(rng, nacc + 1) as u32;
        let manager = who(rng);
        let delegator = who(rng);
        let registrar = who(rng);
        let assigners = vec![who(rng)];
        let mut always: SortedMap<u32, u64> = SortedMap::empty();
        for _ in 0..1 + below(rng, 3) {
            always.insert(who(rng), if below(rng, 3) == 0 { below(rng, 50) } else { 1000 + below(rng, 3000) });
        }
        let pr = format!(
            "{manager}:{delegator}:{registrar}:{}:{}",
            join(&assigners, ",", |x: &u32| x.to_string()),
            join(always.as_slice(), ",", |en| format!("{}.{}", en.key, en.value))
        );
        let xfers: Vec<DeferredTransfer> = (0..below(rng, 3))
            .map(|_| DeferredTransfer {
                source: who(rng),
                dest: who(rng),
                dest_supervisor: below(rng, 4) == 0,
                amount: below(rng, 200),
                memo: vec![],
                gas: if below(rng, 2) == 0 { below(rng, 50) } else { 1000 + below(rng, 2000) },
            })
            .collect();
        let xs = join(&xfers, "/", |t| {
            format!("{}.{}.{}.{}.{}", t.source, t.dest, if t.dest_supervisor { 1 } else { 0 }, t.amount, t.gas)
        });
        let reports: Vec<WorkReport> = (0..below(rng, 3))
            .map(|_| {
                report(
                    (0..1 + below(rng, 2))
                        .map(|_| WorkDigest {
                            service: who(rng),
                            code_hash: [0; 32],
                            payload_hash: [0; 32],
                            gas_limit: if below(rng, 4) == 0 { below(rng, 100) } else { 1000 + below(rng, 3000) },
                            result: if below(rng, 3) == 0 { WorkResult::Err(WorkError::Panic) } else { WorkResult::Ok(vec![]) },
                            gas_used: 0,
                            import_count: 0,
                            extrinsic_count: 0,
                            extrinsic_size: 0,
                            export_count: 0,
                        })
                        .collect(),
                )
            })
            .collect();
        let rs = join(&reports, "/", |r| {
            join(&r.digests, ",", |dg| {
                format!("{}.{}.{}", dg.service, dg.gas_limit, if matches!(dg.result, WorkResult::Ok(_)) { "o" } else { "e" })
            })
        });
        let fuel: u128 = if below(rng, 8) == 0 { 1 } else { 2 + below(rng, 3) as u128 };
        let g: i128 = match below(rng, 4) {
            0 => below(rng, 2000) as i128,
            _ => 5000 + below(rng, 20000) as i128,
        };
        let slot = 10 + below(rng, 40) as u32;
        let e = PartialState {
            accounts: d,
            staging: vec![],
            auth_queue: vec![],
            manager,
            assigners,
            delegator,
            registrar,
            always_acc: always.clone(),
        };
        let mut inv = Interp;
        let out = match acc_seq::<Interp, Memory, B>(&mut inv, &params, &[0; 32], slot, fuel, g, &xfers, &reports, e, &always) {
            Ok((j, e2, b, u, td)) => format!(
                "ok|{j}|{}|{}|{}|{}",
                state_str(&e2),
                join(&b, ",", |(s, h)| format!("{s}.{}", hex(h))),
                join(&u, ",", |(s, x)| format!("{s}.{x}")),
                join(&td, ",", |t| format!(
                    "{}.{}.{}.{}.{}",
                    t.source, t.dest, if t.dest_supervisor { 1 } else { 0 }, t.amount, t.gas
                ))
            ),
            Err(AccumulationError::NewServiceConflict(id)) => format!("conflict.{id}"),
            Err(AccumulationError::FuelExhausted) => "fuel".to_string(),
        };
        writeln!(w, "acc_seq {fuel} {g} {slot} {} {pr} {xs} {rs} {out}", join(&accs, ";", |s| s.clone()))?;
    }
    Ok(())
}
