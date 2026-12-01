//! σ from the fuzzer's key-values: the inverse of `jam_block::serialize::serialize_state`
//! (GP v0.8.1 §D.1 and Appendix C). Glue, not proved.
//!
//! The same decoding as the jam-vectors trace harness (`crates/jam-vectors/tests/traces.rs`), which
//! checks it on every pre- and post-state of the v0.8.1 traces (round trip and state root). Where a
//! component holds a GP term that `jam_codec` decodes (work reports, guarantees), the proved
//! `jam_codec` decoder is used.
//!
//! Every set and dictionary is built by its type's checked constructor (`from_sorted`) or by
//! order-keeping `insert`, so the order invariants of `StateInvR` hold of the result by
//! construction. Nothing else of `StateInv`/`StateInvR` is checked: the fuzzer's states are taken
//! as given (see docs/fuzz-target.md).

use jam_accumulate::accumulation::ReadyEntry;
use jam_account::{Key27, ServiceAccount};
use jam_block::serialize::{key_of_preimage, serialize_state};
use jam_block::state::State;
use jam_codec::{AvailAssignment, DecodeAt, Guarantee, RecentBlock, Ticket, ValidatorKey, WorkReport};
use jam_collections::{Entry, SortedMap};
use jam_disputes::DisputesState;
use jam_hash::blake2b::Blake2b;
use jam_hash::Blake2b256;
use jam_safrole::SealKeys;
use jam_statistics::{CoreRecord, ServiceRecord, ValidatorRecord};
use jam_work::Params;

use crate::reader::{Res, R};

/// A state's key-values, 31-octet keys.
pub type Kvs = Vec<([u8; 31], Vec<u8>)>;

/// `serialize_state(s)` as key-values, ascending by key.
pub fn kvs_of(s: &State) -> Kvs {
    serialize_state::<Blake2b>(s).as_slice().iter().map(|e| (e.key.0, e.value.clone())).collect()
}

fn with<T>(r: &mut R, f: impl Fn(&[u8], usize) -> Option<(T, usize)>, what: &str) -> Res<T> {
    match f(r.b, r.p) {
        None => Err(format!("bad {what} at {}", r.p)),
        Some((v, q)) => {
            r.p = q;
            Ok(v)
        }
    }
}

fn work_report(r: &mut R) -> Res<WorkReport> {
    with(r, jam_codec::work_report_at, "work report")
}

fn guarantee(r: &mut R) -> Res<Guarantee> {
    with(r, Guarantee::decode_at, "guarantee")
}

fn ticket(r: &mut R) -> Res<Ticket> {
    with(r, jam_codec::ticket_at, "ticket")
}

fn vkey(r: &mut R) -> Res<ValidatorKey> {
    r.arr::<336>()
}

fn val_record(r: &mut R) -> Res<ValidatorRecord> {
    Ok(ValidatorRecord {
        blocks: r.nat()?,
        tickets: r.nat()?,
        preimages: r.nat()?,
        preimages_size: r.nat()?,
        guarantees: r.nat()?,
        assurances: r.nat()?,
    })
}

fn core_record(r: &mut R) -> Res<CoreRecord> {
    Ok(CoreRecord {
        da_load: r.nat()?,
        popularity: r.nat()?,
        imports: r.nat()?,
        xt_count: r.nat()?,
        xt_size: r.nat()?,
        exports: r.nat()?,
        bundle_len: r.nat()?,
        gas_used: r.nat()?,
    })
}

fn service_record(r: &mut R) -> Res<ServiceRecord> {
    Ok(ServiceRecord {
        provided_count: r.nat()?,
        provided_size: r.nat()?,
        refinement_count: r.nat()?,
        refinement_gas: r.nat()?,
        imports: r.nat()?,
        xt_count: r.nat()?,
        xt_size: r.nat()?,
        exports: r.nat()?,
        acc_count: r.nat()?,
        acc_transfers: r.nat()?,
        acc_gas: r.nat()?,
    })
}

fn sorted_map<K: jam_collections::Key, V>(v: Vec<(K, V)>, what: &str) -> Res<SortedMap<K, V>> {
    SortedMap::from_sorted(v.into_iter().map(|(key, value)| Entry { key, value }).collect())
        .ok_or_else(|| format!("{what}: keys not strictly ascending"))
}

fn account_info(v: &[u8]) -> Res<ServiceAccount> {
    let mut r = R::new(v);
    let version = r.nat()?;
    if version != 0 {
        return Err(format!("account version {version}"));
    }
    let code_hash = r.hash()?;
    let supervisor = r.fixed(4)? as u32;
    let supervisor_created = r.fixed(4)? as u32;
    let balance = r.fixed(8)?;
    let supervisor_balance = r.fixed(8)?;
    let min_acc_gas = r.fixed(8)?;
    let min_memo_gas = r.fixed(8)?;
    let octets = r.fixed(8)?;
    let gratis = r.fixed(8)?;
    let items = r.fixed(4)? as u32;
    let created = r.fixed(4)? as u32;
    let last_acc = r.fixed(4)? as u32;
    let parent = r.fixed(4)? as u32;
    r.end()?;
    Ok(ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items,
        octets,
        gratis,
        code_hash,
        balance,
        supervisor,
        supervisor_created,
        supervisor_balance,
        min_acc_gas,
        min_memo_gas,
        created,
        last_acc,
        parent,
    })
}

/// $C(255, s)$: octet 0 is 255, octets 1, 3, 5, 7 hold $\mathcal{E}_4(s)$, the rest are 0.
fn is_info_key(k: &[u8; 31]) -> bool {
    k[0] == 255 && (0..31).all(|j| [0, 1, 3, 5, 7].contains(&j) || k[j] == 0)
}

/// $C(i)$ for a state component $1 \le i \le 16$.
fn is_component_key(k: &[u8; 31]) -> bool {
    k[0] >= 1 && k[0] <= 16 && k[1..].iter().all(|&x| x == 0)
}

/// σ from its key-values. Fails when a component is missing or malformed, or a key belongs to a
/// service without an account.
pub fn decode_state(p: &Params, kvs: &[([u8; 31], Vec<u8>)]) -> Res<State> {
    let c = p.core_count as usize;
    let e = p.epoch_len as usize;
    let get = |i: u8| -> Res<R> {
        let mut k = [0u8; 31];
        k[0] = i;
        kvs.iter().find(|(kk, _)| *kk == k).map(|(_, v)| R::new(v)).ok_or_else(|| format!("no C({i})"))
    };
    let ctx = |i: u8, e: String| format!("C({i}): {e}");

    let mut r = get(1)?;
    let auth_pools = r.seq(c, |r| r.var_seq(|r| r.hash())).map_err(|x| ctx(1, x))?;
    r.end().map_err(|x| ctx(1, x))?;

    let mut r = get(2)?;
    let q = p.auth_queue_size as usize;
    let auth_queue = r.seq(c, |r| r.seq(q, |r| r.hash())).map_err(|x| ctx(2, x))?;
    r.end().map_err(|x| ctx(2, x))?;

    let mut r = get(3)?;
    let recent_history = r
        .var_seq(|r| {
            let header_hash = r.hash()?;
            let acc_root = r.hash()?;
            let state_root = r.hash()?;
            let slot = r.fixed(4)? as u32;
            let rep = r.var_seq(|r| Ok((r.hash()?, r.hash()?)))?;
            Ok(RecentBlock { header_hash, state_root, acc_root, slot, reported: sorted_map(rep, "β_H reported")? })
        })
        .map_err(|x| ctx(3, x))?;
    let belt = r.var_seq(|r| r.opt(|r| r.hash())).map_err(|x| ctx(3, x))?;
    r.end().map_err(|x| ctx(3, x))?;

    let mut r = get(4)?;
    let (pending, ring_root, seal_keys, accumulator) = (|| -> Res<_> {
        let pending = r.var_seq(vkey)?;
        let ring_root = r.take(144)?.to_vec();
        let seal_keys = match r.nat()? {
            0 => SealKeys::Tickets(r.seq(e, ticket)?),
            1 => SealKeys::Keys(r.seq(e, |r| r.hash())?),
            k => return Err(format!("bad γ_S discriminator {k}")),
        };
        let accumulator = r.var_seq(ticket)?;
        r.end()?;
        Ok((pending, ring_root, seal_keys, accumulator))
    })()
    .map_err(|x| ctx(4, x))?;

    let mut r = get(5)?;
    let disputes = (|| -> Res<_> {
        let d = DisputesState {
            good: r.sorted_hashes()?,
            bad: r.sorted_hashes()?,
            wonky: r.sorted_hashes()?,
            offenders: r.sorted_hashes()?,
        };
        r.end()?;
        Ok(d)
    })()
    .map_err(|x| ctx(5, x))?;

    let mut r = get(6)?;
    let eta = (|| -> Res<_> { Ok([r.hash()?, r.hash()?, r.hash()?, r.hash()?]) })().map_err(|x| ctx(6, x))?;
    r.end().map_err(|x| ctx(6, x))?;

    let keys = |i: u8| -> Res<Vec<ValidatorKey>> {
        let mut r = get(i)?;
        let v = r.var_seq(vkey).map_err(|x| ctx(i, x))?;
        r.end().map_err(|x| ctx(i, x))?;
        Ok(v)
    };
    let staging = keys(7)?;
    let active = keys(8)?;
    let prev = keys(9)?;

    let mut r = get(10)?;
    let avail = r
        .seq(c, |r| r.opt(|r| Ok(AvailAssignment { guarantee: guarantee(r)?, time: r.fixed(4)? as u32 })))
        .map_err(|x| ctx(10, x))?;
    r.end().map_err(|x| ctx(10, x))?;

    let mut r = get(11)?;
    let tau = r.fixed(4).map_err(|x| ctx(11, x))? as u32;
    r.end().map_err(|x| ctx(11, x))?;

    let mut r = get(12)?;
    let (manager, assigners, delegator, registrar, always_acc) = (|| -> Res<_> {
        let m = r.fixed(4)? as u32;
        let a = r.seq(c, |r| Ok(r.fixed(4)? as u32))?;
        let v = r.fixed(4)? as u32;
        let rr = r.fixed(4)? as u32;
        let z = r.var_seq(|r| Ok((r.fixed(4)? as u32, r.fixed(8)?)))?;
        r.end()?;
        Ok((m, a, v, rr, sorted_map(z, "χ_Z")?))
    })()
    .map_err(|x| ctx(12, x))?;

    let mut r = get(13)?;
    let (val_stats, val_stats_last, core_stats, service_stats) = (|| -> Res<_> {
        let v = r.var_seq(val_record)?;
        let l = r.var_seq(val_record)?;
        let cs = r.seq(c, core_record)?;
        let s = r.var_seq(|r| Ok((r.fixed(4)? as u32, service_record(r)?)))?;
        r.end()?;
        Ok((v, l, cs, sorted_map(s, "π_S")?))
    })()
    .map_err(|x| ctx(13, x))?;

    let mut r = get(14)?;
    let ready = r
        .seq(e, |r| r.var_seq(|r| Ok(ReadyEntry { report: work_report(r)?, deps: r.hash_set()? })))
        .map_err(|x| ctx(14, x))?;
    r.end().map_err(|x| ctx(14, x))?;

    let mut r = get(15)?;
    let accumulated = r.seq(e, |r| r.hash_set()).map_err(|x| ctx(15, x))?;
    r.end().map_err(|x| ctx(15, x))?;

    let mut r = get(16)?;
    let last_acc_out = r.var_seq(|r| Ok((r.fixed(4)? as u32, r.hash()?))).map_err(|x| ctx(16, x))?;
    r.end().map_err(|x| ctx(16, x))?;

    // δ: C(255, s) gives each account's fields; every other key is C(s, x), a preimage when it is
    // C(s, E_4(2^32 − 2) ⌢ H(v)) for its own value v, else an entry under its 27 hash octets.
    let mut accounts: SortedMap<u32, ServiceAccount> = SortedMap::empty();
    for (k, v) in kvs {
        if is_info_key(k) {
            let s = u32::from_le_bytes([k[1], k[3], k[5], k[7]]);
            accounts.insert(s, account_info(v).map_err(|x| format!("C(255, {s}): {x}"))?);
        }
    }
    for (k, v) in kvs {
        if is_info_key(k) || is_component_key(k) {
            continue;
        }
        let s = u32::from_le_bytes([k[0], k[2], k[4], k[6]]);
        let a = accounts.get_mut(&s).ok_or_else(|| format!("key {}: service {s} has no C(255, {s})", hex(k)))?;
        let h = Blake2b::hash256(v);
        if key_of_preimage::<Blake2b>(s, &h).0 == *k {
            a.preimages.insert(h, v.clone());
        } else {
            let mut hk = [0u8; 27];
            hk[0] = k[1];
            hk[1] = k[3];
            hk[2] = k[5];
            hk[3] = k[7];
            hk[4..].copy_from_slice(&k[8..]);
            a.entries.insert(Key27(hk), v.clone());
        }
    }

    Ok(State {
        auth_pools,
        auth_queue,
        recent_history,
        belt,
        last_acc_out,
        pending,
        ring_root,
        seal_keys,
        accumulator,
        accounts,
        eta,
        staging,
        active,
        prev,
        avail,
        tau,
        manager,
        assigners,
        delegator,
        registrar,
        always_acc,
        disputes,
        val_stats,
        val_stats_last,
        core_stats,
        service_stats,
        ready,
        accumulated,
    })
}

pub fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 + 2 * b.len());
    s.push_str("0x");
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}
