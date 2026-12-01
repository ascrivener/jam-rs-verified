//! R4: the block-import traces (jam-test-vectors `traces/`, GP v0.8.1) through the Rust
//! `jam_block::import::import_block`, the entry point of the headline theorem
//! `Refines.JamBlock.Wrapper.import_block_spec_interp`.
//!
//! This is test evidence about the theorem's hypotheses, not a theorem. For every step of every
//! trace it:
//! - decodes the step's pre-state key-values into the Rust `State` (the inverse of
//!   `serialize_state`, written from GP §D.1 and Appendix C) and checks the round trip
//!   `serialize_state(decode(kvs)) = kvs` and the state root;
//! - decodes the block, checking that re-encoding gives the input bytes;
//! - runs `import_block` with the proved crypto (Blake2b, Keccak, Ed25519 over SHA-512, the
//!   Bandersnatch VRF and ring VRF over the parsed SRS) and the proved PVM interpreter, at the trace
//!   chain's parameters;
//! - checks the outcome against the trace: an error exactly when the trace's post-state equals its
//!   pre-state, and otherwise `state_root(σ′)` equal to the trace's post-state root;
//! - records the per-block quantities of the theorem's hypotheses that are checkable here (see
//!   `Quantities`).
//!
//! The order invariants of `StateInvR` and `BlockSorted` hold of every decoded value by construction:
//! every set and dictionary is built by its type's checked constructor (`from_sorted`) or by
//! order-keeping `insert`. The size hypotheses (`SerialFits`, `hfit`, `hu`, `hxparts`, `hgfit`) are
//! recorded as the actual sizes.
//!
//! The traces are not fetched by this repository (their pin is an open decision). Set
//! `JAM_TRACES_V081` to a `traces/` directory of jam-test-vectors at the commit the run reports
//! (jam-test-vectors#117, head af66762), then run
//! `cargo test --release -p jam-vectors --test traces -- --ignored --nocapture`.

use jam_accumulate::accumulation::ReadyEntry;
use jam_accumulate::invoke::Interp;
use jam_account::{Key27, ServiceAccount};
use jam_block::import::{import_block, BlockError};
use jam_block::serialize::{key_of_preimage, serialize_state, state_root};
use jam_block::state::State;
use jam_codec::{
    header_at, Assurance, AvailAssignment, AvailabilitySpec, Block, Credential, Culprit, Disputes,
    Encode, Extrinsic, Fault, Guarantee, Hash, HashDict, HashPair, HashSet, Header, Judgment,
    Preimage, RecentBlock, RefineContext, Ticket, TicketProof, ValidatorKey, Verdict, WorkDigest,
    WorkError, WorkReport, WorkResult,
};
use jam_collections::{Entry, SortedMap, SortedSet};
use jam_disputes::DisputesState;
use jam_hash::blake2b::Blake2b;
use jam_hash::Blake2b256;
use jam_safrole::SealKeys;
use jam_statistics::{CoreRecord, ServiceRecord, ValidatorRecord};
use jam_work::Params;
use std::path::{Path, PathBuf};

/// The trace chain: jam-lean's `Params.tiny` with 𝖦_A = 10,000,000 and 𝖦_I = 50,000,000 (Adam,
/// 2026-11-30), as `tiny081` in `lean/Tools/StateInvTraces.lean`. Every field must be jam-lean's:
/// services read the encoded parameters through fetch (kind 0), so a wrong 𝖶_A or 𝖶_I changes
/// the post-state (fuzzy/00000074 stores a hash of them; docs/findings.md).
fn tiny081() -> Params {
    Params {
        item_deposit: 10, byte_deposit: 1, base_deposit: 100, core_count: 2, expunge_period: 32,
        epoch_len: 12, report_acc_gas: 10_000_000, package_auth_gas: 50_000_000,
        package_ref_gas: 1_000_000_000, block_acc_gas: 20_000_000, recent_history_len: 8,
        max_package_items: 16, max_report_deps: 8, max_block_tickets: 3, max_lookup_anchor_age: 24,
        auth_pool_size: 8, slot_seconds: 6, auth_queue_size: 80, rotation_period: 4,
        max_package_xts: 128, assurance_timeout: 5, max_auth_code_size: 196_608,
        max_input_size: 13_791_360, max_service_code_size: 4_000_000, max_package_imports: 3072,
        max_report_var_size: 49_152, memo_size: 128, max_package_exports: 3072, epoch_tail_start: 10,
    }
}

// ---------------------------------------------------------------------------------------------
// A reader over octets. Every decoder below is the inverse of the matching jam-codec / jam-block
// encoder; each decoded value is re-encoded and compared with its input.

struct R<'a> {
    b: &'a [u8],
    p: usize,
}

type Res<T> = Result<T, String>;

impl<'a> R<'a> {
    fn new(b: &'a [u8]) -> R<'a> {
        R { b, p: 0 }
    }
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        if self.p + n > self.b.len() {
            return Err(format!("truncated at {} (+{n})", self.p));
        }
        let s = &self.b[self.p..self.p + n];
        self.p += n;
        Ok(s)
    }
    fn arr<const N: usize>(&mut self) -> Res<[u8; N]> {
        let mut a = [0u8; N];
        a.copy_from_slice(self.take(N)?);
        Ok(a)
    }
    fn hash(&mut self) -> Res<Hash> {
        self.arr::<32>()
    }
    fn u8(&mut self) -> Res<u8> {
        Ok(self.take(1)?[0])
    }
    fn fixed(&mut self, n: usize) -> Res<u64> {
        let s = self.take(n)?;
        let mut v = 0u64;
        for i in (0..n).rev() {
            v = (v << 8) | s[i] as u64;
        }
        Ok(v)
    }
    fn nat(&mut self) -> Res<u64> {
        match jam_codec::decode_nat(self.b, self.p) {
            None => Err(format!("bad natural at {}", self.p)),
            Some((v, q)) => {
                self.p = q;
                Ok(v)
            }
        }
    }
    fn len(&mut self) -> Res<usize> {
        let n = self.nat()?;
        if n > (self.b.len() - self.p) as u64 {
            return Err(format!("length {n} beyond input at {}", self.p));
        }
        Ok(n as usize)
    }
    fn var(&mut self) -> Res<Vec<u8>> {
        let n = self.len()?;
        Ok(self.take(n)?.to_vec())
    }
    fn bool(&mut self) -> Res<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            d => Err(format!("bad bool {d}")),
        }
    }
    fn seq<T>(&mut self, n: usize, mut f: impl FnMut(&mut R<'a>) -> Res<T>) -> Res<Vec<T>> {
        let mut v = Vec::new();
        for _ in 0..n {
            v.push(f(self)?);
        }
        Ok(v)
    }
    fn var_seq<T>(&mut self, f: impl FnMut(&mut R<'a>) -> Res<T>) -> Res<Vec<T>> {
        let n = self.len()?;
        self.seq(n, f)
    }
    fn opt<T>(&mut self, f: impl FnOnce(&mut R<'a>) -> Res<T>) -> Res<Option<T>> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            d => Err(format!("bad option discriminator {d}")),
        }
    }
    fn hash_set(&mut self) -> Res<HashSet> {
        let v = self.var_seq(|r| r.hash())?;
        HashSet::from_sorted(v).ok_or_else(|| "hash set not strictly ascending".to_string())
    }
    fn sorted_hashes(&mut self) -> Res<SortedSet<Hash>> {
        let v = self.var_seq(|r| r.hash())?;
        SortedSet::from_sorted(v).ok_or_else(|| "set not strictly ascending".to_string())
    }
    fn end(&self) -> Res<()> {
        if self.p == self.b.len() {
            Ok(())
        } else {
            Err(format!("{} trailing octets", self.b.len() - self.p))
        }
    }
}

fn refine_context(r: &mut R) -> Res<RefineContext> {
    Ok(RefineContext {
        anchor_hash: r.hash()?,
        anchor_slot: r.fixed(4)? as u32,
        anchor_state_root: r.hash()?,
        anchor_acc_out_log: r.hash()?,
        lookup_anchor_hash: r.hash()?,
        lookup_anchor_slot: r.fixed(4)? as u32,
        lookup_anchor_state_root: r.hash()?,
        prerequisites: r.hash_set()?,
    })
}

fn work_result(r: &mut R) -> Res<WorkResult> {
    Ok(match r.nat()? {
        0 => WorkResult::Ok(r.var()?),
        1 => WorkResult::Err(WorkError::OutOfGas),
        2 => WorkResult::Err(WorkError::Panic),
        3 => WorkResult::Err(WorkError::BadExports),
        4 => WorkResult::Err(WorkError::Oversize),
        5 => WorkResult::Err(WorkError::Bad),
        6 => WorkResult::Err(WorkError::Big),
        k => return Err(format!("bad work result {k}")),
    })
}

fn work_digest(r: &mut R) -> Res<WorkDigest> {
    Ok(WorkDigest {
        service: r.fixed(4)? as u32,
        code_hash: r.hash()?,
        payload_hash: r.hash()?,
        gas_limit: r.fixed(8)?,
        result: work_result(r)?,
        gas_used: r.nat()?,
        import_count: r.nat()?,
        extrinsic_count: r.nat()?,
        extrinsic_size: r.nat()?,
        export_count: r.nat()?,
    })
}

fn u16_of(x: u64) -> Res<u16> {
    u16::try_from(x).map_err(|_| format!("{x} exceeds u16"))
}

fn work_report(r: &mut R) -> Res<WorkReport> {
    let spec = AvailabilitySpec {
        package_hash: r.hash()?,
        bundle_length: r.fixed(4)? as u32,
        erasure_root: r.hash()?,
        erasure_shards: r.fixed(2)? as u16,
        segment_root: r.hash()?,
        segment_count: r.fixed(2)? as u16,
    };
    let context = refine_context(r)?;
    let core = u16_of(r.nat()?)?;
    let authorizer_hash = r.hash()?;
    let auth_gas_used = r.nat()?;
    let auth_trace = r.var()?;
    let lookup = r.var_seq(|r| Ok(HashPair { key: r.hash()?, value: r.hash()? }))?;
    let segment_root_lookup =
        HashDict::from_sorted(lookup).ok_or_else(|| "segment-root lookup not ascending".to_string())?;
    let digests = r.var_seq(work_digest)?;
    Ok(WorkReport { spec, context, core, authorizer_hash, auth_gas_used, auth_trace, segment_root_lookup, digests })
}

fn guarantee(r: &mut R) -> Res<Guarantee> {
    Ok(Guarantee {
        report: work_report(r)?,
        slot: r.fixed(4)? as u32,
        credential: r.var_seq(|r| Ok(Credential { validator: r.fixed(2)? as u16, signature: r.arr::<64>()? }))?,
    })
}

fn bits(r: &mut R, n: usize) -> Res<Vec<bool>> {
    let bs = r.take(n.div_ceil(8))?;
    let mut v = Vec::new();
    for i in 0..n {
        v.push(bs[i / 8] >> (i % 8) & 1 == 1);
    }
    for i in n..8 * bs.len() {
        if bs[i / 8] >> (i % 8) & 1 == 1 {
            return Err("nonzero padding bits".to_string());
        }
    }
    Ok(v)
}

fn extrinsic(r: &mut R, cores: usize) -> Res<Extrinsic> {
    let tickets = r.var_seq(|r| Ok(TicketProof { attempt: r.u8()?, proof: r.arr::<784>()? }))?;
    let preimages = r.var_seq(|r| Ok(Preimage { requester: r.fixed(4)? as u32, blob: r.var()? }))?;
    let guarantees = r.var_seq(guarantee)?;
    let assurances = r.var_seq(|r| {
        Ok(Assurance { bitfield: bits(r, cores)?, assurer: r.fixed(2)? as u16, signature: r.arr::<64>()? })
    })?;
    let verdicts = r.var_seq(|r| {
        Ok(Verdict {
            target: r.hash()?,
            age: r.fixed(4)? as u32,
            votes: r.var_seq(|r| {
                Ok(Judgment { valid: r.bool()?, index: r.fixed(2)? as u16, signature: r.arr::<64>()? })
            })?,
        })
    })?;
    let culprits = r.var_seq(|r| Ok(Culprit { target: r.hash()?, key: r.hash()?, signature: r.arr::<64>()? }))?;
    let faults = r.var_seq(|r| {
        Ok(Fault { target: r.hash()?, valid: r.bool()?, key: r.hash()?, signature: r.arr::<64>()? })
    })?;
    Ok(Extrinsic { tickets, preimages, guarantees, assurances, disputes: Disputes { verdicts, culprits, faults } })
}

fn header(r: &mut R, epoch_len: usize) -> Res<Header> {
    match header_at(r.b, r.p, epoch_len) {
        None => Err(format!("bad header at {}", r.p)),
        Some((h, q)) => {
            r.p = q;
            Ok(h)
        }
    }
}

fn block(r: &mut R, p: &Params) -> Res<Block> {
    Ok(Block { header: header(r, p.epoch_len as usize)?, extrinsic: extrinsic(r, p.core_count as usize)? })
}

/// A raw state: the root and the key-values, $\mathcal{E}(r, \updownarrow[(k, \updownarrow v)])$.
struct RawState {
    root: Hash,
    kvs: Vec<([u8; 31], Vec<u8>)>,
}

fn raw_state(r: &mut R) -> Res<RawState> {
    Ok(RawState { root: r.hash()?, kvs: r.var_seq(|r| Ok((r.arr::<31>()?, r.var()?)))? })
}

// ---------------------------------------------------------------------------------------------
// σ from its key-values: the inverse of `serialize_state` (GP §D.1).

fn vkey(r: &mut R) -> Res<ValidatorKey> {
    r.arr::<336>()
}

fn ticket(r: &mut R) -> Res<Ticket> {
    Ok(Ticket { id: r.hash()?, attempt: r.u8()? })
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

fn is_info_key(k: &[u8; 31]) -> bool {
    k[0] == 255 && (0..31).all(|j| [0, 1, 3, 5, 7].contains(&j) || k[j] == 0)
}

fn decode_state(p: &Params, kvs: &[([u8; 31], Vec<u8>)]) -> Res<State> {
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
    let eta = [r.hash()?, r.hash()?, r.hash()?, r.hash()?];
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
    let tau = r.fixed(4)? as u32;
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
        if is_info_key(k) || (k[0] >= 1 && k[0] <= 16 && k[1..].iter().all(|&x| x == 0)) {
            continue;
        }
        let s = u32::from_le_bytes([k[0], k[2], k[4], k[6]]);
        let a = accounts.get_mut(&s).ok_or_else(|| format!("key {k:?}: service {s} has no C(255, {s})"))?;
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

/// `serialize_state(s)` against the raw key-values: equal key sets and values.
fn round_trip(s: &State, raw: &RawState) -> Res<()> {
    let d = serialize_state::<Blake2b>(s);
    let mine: Vec<([u8; 31], &Vec<u8>)> = d.as_slice().iter().map(|e| (e.key.0, &e.value)).collect();
    let mut theirs: Vec<&([u8; 31], Vec<u8>)> = raw.kvs.iter().collect();
    theirs.sort_by(|a, b| a.0.cmp(&b.0));
    if mine.len() != theirs.len() {
        return Err(format!("{} keys re-serialized, {} in the trace", mine.len(), theirs.len()));
    }
    for (a, b) in mine.iter().zip(theirs.iter()) {
        if a.0 != b.0 {
            return Err(format!("key {:?} vs {:?}", a.0, b.0));
        }
        if *a.1 != b.1 {
            return Err(format!("value under {:?} differs", a.0));
        }
    }
    Ok(())
}

/// The keys whose values differ between `serialize_state(s)` and the raw key-values.
fn diff(s: &State, raw: &RawState) -> String {
    let d = serialize_state::<Blake2b>(s);
    let mut out = Vec::new();
    for e in d.as_slice() {
        match raw.kvs.iter().find(|(k, _)| *k == e.key.0) {
            None => out.push(format!("only ours {:02x?}", &e.key.0[..8])),
            Some((_, v)) if *v != e.value => {
                let i = (0..v.len().min(e.value.len())).find(|&i| v[i] != e.value[i]).unwrap_or(v.len().min(e.value.len()));
                out.push(format!(
                    "{:02x?}: lengths {} (ours) / {} (trace), first difference at {i}: ours {:02x?} trace {:02x?}",
                    &e.key.0[..8],
                    e.value.len(),
                    v.len(),
                    &e.value[i..(i + 16).min(e.value.len())],
                    &v[i..(i + 16).min(v.len())]
                ))
            }
            _ => {}
        }
    }
    for (k, _) in &raw.kvs {
        if !d.as_slice().iter().any(|e| e.key.0 == *k) {
            out.push(format!("only trace {:02x?}", &k[..8]));
        }
    }
    out.join("; ")
}

fn err_name(e: &BlockError) -> String {
    match e {
        BlockError::Header(_) => "header".into(),
        BlockError::Disputes(_) => "disputes".into(),
        BlockError::Safrole(_) => "safrole".into(),
        BlockError::Assurances(_) => "assurances".into(),
        BlockError::Reports(_) => "reports".into(),
        BlockError::Preimages(_) => "preimages".into(),
        BlockError::Accumulation(_) => "accumulation".into(),
        BlockError::Internal => "INTERNAL".into(),
    }
}

// ---------------------------------------------------------------------------------------------
// The per-block quantities of the theorem's hypotheses checked here.

/// Per-block quantities, maximised over the run.
#[derive(Default, Debug)]
struct Quantities {
    /// `AccGasBound`'s $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} + \sum \chi_Z)$ at the
    /// pre-state (jam-lean `Spec.Acc.accPrep`'s second component); the hypothesis is $g < 2^{32}$.
    max_acc_gas: u128,
    /// The total balance $\sum_a (a_b)$ of pre- and post-states (`BalanceBound`, $< 2^{64}$).
    max_total_balance: u128,
    /// The largest preimage count of a post-state account (`BlockAccOK` (4): $+256 \le$ usize).
    max_preimages: usize,
    /// The largest account count (`BlockRoom`'s id range: needs about $2^{32}$ to fail).
    max_accounts: usize,
    /// The largest encoded block, report and state component (`hfit`, `hxparts`, `hgfit`,
    /// `SerialFits`; each must be at most usize::MAX).
    max_block_len: usize,
    max_report_len: usize,
    max_component_len: usize,
}

fn total_balance(s: &State) -> u128 {
    s.accounts.as_slice().iter().map(|e| e.value.balance as u128).sum()
}

fn acc_gas(p: &Params, s: &State) -> u128 {
    let z: u128 = s.always_acc.as_slice().iter().map(|e| e.value as u128).sum();
    (p.block_acc_gas as u128).max(p.report_acc_gas as u128 * p.core_count as u128 + z)
}

fn note_state(q: &mut Quantities, s: &State) {
    q.max_total_balance = q.max_total_balance.max(total_balance(s));
    q.max_accounts = q.max_accounts.max(s.accounts.len());
    for e in s.accounts.as_slice() {
        q.max_preimages = q.max_preimages.max(e.value.preimages.len());
    }
    for e in serialize_state::<Blake2b>(s).as_slice() {
        q.max_component_len = q.max_component_len.max(e.value.len());
    }
}

// ---------------------------------------------------------------------------------------------
// Diagnostics: with `JAM_TRACES_LOG=<trace>/<step>.bin`, log every PVM invocation and host call
// of that step's import (the interpreter, wrapped).

use jam_accumulate::invoke::Invoke;
use jam_pvm::mem::Mem;
use jam_pvm::memory::Memory;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::{Host, HostStatus};
use jam_pvm::psi_m::{psi_m, InvOutput};

struct LogInterp {
    on: bool,
    n: usize,
}

struct LogHost<'a, H> {
    inner: &'a mut H,
    on: bool,
}

/// Up to 512 bytes of memory at `a`, in hex (unreadable bytes read as 0).
fn mem_bytes<M: Mem>(m: &M, a: u64, n: u64) -> String {
    let n = n.min(512);
    (0..n).map(|k| format!("{:02x}", m.read((a + k) as u32))).collect()
}

/// Logs every accumulate host call (jam-lean's numbering: 2 fetch, 4 read, 5 write; see
/// `JAM.AccHost.dispatch`) with its gas and φ_7..φ_12, plus the bytes a fetch or read returned and
/// the key and value of a write.
impl<'a, H: Host<Memory>> Host<Memory> for LogHost<'a, H> {
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, mem: &mut Memory) -> (HostStatus, u64) {
        let before = *regs;
        if self.on && h == 5 {
            println!(
                "    write key={} val={}",
                mem_bytes(mem, before[8], before[9]),
                mem_bytes(mem, before[10], before[11])
            );
        }
        let (st, g) = self.inner.call(h, gas, regs, mem);
        if self.on {
            let tag = match st {
                HostStatus::Cont => "cont",
                HostStatus::Panic => "panic",
                HostStatus::Oog => "oog",
            };
            println!("    host {h} gas {gas}->{g} {tag} r7..r12 in {:x?} out {:x?}", &before[7..13], &regs[7..13]);
            if h == 2 && matches!(st, HostStatus::Cont) {
                println!("      fetched kind {} -> {}", before[10], mem_bytes(mem, before[7], before[9]));
            }
            if h == 4 && matches!(st, HostStatus::Cont) {
                println!("      read key={} -> {}", mem_bytes(mem, before[8], before[9]), mem_bytes(mem, before[10], before[12]));
            }
        }
        (st, g)
    }
}

impl Invoke<Memory> for LogInterp {
    fn invoke<H: Host<Memory>>(&mut self, b: &[u8], i: usize, gas: u64, a: &[u8], host: &mut H) -> (u64, InvOutput) {
        self.n += 1;
        if self.on {
            println!("  invoke #{} code {:02x?} entry {i} gas {gas} args {:02x?}", self.n, &Blake2b::hash256(b)[..6], a);
        }
        let mut w = LogHost { inner: host, on: self.on };
        let (g, out) = psi_m(b, i, gas, a, &mut w);
        if self.on {
            let o = match &out {
                InvOutput::Ok(v) => format!("ok {:02x?}", &v[..v.len().min(32)]),
                InvOutput::Panic => "panic".into(),
                InvOutput::Oog => "oog".into(),
            };
            println!("  -> gas left {g}, {o}");
        }
        (g, out)
    }
}

// ---------------------------------------------------------------------------------------------

fn read(path: &Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

#[derive(Default)]
struct Summary {
    steps: usize,
    imported_ok: usize,
    rejected_ok: usize,
    round_trips: usize,
    failures: Vec<String>,
}

fn run_trace(p: &Params, srs_bytes: &[u8], dir: &Path, q: &mut Quantities) -> Summary {
    let name = dir.file_name().unwrap().to_string_lossy().to_string();
    let mut sum = Summary::default();
    let g = read(&dir.join("genesis.bin"));
    let mut r = R::new(&g);
    let gh = header(&mut r, p.epoch_len as usize).expect("genesis header");
    let graw = raw_state(&mut r).expect("genesis state");
    r.end().expect("genesis.bin fully read");
    let gs = decode_state(p, &graw.kvs).unwrap_or_else(|e| panic!("{name}/genesis: {e}"));
    round_trip(&gs, &graw).unwrap_or_else(|e| panic!("{name}/genesis round trip: {e}"));
    assert_eq!(state_root::<Blake2b>(&gs), graw.root, "{name}/genesis root");
    sum.round_trips += 1;
    note_state(q, &gs);

    let mut ancestors: Vec<Header> = vec![gh];
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|f| f.extension().is_some_and(|x| x == "bin") && f.file_name().unwrap() != "genesis.bin")
        .collect();
    files.sort();
    for f in files {
        let fname = format!("{name}/{}", f.file_name().unwrap().to_string_lossy());
        sum.steps += 1;
        let bs = read(&f);
        let mut r = R::new(&bs);
        let pre = raw_state(&mut r).expect("pre-state");
        let b0 = r.p;
        let b = block(&mut r, p).unwrap_or_else(|e| panic!("{fname}: block: {e}"));
        let block_bytes = &bs[b0..r.p];
        let post = raw_state(&mut r).expect("post-state");
        r.end().unwrap_or_else(|e| panic!("{fname}: {e}"));

        // The block decodes and re-encodes to the same octets.
        let mut enc = Vec::new();
        b.encode(&mut enc);
        assert!(enc == block_bytes, "{fname}: block re-encoding differs");
        q.max_block_len = q.max_block_len.max(enc.len());
        for g in &b.extrinsic.guarantees {
            let mut e = Vec::new();
            g.report.encode(&mut e);
            q.max_report_len = q.max_report_len.max(e.len());
        }

        let s = match decode_state(p, &pre.kvs) {
            Ok(s) => s,
            Err(e) => {
                sum.failures.push(format!("{fname}: pre-state: {e}"));
                continue;
            }
        };
        if let Err(e) = round_trip(&s, &pre) {
            sum.failures.push(format!("{fname}: pre-state round trip: {e}"));
            continue;
        }
        assert_eq!(state_root::<Blake2b>(&s), pre.root, "{fname}: pre root");
        sum.round_trips += 1;
        note_state(q, &s);
        q.max_acc_gas = q.max_acc_gas.max(acc_gas(p, &s));

        let expect_reject = pre.root == post.root;
        let hdr = b.header.clone_header();
        let log = std::env::var("JAM_TRACES_LOG").ok().is_some_and(|l| l == fname);
        let mut inv = LogInterp { on: log, n: 0 };
        let _ = Interp;
        let srs = jam_ring::srs::parse(srs_bytes).unwrap();
        let out = import_block(
            p,
            srs,
            jam_hash::sha512::Sha512Impl,
            jam_hash::shake::Shake,
            &mut inv,
            &ancestors,
            s,
            b,
        );
        match (out, expect_reject) {
            (Err(e), true) => {
                sum.rejected_ok += 1;
                println!("{fname}: rejected as the trace expects ({})", err_name(&e));
            }
            (Err(e), false) => sum.failures.push(format!("{fname}: rejected a valid block ({})", err_name(&e))),
            (Ok(_), true) => sum.failures.push(format!("{fname}: imported a block the trace rejects")),
            (Ok((s2, _)), false) => {
                let root = state_root::<Blake2b>(&s2);
                if root == post.root {
                    sum.imported_ok += 1;
                    note_state(q, &s2);
                } else {
                    sum.failures.push(format!("{fname}: post-state root differs: {}", diff(&s2, &post)));
                }
                ancestors.push(hdr);
            }
        }
        // Post-state round trip (the trace's own post-state decodes too).
        match decode_state(p, &post.kvs) {
            Ok(ps) => {
                if let Err(e) = round_trip(&ps, &post) {
                    sum.failures.push(format!("{fname}: post-state round trip: {e}"));
                } else {
                    sum.round_trips += 1;
                }
            }
            Err(e) => sum.failures.push(format!("{fname}: post-state: {e}")),
        }
    }
    sum
}

trait CloneHeader {
    fn clone_header(&self) -> Header;
}

impl CloneHeader for Header {
    fn clone_header(&self) -> Header {
        let mut e = Vec::new();
        self.encode(&mut e);
        jam_codec::decode_header(&e, 12).expect("header round trip")
    }
}

/// The run happens on a thread with a 1 GiB stack: `jam_pvm::gas::run` (the block-cost pipeline
/// simulation) recurses once per simulated instruction, which rustc does not turn into a loop, and the
/// `fuzzy` trace's service code overflows the default 2 MiB test-thread stack.
#[test]
#[ignore = "needs JAM_TRACES_V081 (the v0.8.1 traces, jam-test-vectors#117 head af66762)"]
fn traces_v081() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(traces_v081_body)
        .unwrap()
        .join()
        .unwrap();
}

fn traces_v081_body() {
    let dir = PathBuf::from(std::env::var("JAM_TRACES_V081").expect("set JAM_TRACES_V081 to a traces/ directory"));
    let p = tiny081();
    let srs_bytes = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin"
    ))
    .unwrap();
    assert!(jam_ring::srs::parse(&srs_bytes).is_some(), "SRS parses");
    let only: Option<String> = std::env::var("JAM_TRACES_ONLY").ok();
    let mut names: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|d| d.join("genesis.bin").is_file())
        .filter(|d| only.as_ref().is_none_or(|o| d.file_name().unwrap().to_string_lossy() == *o))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "no traces under {}", dir.display());
    let mut q = Quantities::default();
    let mut all_fail = Vec::new();
    let (mut steps, mut ok, mut rej, mut rt) = (0, 0, 0, 0);
    for d in &names {
        let t0 = std::time::Instant::now();
        let s = run_trace(&p, &srs_bytes, d, &mut q);
        println!(
            "{}: {} steps, {} imported with the trace's post-root, {} rejected as expected, {} round trips, {} failures ({:.1?})",
            d.file_name().unwrap().to_string_lossy(),
            s.steps,
            s.imported_ok,
            s.rejected_ok,
            s.round_trips,
            s.failures.len(),
            t0.elapsed()
        );
        for f in &s.failures {
            println!("  FAIL {f}");
        }
        steps += s.steps;
        ok += s.imported_ok;
        rej += s.rejected_ok;
        rt += s.round_trips;
        all_fail.extend(s.failures);
    }
    println!("TOTAL: {steps} steps, {ok} imported, {rej} rejected as expected, {rt} state round trips, {} failures", all_fail.len());
    println!("Quantities: {q:?}");
    println!(
        "  AccGasBound g < 2^32: {}; total balance < 2^64: {}",
        q.max_acc_gas < 1u128 << 32,
        q.max_total_balance < 1u128 << 64
    );
    assert!(all_fail.is_empty(), "{} failures", all_fail.len());
    assert!(q.max_acc_gas < 1u128 << 32);
    assert!(q.max_total_balance < 1u128 << 64);
}
