//! Differential cases for `crates/jam-accumulate/src/host/general.rs`, checked by
//! `lean/DiffTest/JamAccumulate.lean`.
//!
//! Each case builds a page memory, a register file and the function's context, runs one general host
//! function and records the exit reason, the gas left, the registers and a 16-octet window of memory:
//!
//! `acc_host <fn> <pages> <writes> <regs> <gas> <x1> <x2> <x3> <status> <gas'> <regs'> <win> <hex>`
//!
//! - `pages`: `addr:r`/`addr:w` by page address; `writes`: `addr:value`; registers comma-separated.
//! - `gas`: no context (`x1 x2 x3` are `-`).
//!
//! `host_grow_heap` counts the writable pages of $[a, b)$, about $2^{20}$, which overflows the Lean
//! interpreter's stack, so it is checked through its parts:
//! `acc_bounds <blob> <a> <b>` (`heap_bounds`) and `acc_count <pages> <lo> <hi> <c>` (`count_writable`).
//! Its proof (`host_grow_heap_spec`) covers the whole call.
//! - `fetch`: `x1` the parameters (comma-separated, as `work_params`), `x2` the entropy (hex), `x3`
//!   the inputs, `/`-separated: `t.<src>.<dst>.<sup>.<amount>.<memo>.<gas>` or
//!   `o.<p>.<e>.<a>.<y>.<gas>.<trace>.<result>` (fields as `work_transfer` / `work_operand`).
//! - `lookup`, `read`, `info`: `x1` the own account's operations and `x2` the other accounts,
//!   `;`-separated `<id>=<ops>`. Operations are `acct_ops`'s `w<k>.<v>` (storage write) and `p<blob>`
//!   (preimage), comma-separated, replayed from the empty account on both sides.

use std::io::{self, Write};

use jam_account::{Accounts, ServiceAccount};
use jam_hash::Blake2b256;
use jam_accumulate::host::general::{count_writable, heap_bounds, host_fetch, host_gas, host_info, host_lookup, host_read};
use jam_codec::{WorkError, WorkResult};
use jam_collections::SortedMap;
use jam_pvm::mem::Mem;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::psi_h::HostStatus;
use jam_work::{AccumulateInput, DeferredTransfer, OperandTuple, Params};

use crate::{hex, Lcg};

/// The proved Blake2b-256 (`jam_hash::Blake2b`); the Lean side uses jam-lean's own
/// `JAM.Blake2b.hash256`.
type B = jam_hash::Blake2b;

/// The first page of the window the cases point at.
const BASE: u32 = 0x10000;

fn below(rng: &mut Lcg, n: u64) -> u64 {
    (rng.next() >> 32) % n
}

fn bytes(rng: &mut Lcg, max: u64) -> Vec<u8> {
    let n = below(rng, max + 1);
    (0..n).map(|_| rng.next() as u8).collect()
}

fn join<T: ToString>(xs: &[T]) -> String {
    if xs.is_empty() {
        return "-".into();
    }
    xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn status_str(s: HostStatus) -> &'static str {
    match s {
        HostStatus::Cont => "cont",
        HostStatus::Panic => "panic",
        HostStatus::Oog => "oog",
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

/// An account from a few storage writes and preimages over a small key and blob alphabet, so lookups
/// and reads hit and miss. Returns the account, its operation string, and the keys and hashes in it.
fn account(rng: &mut Lcg) -> (ServiceAccount, String, Vec<Vec<u8>>, Vec<[u8; 32]>) {
    let mut a = empty_account();
    let mut ops = Vec::new();
    let mut keys = Vec::new();
    let mut hashes = Vec::new();
    for _ in 0..1 + below(rng, 4) {
        if below(rng, 2) == 0 {
            let k = vec![below(rng, 4) as u8; below(rng, 3) as usize];
            let v = bytes(rng, 40);
            a.storage_write::<B>(&k, &v);
            ops.push(format!("w{}.{}", hex(&k), hex(&v)));
            keys.push(k);
        } else {
            let p = bytes(rng, 40);
            let h = B::hash256(&p);
            a.preimages.insert(h, p.clone());
            ops.push(format!("p{}", hex(&p)));
            hashes.push(h);
        }
    }
    (a, if ops.is_empty() { "-".into() } else { ops.join(",") }, keys, hashes)
}

fn params(rng: &mut Lcg) -> (Params, String) {
    let mut f = || rng.spread();
    let p = Params {
        item_deposit: f(),
        byte_deposit: f(),
        base_deposit: f(),
        core_count: f() as u32,
        expunge_period: f() as u32,
        epoch_len: f() as u32,
        report_acc_gas: f(),
        package_auth_gas: f(),
        package_ref_gas: f(),
        block_acc_gas: f(),
        recent_history_len: f() as u32,
        max_package_items: f() as u32,
        max_report_deps: f() as u32,
        max_block_tickets: f() as u32,
        max_lookup_anchor_age: f() as u32,
        auth_pool_size: f() as u32,
        slot_seconds: f() as u32,
        auth_queue_size: f() as u32,
        rotation_period: f() as u32,
        max_package_xts: f() as u32,
        assurance_timeout: f() as u32,
        max_auth_code_size: f() as u32,
        max_input_size: f() as u32,
        max_service_code_size: f() as u32,
        max_package_imports: f() as u32,
        max_report_var_size: f() as u32,
        memo_size: f() as u32,
        max_package_exports: f() as u32,
        epoch_tail_start: f() as u32,
    };
    let s = [
        p.item_deposit,
        p.byte_deposit,
        p.base_deposit,
        p.core_count as u64,
        p.expunge_period as u64,
        p.epoch_len as u64,
        p.report_acc_gas,
        p.package_auth_gas,
        p.package_ref_gas,
        p.block_acc_gas,
        p.recent_history_len as u64,
        p.max_package_items as u64,
        p.max_report_deps as u64,
        p.max_block_tickets as u64,
        p.max_lookup_anchor_age as u64,
        p.auth_pool_size as u64,
        p.slot_seconds as u64,
        p.auth_queue_size as u64,
        p.rotation_period as u64,
        p.max_package_xts as u64,
        p.assurance_timeout as u64,
        p.max_auth_code_size as u64,
        p.max_input_size as u64,
        p.max_service_code_size as u64,
        p.max_package_imports as u64,
        p.max_report_var_size as u64,
        p.memo_size as u64,
        p.max_package_exports as u64,
        p.epoch_tail_start as u64,
    ];
    (p, join(&s))
}

fn hash32(rng: &mut Lcg) -> [u8; 32] {
    let mut h = [0u8; 32];
    for b in h.iter_mut() {
        *b = rng.next() as u8;
    }
    h
}

fn inputs(rng: &mut Lcg) -> (Vec<AccumulateInput>, String) {
    let mut xs = Vec::new();
    let mut ss = Vec::new();
    for _ in 0..below(rng, 4) {
        if below(rng, 2) == 0 {
            let t = DeferredTransfer {
                source: rng.spread() as u32,
                dest: rng.spread() as u32,
                dest_supervisor: below(rng, 2) == 1,
                amount: rng.spread(),
                memo: bytes(rng, 16),
                gas: rng.spread(),
            };
            ss.push(format!(
                "t.{}.{}.{}.{}.{}.{}",
                t.source,
                t.dest,
                t.dest_supervisor as u8,
                t.amount,
                hex(&t.memo),
                t.gas
            ));
            xs.push(AccumulateInput::Transfer(t));
        } else {
            let (result, rs) = match below(rng, 3) {
                0 => {
                    let b = bytes(rng, 16);
                    let s = format!("o{}", hex(&b));
                    (WorkResult::Ok(b), s)
                }
                1 => (WorkResult::Err(WorkError::Panic), "e1".to_string()),
                _ => (WorkResult::Err(WorkError::Big), "e5".to_string()),
            };
            let o = OperandTuple {
                package_hash: hash32(rng),
                segment_root: hash32(rng),
                authorizer: hash32(rng),
                payload_hash: hash32(rng),
                gas_limit: rng.spread(),
                auth_trace: bytes(rng, 16),
                result,
            };
            ss.push(format!(
                "o.{}.{}.{}.{}.{}.{}.{}",
                hex(&o.package_hash),
                hex(&o.segment_root),
                hex(&o.authorizer),
                hex(&o.payload_hash),
                o.gas_limit,
                hex(&o.auth_trace),
                rs
            ));
            xs.push(AccumulateInput::Operand(o));
        }
    }
    (xs, if ss.is_empty() { "-".into() } else { ss.join("/") })
}

/// A register value: an address in the window (often straddling a page), a small length, or any.
fn reg(rng: &mut Lcg) -> u64 {
    match below(rng, 4) {
        0 => (BASE + below(rng, 3 * 4096) as u32) as u64,
        1 => below(rng, 48),
        2 => rng.spread(),
        _ => u64::MAX - below(rng, 2),
    }
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // The interpreter takes about 0.3 s a case (page memory), so CI runs a sample and the nightly
    // full run (`DIFFTEST_SCALE=full`) runs more.
    let count = if crate::full_scale() { n / 4 } else { n / 40 };
    for k in 0..count {
        // Three pages from BASE: unmapped, read-only or writable.
        let mut pages = Vec::new();
        let mut page_strs = Vec::new();
        for p in 0..3u32 {
            let perm = match below(rng, 4) {
                0 => continue,
                1 => Perm::Read,
                _ => Perm::Write,
            };
            pages.push((BASE + p * 4096, perm));
            page_strs.push(format!("{}:{}", BASE + p * 4096, if perm == Perm::Read { "r" } else { "w" }));
        }
        let mut m = Memory::empty();
        for &(a, perm) in &pages {
            Mem::set_page(&mut m, a, perm);
        }
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = reg(rng);
        }
        let gas = match below(rng, 5) {
            0 => below(rng, 3000),
            1 => rng.spread(),
            _ => 1_000_000_000,
        };
        let (mut x1, mut x2, mut x3) = ("-".to_string(), "-".to_string(), "-".to_string());
        let mut writes: Vec<(u32, u8)> = Vec::new();
        let f = ["gas", "grow_heap", "fetch", "lookup", "read", "info"][k % 6];
        // the "grow_heap" slot writes its own lines and then a `gas` case
        let tag = if f == "grow_heap" { "gas" } else { f };
        let (regs0, (s, g)) = match f {
            "gas" => (regs, host_gas(gas, &mut regs)),
            "grow_heap" => {
                // `host_grow_heap` itself is too deep for the Lean interpreter's stack (its
                // `set_page` loop). Its parts are checked instead: `heap_bounds` on a blob, and
                // `count_writable` on a small window and on a wide one of the memory.
                let code = bytes(rng, 24);
                let (a, b) = heap_bounds(&code);
                writeln!(w, "acc_bounds {} {a} {b}", hex(&code))?;
                let lo = (BASE / 4096) as u64 - 1 + below(rng, 3);
                let hi = lo + below(rng, 5);
                let c = count_writable(&m, lo, hi);
                writeln!(w, "acc_count {} {lo} {hi} {c}", join(&page_strs))?;
                // A wide window, up to the whole page space: the page memory's walk skips each
                // empty directory, so this crosses allocated and empty ones.
                let lo2 = below(rng, 20);
                let hi2 = match below(rng, 3) {
                    0 => (1u64 << 20) - below(rng, 3),
                    1 => 1024 * (1 + below(rng, 4)) + below(rng, 3),
                    _ => lo2 + below(rng, 3000),
                };
                let c2 = count_writable(&m, lo2, hi2);
                writeln!(w, "acc_count {} {lo2} {hi2} {c2}", join(&page_strs))?;
                (regs, host_gas(gas, &mut regs))
            }
            "fetch" => {
                let (p, ps) = params(rng);
                let eta = bytes(rng, 40);
                let (is, iss) = inputs(rng);
                x1 = ps;
                x2 = hex(&eta);
                x3 = iss;
                regs[10] = match below(rng, 4) {
                    0 | 3 => [0, 1, 14, 15][below(rng, 4) as usize],
                    1 => below(rng, 20),
                    _ => rng.spread(),
                };
                regs[11] = below(rng, 5);
                if below(rng, 4) != 0 {
                    // a writable output window, a small offset and a payable length
                    if let Some(&(pg, _)) = pages.iter().find(|(_, perm)| *perm == Perm::Write) {
                        regs[7] = (pg + below(rng, 4096 - 64) as u32) as u64;
                    }
                    regs[8] = below(rng, 8);
                    regs[9] = below(rng, 300);
                }
                (regs, host_fetch(gas, &mut regs, &mut m, &p, &eta, &is))
            }
            _ => {
                let (this, this_ops, mut keys, mut hashes) = account(rng);
                // the own account's keys and hashes first, so self lookups hit more often
                let own = (keys.len(), hashes.len());
                x1 = this_ops;
                let mut d: Accounts = SortedMap::empty();
                let mut ds = Vec::new();
                for _ in 0..below(rng, 3) {
                    let id = below(rng, 4) as u32;
                    let (a, ops, ks, hs) = account(rng);
                    keys.extend(ks);
                    hashes.extend(hs);
                    // a repeated id replaces the earlier account; the Lean side inserts in the same order
                    d.insert(id, a);
                    ds.push(format!("{id}={ops}"));
                }
                x2 = if ds.is_empty() { "-".into() } else { ds.join(";") };
                regs[7] = match below(rng, 4) {
                    0 | 3 => u64::MAX,
                    1 => below(rng, 5),
                    _ => rng.spread(),
                };
                // Put a known key or hash in memory at regs[8], when the page allows it.
                let at = match pages.get(below(rng, pages.len() as u64 + 1) as usize) {
                    Some(&(p, _)) => p + below(rng, 4096 - 32) as u32,
                    None => BASE + below(rng, 2 * 4096) as u32,
                };
                let pick = |n: usize, own: usize, rng: &mut Lcg| -> usize {
                    if own > 0 && below(rng, 2) == 0 { below(rng, own as u64) as usize } else { below(rng, n as u64 + 1) as usize }
                };
                let item: Vec<u8> = if f == "lookup" {
                    let j = pick(hashes.len(), own.1, rng);
                    hashes.get(j).map_or(vec![], |h| h.to_vec())
                } else {
                    let j = pick(keys.len(), own.0, rng);
                    keys.get(j).cloned().unwrap_or_default()
                };
                for (j, &b) in item.iter().enumerate() {
                    let a = at + j as u32;
                    m.write(a, b);
                    writes.push((a, b));
                }
                if below(rng, 4) != 0 {
                    // o in a writable page and f₀, z small, so values are written, partly
                    let (oi, fi, zi) = match f { "lookup" => (9, 10, 11), "read" => (10, 11, 12), _ => (8, 9, 10) };
                    if let Some(&(p, _)) = pages.iter().find(|(_, perm)| *perm == Perm::Write) {
                        regs[oi] = (p + below(rng, 4096 - 64) as u32) as u64;
                    }
                    regs[fi] = below(rng, 8);
                    regs[zi] = below(rng, 48);
                }
                if below(rng, 4) != 0 {
                    regs[8] = at as u64;
                    if f == "read" {
                        regs[9] = item.len() as u64;
                    }
                }
                let r0 = regs;
                (r0, match f {
                    "lookup" => host_lookup(gas, &mut regs, &mut m, &this, &d),
                    "read" => host_read::<B, _>(gas, &mut regs, &mut m, &this, &d),
                    _ => host_info(gas, &mut regs, &mut m, &this, &d),
                })
            }
        };
        // The window: the output address o when it is in the three pages, else anywhere in them.
        let o = match f {
            "fetch" => regs0[7],
            "lookup" => regs0[9],
            "read" => regs0[10],
            "info" => regs0[8],
            _ => 0,
        };
        let win = if o >= BASE as u64 && o < (BASE + 3 * 4096 - 16) as u64 {
            o as u32
        } else {
            BASE + below(rng, 3 * 4096 - 16) as u32
        };
        let win_bytes: Vec<u8> = (0..16).map(|j| m.read(win + j)).collect();
        writeln!(
            w,
            "acc_host {tag} {} {} {} {gas} {x1} {x2} {x3} {} {g} {} {win} {}",
            join(&page_strs),
            join(&writes.iter().map(|(a, v)| format!("{a}:{v}")).collect::<Vec<_>>()),
            join(&regs0),
            status_str(s),
            join(&regs),
            hex(&win_bytes)
        )?;
    }
    Ok(())
}

/// The accumulate host functions on the context (`write`, `checkpoint`, `yield`):
///
/// `acc_ctx <fn> <pages> <writes> <regs> <gas> <id> <accounts> <status> <gas'> <regs'> <win> <hex> <digest>`
///
/// `accounts` is `;`-separated `<id>:<supervisor>:<sup_created>:<created>:<balance>:<sup_balance>:<gratis>=<ops>`
/// (ops as for `acc_host`), inserted in order into $x$'s accounts; $y$ starts empty. `id` is $x_s$.
/// `digest` summarises the context afterwards: $x$'s modified services, its yield, each account's
/// `id.items.octets`, and $y$'s account ids and modified services.
pub fn ctx_cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    use jam_accumulate::ctx::{AccCtx, Implications, PartialState};
    use jam_accumulate::host::accumulate::{host_checkpoint, host_write, host_yield};
    use jam_collections::SortedSet;
    let count = if crate::full_scale() { n / 4 } else { n / 40 };
    let empty_impl = |id: u32, d: Accounts| Implications {
        id,
        state: PartialState {
            accounts: d,
            staging: Vec::new(),
            auth_queue: Vec::new(),
            manager: 0,
            assigners: Vec::new(),
            delegator: 0,
            registrar: 0,
            always_acc: SortedMap::empty(),
        },
        next_free: 0,
        xfers: Vec::new(),
        yield_: None,
        provisions: Vec::new(),
        modified: SortedSet::empty(),
    };
    for k in 0..count {
        let mut pages = Vec::new();
        let mut page_strs = Vec::new();
        for p in 0..3u32 {
            let perm = match below(rng, 4) {
                0 => continue,
                1 => Perm::Read,
                _ => Perm::Write,
            };
            pages.push((BASE + p * 4096, perm));
            page_strs.push(format!("{}:{}", BASE + p * 4096, if perm == Perm::Read { "r" } else { "w" }));
        }
        let mut m = Memory::empty();
        for &(a, perm) in &pages {
            Mem::set_page(&mut m, a, perm);
        }
        // accounts 0..3, with supervisors among them and small balances so FULL occurs
        let mut d: Accounts = SortedMap::empty();
        let mut accs = Vec::new();
        let mut keys: Vec<Vec<u8>> = Vec::new();
        for id in 0..below(rng, 4) as u32 + 1 {
            let (mut a, ops, ks, _) = account(rng);
            a.supervisor = below(rng, 4) as u32;
            a.supervisor_created = below(rng, 2) as u32;
            a.created = below(rng, 2) as u32;
            a.balance = match below(rng, 3) {
                0 => below(rng, 400),
                1 => rng.spread(),
                _ => 1_000_000,
            };
            a.supervisor_balance = below(rng, 200);
            a.gratis = if below(rng, 4) == 0 { rng.spread() } else { 0 };
            accs.push(format!(
                "{id}:{}:{}:{}:{}:{}:{}={ops}",
                a.supervisor, a.supervisor_created, a.created, a.balance, a.supervisor_balance, a.gratis
            ));
            keys.extend(ks);
            d.insert(id, a);
        }
        let xid = below(rng, 4) as u32;
        let mut c = AccCtx { x: empty_impl(xid, d), y: empty_impl(0, SortedMap::empty()) };
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = reg(rng);
        }
        let gas = match below(rng, 5) {
            0 => below(rng, 3000),
            1 => rng.spread(),
            _ => 1_000_000_000,
        };
        let mut writes: Vec<(u32, u8)> = Vec::new();
        let f = ["write", "write", "checkpoint", "yield"][k % 4];
        if f == "write" || f == "yield" {
            // a key (or 32 octets) and a value in memory, when the pages allow
            let at = match pages.get(below(rng, pages.len() as u64 + 1) as usize) {
                Some(&(p, _)) => p + below(rng, 4096 - 64) as u32,
                None => BASE + below(rng, 2 * 4096) as u32,
            };
            let item: Vec<u8> = if f == "yield" {
                (0..32).map(|_| rng.next() as u8).collect()
            } else {
                keys.get(below(rng, keys.len() as u64 + 1) as usize).cloned().unwrap_or_else(|| bytes(rng, 3))
            };
            let val = bytes(rng, 24);
            for (j, &b) in item.iter().chain(val.iter()).enumerate() {
                let a = at + j as u32;
                m.write(a, b);
                writes.push((a, b));
            }
            if below(rng, 4) != 0 {
                if f == "yield" {
                    regs[7] = at as u64;
                } else {
                    regs[7] = match below(rng, 5) {
                        0 | 1 => u64::MAX,
                        2 | 3 => below(rng, 5),
                        _ => rng.spread(),
                    };
                    regs[8] = at as u64;
                    regs[9] = item.len() as u64;
                    regs[10] = (at + item.len() as u32) as u64;
                    regs[11] = if below(rng, 5) == 0 { 0 } else { val.len() as u64 };
                }
            }
        }
        let regs0 = regs;
        let (s, g) = match f {
            "write" => host_write::<B, _>(gas, &mut regs, &mut m, &mut c),
            "checkpoint" => host_checkpoint(gas, &mut regs, &mut c),
            _ => host_yield(gas, &mut regs, &mut m, &mut c),
        };
        let win = BASE + below(rng, 3 * 4096 - 16) as u32;
        let win_bytes: Vec<u8> = (0..16).map(|j| m.read(win + j)).collect();
        let digest = ctx_digest(&c);
        writeln!(
            w,
            "acc_ctx {f} {} {} {} {gas} {xid} {} {} {g} {} {win} {} {digest}",
            join(&page_strs),
            join(&writes.iter().map(|(a, v)| format!("{a}:{v}")).collect::<Vec<_>>()),
            join(&regs0),
            accs.join(";"),
            status_str(s),
            join(&regs),
            hex(&win_bytes)
        )?;
    }
    Ok(())
}

/// The context summary `acc_ctx` compares (see [`ctx_cases`]).
fn ctx_digest(c: &jam_accumulate::ctx::AccCtx) -> String {
    let xm: Vec<u32> = c.x.modified.as_slice().to_vec();
    let accs: Vec<String> = c
        .x
        .state
        .accounts
        .as_slice()
        .iter()
        .map(|e| format!("{}.{}.{}", e.key, e.value.items, e.value.octets))
        .collect();
    let ya: Vec<u32> = c.y.state.accounts.as_slice().iter().map(|e| e.key).collect();
    let ym: Vec<u32> = c.y.modified.as_slice().to_vec();
    format!(
        "m={}|y={}|a={}|Y={}|M={}",
        join(&xm),
        c.x.yield_.map_or("-".to_string(), |h| hex(&h)),
        join(&accs),
        join(&ya),
        join(&ym)
    )
}

/// The privileged accumulate host functions (`bless`, `assign`, `designate`):
///
/// `acc_priv <fn> <pages> <blobs> <regs> <gas> <C> <Q> <xid> <priv> <status> <gas'> <regs'> <digest>`
///
/// `blobs` is `;`-separated `<addr>@<hex>`, octets written in order from `addr`. `C` and `Q` are the
/// core count and authorizer queue size (every other parameter 0). `priv` is $x$'s privileges
/// `<manager>:<delegator>:<registrar>:<assigners>:<always>`, assigners comma-separated (one per core),
/// always-accumulate entries `<id>.<gas>` comma-separated (ascending); the authorizer queue starts
/// as `C` queues of `Q` zero hashes and the staging keys empty. `digest` is the privileges afterwards
/// in the same form, then `|` the staging keys and `|` the queue, each as concatenated hex.
pub fn priv_cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    use jam_accumulate::ctx::{AccCtx, Implications, PartialState};
    use jam_accumulate::host::accumulate::{host_assign, host_bless, host_designate};
    use jam_collections::SortedSet;
    // each case rebuilds pages in the generated Lean (about 1–3 s), so it runs a quarter of acc_ctx's count (CI) and a sixteenth of n (full)
    let count = if crate::full_scale() { n / 16 } else { n / 160 };
    for k in 0..count {
        let f = ["bless", "bless", "assign", "designate"][k % 4];
        let cores = below(rng, 3) as u32 + 1;
        let q = below(rng, 3) as u32 + 1;
        let mut p = zero_params();
        p.core_count = cores;
        p.auth_queue_size = q;
        let xid = below(rng, 4) as u32;
        let who = |rng: &mut Lcg| if below(rng, 2) == 0 { xid } else { below(rng, 4) as u32 };
        let manager = who(rng);
        let delegator = who(rng);
        let registrar = who(rng);
        let assigners: Vec<u32> = (0..cores).map(|_| who(rng)).collect();
        let mut always: SortedMap<u32, u64> = SortedMap::empty();
        for _ in 0..below(rng, 3) {
            always.insert(below(rng, 4) as u32, rng.spread());
        }
        // designate's keys are placed in a quarter of its cases, over three present pages
        let keys_placed = f == "designate" && below(rng, 4) == 0;
        let mut pages = Vec::new();
        let mut page_strs = Vec::new();
        for pg in 0..3u32 {
            let perm = match below(rng, 6) {
                0 if !keys_placed => continue,
                1 => Perm::Read,
                _ => Perm::Write,
            };
            pages.push(BASE + pg * 4096);
            page_strs.push(format!("{}:{}", BASE + pg * 4096, if perm == Perm::Read { "r" } else { "w" }));
        }
        let mut m = Memory::empty();
        for (i, &a) in pages.iter().enumerate() {
            let perm = if page_strs[i].ends_with('r') { Perm::Read } else { Perm::Write };
            Mem::set_page(&mut m, a, perm);
        }
        let mut blobs: Vec<String> = Vec::new();
        let mut put = |m: &mut Memory, rng: &mut Lcg, bs: &[u8]| -> u64 {
            let at = match below(rng, 5) {
                0 => BASE + below(rng, 3 * 4096) as u32,
                _ => BASE + below(rng, 3 * 4096 - bs.len().min(3 * 4096 - 1) as u64) as u32,
            };
            for (j, &b) in bs.iter().enumerate() {
                m.write(at.wrapping_add(j as u32), b);
            }
            blobs.push(format!("{at}@{}", hex(bs)));
            at as u64
        };
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = reg(rng);
        }
        let role = |rng: &mut Lcg, old: u32| -> u64 {
            match below(rng, 6) {
                0 | 1 => u64::MAX,
                2 => old as u64,
                3 => below(rng, 4),
                4 => (1u64 << 32) + below(rng, 2),
                _ => rng.spread(),
            }
        };
        match f {
            "bless" => {
                regs[7] = role(rng, manager);
                regs[9] = role(rng, delegator);
                regs[10] = role(rng, registrar);
                if below(rng, 5) != 0 {
                    let mut b = Vec::new();
                    for &a in &assigners {
                        let v = match below(rng, 4) {
                            0 | 1 => a,
                            2 => u32::MAX,
                            _ => below(rng, 4) as u32,
                        };
                        b.extend_from_slice(&v.to_le_bytes());
                    }
                    regs[8] = put(&mut m, rng, &b);
                } else if below(rng, 2) == 0 {
                    regs[8] = u64::MAX;
                }
                if below(rng, 5) != 0 {
                    let mut es: Vec<(u32, u64)> = if below(rng, 2) == 0 {
                        always.as_slice().iter().map(|e| (e.key, e.value)).collect()
                    } else {
                        (0..below(rng, 3)).map(|_| (below(rng, 4) as u32, rng.spread())).collect()
                    };
                    if below(rng, 4) == 0 {
                        es.reverse();
                    }
                    let mut b = Vec::new();
                    for (id, g) in &es {
                        b.extend_from_slice(&id.to_le_bytes());
                        b.extend_from_slice(&g.to_le_bytes());
                    }
                    regs[11] = put(&mut m, rng, &b);
                    regs[12] = match below(rng, 5) {
                        0 => es.len() as u64 + 1,
                        _ => es.len() as u64,
                    };
                } else {
                    if below(rng, 2) == 0 {
                        regs[11] = u64::MAX;
                    }
                    regs[12] = below(rng, 3);
                }
            }
            "assign" => {
                regs[7] = match below(rng, 4) {
                    0 => rng.spread(),
                    _ => below(rng, cores as u64 + 1),
                };
                if below(rng, 5) != 0 {
                    let b: Vec<u8> = (0..32 * q).map(|_| (rng.next() >> 56) as u8).collect();
                    regs[8] = put(&mut m, rng, &b);
                }
                regs[9] = role(rng, xid);
            }
            _ => {
                let z = match below(rng, 4) {
                    0 => below(rng, 10),
                    1 => rng.spread(),
                    _ => 3 * (below(rng, (cores.max(2) - 1) as u64) + 2),
                };
                regs[8] = z;
                if keys_placed && z <= 9 {
                    // Pages start zeroed; each memory write costs a page rebuild in the generated
                    // Lean, so each key gets 4 random octets at a random offset and is zero elsewhere.
                    let len = 336 * z as u32;
                    let at = match below(rng, 5) {
                        0 => BASE + below(rng, 3 * 4096) as u32,
                        _ => BASE + below(rng, (3 * 4096 - len) as u64) as u32,
                    };
                    for key in 0..z as u32 {
                        let o = at.wrapping_add(336 * key + below(rng, 333) as u32);
                        let seg: Vec<u8> = (0..4).map(|_| (rng.next() >> 56) as u8).collect();
                        for (j, &b) in seg.iter().enumerate() {
                            m.write(o.wrapping_add(j as u32), b);
                        }
                        blobs.push(format!("{o}@{}", hex(&seg)));
                    }
                    regs[7] = at as u64;
                }
            }
        }
        let gas = match below(rng, 6) {
            0 => below(rng, 3000),
            1 => rng.spread(),
            _ => 1_000_000_000,
        };
        let state = PartialState {
            accounts: SortedMap::empty(),
            staging: Vec::new(),
            auth_queue: (0..cores).map(|_| vec![[0u8; 32]; q as usize]).collect(),
            manager,
            assigners: assigners.clone(),
            delegator,
            registrar,
            always_acc: always.clone(),
        };
        let x = Implications {
            id: xid,
            state,
            next_free: 0,
            xfers: Vec::new(),
            yield_: None,
            provisions: Vec::new(),
            modified: SortedSet::empty(),
        };
        let y = Implications { id: 0, ..x.clone() };
        let mut c = AccCtx { x, y };
        let priv0 = priv_str(&c.x.state);
        let regs0 = regs;
        let (s, g) = match f {
            "bless" => host_bless(gas, &mut regs, &mut m, &p, &mut c),
            "assign" => host_assign(gas, &mut regs, &mut m, &p, &mut c),
            _ => host_designate(gas, &mut regs, &mut m, &p, &mut c),
        };
        let st = &c.x.state;
        let staging: Vec<u8> = st.staging.iter().flat_map(|k| k.iter().copied()).collect();
        let queue: Vec<u8> = st.auth_queue.iter().flat_map(|qs| qs.iter().flat_map(|h| h.iter().copied())).collect();
        writeln!(
            w,
            "acc_priv {f} {} {} {} {gas} {cores} {q} {xid} {priv0} {} {g} {} {}|{}|{}",
            join(&page_strs),
            if blobs.is_empty() { "-".to_string() } else { blobs.join(";") },
            join(&regs0),
            status_str(s),
            join(&regs),
            priv_str(st),
            hex(&staging),
            hex(&queue)
        )?;
    }
    Ok(())
}

/// `<manager>:<delegator>:<registrar>:<assigners>:<always>` (see [`priv_cases`]).
fn priv_str(s: &jam_accumulate::ctx::PartialState) -> String {
    let z: Vec<String> = s.always_acc.as_slice().iter().map(|e| format!("{}.{}", e.key, e.value)).collect();
    format!("{}:{}:{}:{}:{}", s.manager, s.delegator, s.registrar, join(&s.assigners), join(&z))
}

/// Every parameter 0.
fn zero_params() -> Params {
    Params {
        item_deposit: 0,
        byte_deposit: 0,
        base_deposit: 0,
        core_count: 0,
        expunge_period: 0,
        epoch_len: 0,
        report_acc_gas: 0,
        package_auth_gas: 0,
        package_ref_gas: 0,
        block_acc_gas: 0,
        recent_history_len: 0,
        max_package_items: 0,
        max_report_deps: 0,
        max_block_tickets: 0,
        max_lookup_anchor_age: 0,
        auth_pool_size: 0,
        slot_seconds: 0,
        auth_queue_size: 0,
        rotation_period: 0,
        max_package_xts: 0,
        assurance_timeout: 0,
        max_auth_code_size: 0,
        max_input_size: 0,
        max_service_code_size: 0,
        max_package_imports: 0,
        max_report_var_size: 0,
        memo_size: 0,
        max_package_exports: 0,
        epoch_tail_start: 0,
    }
}

/// The account functions on the context (`new`, `upgrade`, `supervisor`, `eject`):
///
/// `acc_acct <fn> <pages> <blobs> <regs> <gas> <slot> <xid> <mgr>:<reg>:<next> <accounts> <status> <gas'> <regs'> <digest>`
///
/// `blobs` as for `acc_priv`; `accounts` as for `acc_ctx` (each account's creation slot is drawn so
/// `eject`'s "created this slot" check occurs); $x$'s manager, registrar and next free id are given.
/// `digest` lists $x$'s accounts afterwards (`id.balance.sbal.sup.supc.created.items.octets.gratis.g.m.parent.hash`),
/// then `|` the next free id and `|` the modified services.
pub fn acct_cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    use jam_accumulate::ctx::{AccCtx, Implications, PartialState};
    use jam_accumulate::host::accumulate::{host_eject, host_new, host_supervisor, host_upgrade};
    use jam_collections::SortedSet;
    let count = if crate::full_scale() { n / 16 } else { n / 80 };
    for k in 0..count {
        let f = ["new", "new", "upgrade", "supervisor", "eject"][k % 5];
        let slot = below(rng, 4) as u32;
        let xid = below(rng, 4) as u32;
        let xcreated = below(rng, 4) as u32;
        let mut d: Accounts = SortedMap::empty();
        let mut accs = Vec::new();
        for id in 0..below(rng, 4) as u32 + 1 {
            let (mut a, mut ops, _, _) = account(rng);
            if f == "eject" && below(rng, 2) == 0 {
                a = empty_account();
                ops = "-".to_string();
            }
            a.created = if id == xid { xcreated } else { below(rng, 4) as u32 };
            if id != xid && below(rng, 2) == 0 {
                a.supervisor = xid;
                a.supervisor_created = xcreated;
            } else {
                a.supervisor = below(rng, 4) as u32;
                a.supervisor_created = below(rng, 4) as u32;
            }
            a.balance = match below(rng, 3) {
                0 => below(rng, 400),
                1 => rng.spread() >> 8,
                _ => 1_000_000,
            };
            a.supervisor_balance = below(rng, 600);
            a.gratis = if below(rng, 4) == 0 { below(rng, 300) } else { 0 };
            accs.push(format!(
                "{id}:{}:{}:{}:{}:{}:{}={ops}",
                a.supervisor, a.supervisor_created, a.created, a.balance, a.supervisor_balance, a.gratis
            ));
            d.insert(id, a);
        }
        let mgr = if below(rng, 2) == 0 { xid } else { below(rng, 4) as u32 };
        let regr = if below(rng, 2) == 0 { xid } else { below(rng, 4) as u32 };
        let next = match below(rng, 3) {
            0 => 65536 + below(rng, 4) as u32,
            1 => below(rng, 4) as u32,
            _ => 70_000,
        };
        let mut m = Memory::empty();
        let mut page_strs = Vec::new();
        for pg in 0..2u32 {
            if below(rng, 5) != 0 {
                Mem::set_page(&mut m, BASE + pg * 4096, Perm::Write);
                page_strs.push(format!("{}:w", BASE + pg * 4096));
            }
        }
        let mut blobs: Vec<String> = Vec::new();
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = reg(rng);
        }
        let who = |rng: &mut Lcg| -> u64 {
            match below(rng, 6) {
                0 | 1 => u64::MAX,
                2 => rng.spread(),
                _ => below(rng, 4),
            }
        };
        regs[7] = who(rng);
        let at = BASE + below(rng, 4096) as u32;
        match f {
            "new" => {
                let mut e: Vec<u8> = (0..32).map(|_| (rng.next() >> 56) as u8).collect();
                let l: u32 = match below(rng, 6) {
                    0 => u32::MAX - below(rng, 2) as u32,
                    _ => below(rng, 100) as u32,
                };
                e.extend_from_slice(&l.to_le_bytes());
                e.extend_from_slice(&rng.spread().to_le_bytes());
                e.extend_from_slice(&rng.spread().to_le_bytes());
                let gr: u64 = if below(rng, 4) == 0 { below(rng, 300) } else { 0 };
                e.extend_from_slice(&gr.to_le_bytes());
                for (j, &b) in e.iter().enumerate() {
                    m.write(at + j as u32, b);
                }
                blobs.push(format!("{at}@{}", hex(&e)));
                regs[8] = match below(rng, 3) {
                    0 => below(rng, 5),
                    1 => 65536 + below(rng, 3),
                    _ => rng.spread(),
                };
                regs[9] = below(rng, 5);
                regs[10] = if below(rng, 8) == 0 { rng.spread() } else { at as u64 };
            }
            "upgrade" => {
                let h: Vec<u8> = (0..32).map(|_| (rng.next() >> 56) as u8).collect();
                for (j, &b) in h.iter().enumerate() {
                    m.write(at + j as u32, b);
                }
                blobs.push(format!("{at}@{}", hex(&h)));
                regs[8] = if below(rng, 6) == 0 { rng.spread() } else { at as u64 };
                regs[9] = rng.spread();
                regs[10] = rng.spread();
            }
            "supervisor" => {
                regs[8] = who(rng);
            }
            _ => {
                regs[7] = if below(rng, 5) == 0 { rng.spread() } else { below(rng, 5) };
            }
        }
        let gas = match below(rng, 6) {
            0 => below(rng, 5000),
            _ => 1_000_000_000,
        };
        let x = Implications {
            id: xid,
            state: PartialState {
                accounts: d,
                staging: Vec::new(),
                auth_queue: Vec::new(),
                manager: mgr,
                assigners: Vec::new(),
                delegator: 0,
                registrar: regr,
                always_acc: SortedMap::empty(),
            },
            next_free: next,
            xfers: Vec::new(),
            yield_: None,
            provisions: Vec::new(),
            modified: SortedSet::empty(),
        };
        let y = Implications { id: 0, ..x.clone() };
        let mut c = AccCtx { x, y };
        let regs0 = regs;
        let (s, g) = match f {
            "new" => host_new::<B, _>(gas, &mut regs, &mut m, slot, &mut c),
            "upgrade" => host_upgrade(gas, &mut regs, &mut m, &mut c),
            "supervisor" => host_supervisor(gas, &mut regs, &mut c),
            _ => host_eject(gas, &mut regs, slot, &mut c),
        };
        let digest: Vec<String> = c
            .x
            .state
            .accounts
            .as_slice()
            .iter()
            .map(|e| {
                let a = &e.value;
                format!(
                    "{}.{}.{}.{}.{}.{}.{}.{}.{}.{}.{}.{}.{}",
                    e.key, a.balance, a.supervisor_balance, a.supervisor, a.supervisor_created, a.created, a.items,
                    a.octets, a.gratis, a.min_acc_gas, a.min_memo_gas, a.parent, hex(&a.code_hash)
                )
            })
            .collect();
        writeln!(
            w,
            "acc_acct {f} {} {} {} {gas} {slot} {xid} {mgr}:{regr}:{next} {} {} {g} {} {}|{}|{}",
            join(&page_strs),
            if blobs.is_empty() { "-".to_string() } else { blobs.join(";") },
            join(&regs0),
            accs.join(";"),
            status_str(s),
            join(&regs),
            join(&digest),
            c.x.next_free,
            join(c.x.modified.as_slice())
        )?;
    }
    Ok(())
}

/// `transfer`, `query`, `solicit`, `forget` and `provide` (accumulation PR6):
///
/// `acc_rest <fn> <pages> <blobs> <regs> <gas> <slot> <xid> <accounts> <provs> <status> <gas'> <regs'> <digest>`
///
/// `accounts` is `;`-separated `<id>:<sup>:<supc>:<created>:<bal>:<sbal>:<gratis>:<memogas>=<ops>`,
/// where `ops` are `account`'s operations followed by request writes `s<h>.<z>.<t>` (slots
/// `:`-separated, `-` for none) and preimages `p<blob>`; the fields are set after the operations.
/// `provs` are $x$'s initial provisions `<service>.<blob>` (ascending). The parameters are all 0 but
/// $\mathsf{W}_T = 8$ and $\mathsf{D} = 32$. `digest` is
/// `<accounts'>|<modified>|<xfers>|<provisions>` with each account `<id>.<bal>.<sbal>.<items>.<octets>.<entries>.<preimages>`
/// and each transfer `<src>.<dst>.<sup>.<amount>.<gas>.<memo>`.
pub fn rest_cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    use jam_accumulate::ctx::{AccCtx, Implications, PartialState, Provision};
    use jam_accumulate::host::accumulate::{host_forget, host_provide, host_query, host_solicit, host_transfer};
    use jam_collections::SortedSet;
    const MEMO: u32 = 8;
    const D: u32 = 32;
    let alpha: [&[u8]; 4] = [&[], &[1], &[2, 7], &[9, 9, 9]];
    let params = Params {
        item_deposit: 0, byte_deposit: 0, base_deposit: 0, core_count: 0, expunge_period: D,
        epoch_len: 0, report_acc_gas: 0, package_auth_gas: 0, package_ref_gas: 0, block_acc_gas: 0,
        recent_history_len: 0, max_package_items: 0, max_report_deps: 0, max_block_tickets: 0,
        max_lookup_anchor_age: 0, auth_pool_size: 0, slot_seconds: 0, auth_queue_size: 0,
        rotation_period: 0, max_package_xts: 0, assurance_timeout: 0, max_auth_code_size: 0,
        max_input_size: 0, max_service_code_size: 0, max_package_imports: 0, max_report_var_size: 0,
        memo_size: MEMO, max_package_exports: 0, epoch_tail_start: 0,
    };
    let count = if crate::full_scale() { n / 16 } else { n / 80 };
    for k in 0..count {
        let f = ["transfer", "transfer", "query", "solicit", "forget", "provide"][k % 6];
        let slot = 30 + below(rng, 10) as u32;
        let xid = below(rng, 4) as u32;
        let xcreated = below(rng, 4) as u32;
        let nacc = 2 + below(rng, 3) as u32;
        let tid = below(rng, nacc as u64) as u32;
        let j = below(rng, 4) as usize;
        let hit = below(rng, 4) != 0;
        let mut d: Accounts = SortedMap::empty();
        let mut accs = Vec::new();
        for id in 0..nacc {
            let (mut a, ops, _, _) = account(rng);
            let mut ops: Vec<String> = if ops == "-" { Vec::new() } else { vec![ops] };
            if id == tid && hit && f != "transfer" {
                // the request the call targets, with a history of each shape
                let h = B::hash256(alpha[j]);
                let z = alpha[j].len() as u32;
                let len = if f == "provide" && below(rng, 2) == 0 { 0 } else { below(rng, 4) as usize };
                let t: Vec<u32> = (0..len).map(|_| below(rng, 12) as u32).collect();
                a.request_set::<B>(&h, z, &t);
                let ts = if t.is_empty() { "-".to_string() } else { t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":") };
                ops.push(format!("s{}.{z}.{ts}", hex(&h)));
                if below(rng, 2) == 0 {
                    a.preimages.insert(h, alpha[j].to_vec());
                    ops.push(format!("p{}", hex(alpha[j])));
                }
            }
            for _ in 0..below(rng, 3) {
                let j = below(rng, 4) as usize;
                let h = B::hash256(alpha[j]);
                let z = if below(rng, 3) == 0 { below(rng, 5) as u32 } else { alpha[j].len() as u32 };
                let len = below(rng, 4) as usize;
                let t: Vec<u32> = (0..len).map(|_| below(rng, 12) as u32).collect();
                a.request_set::<B>(&h, z, &t);
                let ts = if t.is_empty() { "-".to_string() } else { t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":") };
                ops.push(format!("s{}.{z}.{ts}", hex(&h)));
                if below(rng, 2) == 0 {
                    a.preimages.insert(h, alpha[j].to_vec());
                    ops.push(format!("p{}", hex(alpha[j])));
                }
            }
            let ops = if ops.is_empty() { "-".to_string() } else { ops.join(",") };
            a.created = if id == xid { xcreated } else { below(rng, 4) as u32 };
            if id != xid && below(rng, 2) == 0 {
                a.supervisor = xid;
                a.supervisor_created = xcreated;
            } else {
                a.supervisor = below(rng, 4) as u32;
                a.supervisor_created = below(rng, 4) as u32;
            }
            a.balance = match below(rng, 3) {
                0 => below(rng, 400),
                1 => rng.spread() >> 8,
                _ => 1_000_000,
            };
            a.supervisor_balance = below(rng, 600);
            a.gratis = if below(rng, 4) == 0 { below(rng, 300) } else { 0 };
            a.min_memo_gas = below(rng, 50);
            accs.push(format!(
                "{id}:{}:{}:{}:{}:{}:{}:{}={ops}",
                a.supervisor, a.supervisor_created, a.created, a.balance, a.supervisor_balance, a.gratis,
                a.min_memo_gas
            ));
            d.insert(id, a);
        }
        // initial provisions, ascending by (service, blob)
        let mut provs: Vec<(u32, Vec<u8>)> = Vec::new();
        for _ in 0..below(rng, 3) {
            provs.push((below(rng, 4) as u32, alpha[below(rng, 4) as usize].to_vec()));
        }
        provs.sort();
        provs.dedup();
        let prov_strs: Vec<String> = provs.iter().map(|(s, b)| format!("{s}.{}", hex(b))).collect();
        let mut m = Memory::empty();
        let mut page_strs = Vec::new();
        if below(rng, 6) != 0 {
            Mem::set_page(&mut m, BASE, Perm::Write);
            page_strs.push(format!("{BASE}:w"));
        }
        let mut blobs: Vec<String> = Vec::new();
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = reg(rng);
        }
        let who = |rng: &mut Lcg| -> u64 {
            match below(rng, 8) {
                0 | 1 => u64::MAX,
                2 => rng.spread(),
                3 => below(rng, 5),
                _ => below(rng, nacc as u64),
            }
        };
        let at = BASE + below(rng, 4000) as u32;
        let put = |m: &mut Memory, b: &[u8], blobs: &mut Vec<String>| {
            for (j, &x) in b.iter().enumerate() {
                m.write(at + j as u32, x);
            }
            if !b.is_empty() {
                blobs.push(format!("{at}@{}", hex(b)));
            }
        };
        regs[7] = if f != "transfer" && below(rng, 4) != 0 {
            if tid == xid && below(rng, 2) == 0 { u64::MAX } else { tid as u64 }
        } else {
            who(rng)
        };
        match f {
            "transfer" => {
                regs[8] = who(rng);
                regs[9] = below(rng, 5);
                regs[10] = match below(rng, 4) {
                    0 => below(rng, 100),
                    1 => below(rng, 2000),
                    2 => rng.spread(),
                    _ => 1_000_000,
                };
                regs[11] = below(rng, 80);
                regs[12] = match below(rng, 6) {
                    0 | 1 => 0,
                    2 => rng.spread(),
                    _ => {
                        let memo: Vec<u8> = (0..MEMO).map(|_| (rng.next() >> 56) as u8).collect();
                        put(&mut m, &memo, &mut blobs);
                        at as u64
                    }
                };
            }
            "provide" => {
                put(&mut m, alpha[j], &mut blobs);
                regs[8] = if below(rng, 6) == 0 { rng.spread() } else { at as u64 };
                regs[9] = match below(rng, 8) {
                    0 => below(rng, 5),
                    1 => jam_account::REQUEST_LEN_BOUND,
                    _ => alpha[j].len() as u64,
                };
            }
            _ => {
                let h = B::hash256(alpha[j]);
                put(&mut m, &h, &mut blobs);
                regs[8] = if below(rng, 6) == 0 { rng.spread() } else { at as u64 };
                regs[9] = match below(rng, 8) {
                    0 => below(rng, 5),
                    1 => jam_account::REQUEST_LEN_BOUND + below(rng, 2),
                    _ => alpha[j].len() as u64,
                };
            }
        }
        let gas = match below(rng, 6) {
            0 => below(rng, 5000),
            _ => 1_000_000_000,
        };
        let x = Implications {
            id: xid,
            state: PartialState {
                accounts: d,
                staging: Vec::new(),
                auth_queue: Vec::new(),
                manager: 0,
                assigners: Vec::new(),
                delegator: 0,
                registrar: 0,
                always_acc: SortedMap::empty(),
            },
            next_free: 0,
            xfers: Vec::new(),
            yield_: None,
            provisions: provs.iter().map(|(s, b)| Provision { service: *s, blob: b.clone() }).collect(),
            modified: SortedSet::empty(),
        };
        let y = Implications { id: 0, ..x.clone() };
        let mut c = AccCtx { x, y };
        let regs0 = regs;
        let (s, g) = match f {
            "transfer" => host_transfer(gas, &mut regs, &mut m, &params, &mut c),
            "query" => host_query::<B, _>(gas, &mut regs, &mut m, &mut c),
            "solicit" => host_solicit::<B, _>(gas, &mut regs, &mut m, slot, &mut c),
            "forget" => host_forget::<B, _>(gas, &mut regs, &mut m, slot, &params, &mut c),
            _ => host_provide::<B, _>(gas, &mut regs, &mut m, &mut c),
        };
        let accs2: Vec<String> = c
            .x
            .state
            .accounts
            .as_slice()
            .iter()
            .map(|e| {
                let a = &e.value;
                format!(
                    "{}.{}.{}.{}.{}.{}.{}",
                    e.key, a.balance, a.supervisor_balance, a.items, a.octets,
                    a.entries.as_slice().len(), a.preimages.as_slice().len()
                )
            })
            .collect();
        let xf: Vec<String> = c
            .x
            .xfers
            .iter()
            .map(|t| format!("{}.{}.{}.{}.{}.{}", t.source, t.dest, t.dest_supervisor as u8, t.amount, t.gas, hex(&t.memo)))
            .collect();
        let pv: Vec<String> = c.x.provisions.iter().map(|p| format!("{}.{}", p.service, hex(&p.blob))).collect();
        writeln!(
            w,
            "acc_rest {f} {} {} {} {gas} {slot} {xid} {} {} {} {g} {} {}|{}|{}|{}",
            join(&page_strs),
            if blobs.is_empty() { "-".to_string() } else { blobs.join(";") },
            join(&regs0),
            accs.join(";"),
            join(&prov_strs),
            status_str(s),
            join(&regs),
            join(&accs2),
            join(c.x.modified.as_slice()),
            join(&xf),
            join(&pv)
        )?;
    }
    Ok(())
}
