//! $\Psi_A$, the accumulate invocation (GP v0.8.1 eq. `accinvocation`), as jam-lean's `JAM.psiA` and
//! `JAM.psiARun` define it: credit the incoming transfers, build the initial implications
//! $I(\mathbf{e}, \mathbf{m}, s)$, run the service's code under $\Psi_M$ with the accumulate handler
//! $F$, and take the regular or the exceptional dimension by the output.
//!
//! $\Psi_M$ is a parameter (`Invoke`), the hash $\mathcal{H}$ too (`Blake2b256`). Proved equal to jam-lean
//! in `lean/Refines/JamAccumulate/PsiA.lean`.

use core::marker::PhantomData;

use crate::ctx::{AccCtx, Implications, PartialState, Provision};
use crate::handler::{AccEnv, AccHandler};
use crate::host::accumulate::check_id;
use crate::invoke::Invoke;
use crate::outer::AccOut;
use jam_account::{Accounts, ServiceAccount};
use jam_hash::Blake2b256;
use jam_codec::{decode_le, encode_nat};
use jam_collections::{SortedMap, SortedSet};
use jam_codec::{WorkDigest, WorkReport};
use crate::queue::clone_result;
use jam_pvm::mem::Mem;
use jam_pvm::psi_m::InvOutput;
use jam_work::{AccumulateInput, DeferredTransfer, OperandTuple, Params};

/// $\mathsf{W}_C$, the largest service code (GP v0.8.1 Appendix I.4.4; jam-lean's `Cmaxservicecodesize`).
const MAX_SERVICE_CODE: usize = 4_000_000;

/// A copy of the parameters, field by field.
pub fn clone_params(p: &Params) -> Params {
    Params {
        item_deposit: p.item_deposit,
        byte_deposit: p.byte_deposit,
        base_deposit: p.base_deposit,
        core_count: p.core_count,
        expunge_period: p.expunge_period,
        epoch_len: p.epoch_len,
        report_acc_gas: p.report_acc_gas,
        package_auth_gas: p.package_auth_gas,
        package_ref_gas: p.package_ref_gas,
        block_acc_gas: p.block_acc_gas,
        recent_history_len: p.recent_history_len,
        max_package_items: p.max_package_items,
        max_report_deps: p.max_report_deps,
        max_block_tickets: p.max_block_tickets,
        max_lookup_anchor_age: p.max_lookup_anchor_age,
        auth_pool_size: p.auth_pool_size,
        slot_seconds: p.slot_seconds,
        auth_queue_size: p.auth_queue_size,
        rotation_period: p.rotation_period,
        max_package_xts: p.max_package_xts,
        assurance_timeout: p.assurance_timeout,
        max_auth_code_size: p.max_auth_code_size,
        max_input_size: p.max_input_size,
        max_service_code_size: p.max_service_code_size,
        max_package_imports: p.max_package_imports,
        max_report_var_size: p.max_report_var_size,
        memo_size: p.memo_size,
        max_package_exports: p.max_package_exports,
        epoch_tail_start: p.epoch_tail_start,
    }
}

/// $I(\mathbf{e}, \mathbf{m}, s)$ (GP v0.8.1 eq. `accinvocation`): the initial implications, with the
/// modified set `m` and the next free id
/// $\text{check}((\mathcal{E}_4^{-1}(\mathcal{H}(\mathcal{E}(s, \eta'_0, \mathbf{H}_T))) \bmod (2^{32} - \mathsf{S} - 2^8)) + \mathsf{S})$.
///
/// Refines `JAM.initImplications e s slot entropy m`.
pub fn init_implications<H: Blake2b256>(e: PartialState, s: u32, slot: u32, entropy: &[u8; 32], m: SortedSet<u32>) -> Implications {
    let mut buf: Vec<u8> = Vec::new();
    encode_nat(s as u64, &mut buf);
    buf.extend_from_slice(entropy);
    encode_nat(slot as u64, &mut buf);
    let h = H::hash256(&buf);
    let i = decode_le(&h, 0, 4) % (4294967296 - 65536 - 256) + 65536;
    let fuel = e.accounts.len() as u64 + 1;
    let nf = check_id(&e.accounts, fuel, i);
    Implications {
        id: s,
        state: e,
        next_free: nf as u32,
        xfers: Vec::new(),
        yield_: None,
        provisions: Vec::new(),
        modified: m,
    }
}

/// The amount an input credits to the balance: a transfer's without the destination-supervisor flag.
pub fn bal_amount(i: &AccumulateInput) -> u64 {
    match i {
        AccumulateInput::Transfer(t) => {
            if t.dest_supervisor {
                0
            } else {
                t.amount
            }
        }
        AccumulateInput::Operand(_) => 0,
    }
}

/// The amount an input credits to the supervisor balance: a transfer's with the flag.
pub fn sup_amount(i: &AccumulateInput) -> u64 {
    match i {
        AccumulateInput::Transfer(t) => {
            if t.dest_supervisor {
                t.amount
            } else {
                0
            }
        }
        AccumulateInput::Operand(_) => 0,
    }
}

/// Whether an input is a transfer.
pub fn is_transfer(i: &AccumulateInput) -> bool {
    match i {
        AccumulateInput::Transfer(_) => true,
        AccumulateInput::Operand(_) => false,
    }
}

/// The amounts of the incoming transfers: to the balance (without the destination-supervisor flag)
/// and to the supervisor balance (with it), and whether any transfer came in.
pub fn transfer_sums(inputs: &[AccumulateInput]) -> (u64, u64, bool) {
    let mut to_bal: u64 = 0;
    let mut to_sup: u64 = 0;
    let mut any = false;
    let mut k: usize = 0;
    while k < inputs.len() {
        to_bal = to_bal + bal_amount(&inputs[k]);
        to_sup = to_sup + sup_amount(&inputs[k]);
        any = any || is_transfer(&inputs[k]);
        k += 1;
    }
    (to_bal, to_sup, any)
}

/// The account with the incoming transfers credited.
pub fn credited(a: &ServiceAccount, to_bal: u64, to_sup: u64) -> ServiceAccount {
    let mut a2 = a.clone();
    a2.balance = a2.balance + to_bal;
    a2.supervisor_balance = a2.supervisor_balance + to_sup;
    a2
}

/// A copy of an octet sequence.
fn copy_bytes(b: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    v.extend_from_slice(b);
    v
}

/// $a_c$: the preimage of the account's code hash, if any (jam-lean's `ServiceAccount.code`).
pub fn code_of(a: &ServiceAccount) -> Option<Vec<u8>> {
    match a.preimages.get(&a.code_hash) {
        Some(c) => Some(copy_bytes(c)),
        None => None,
    }
}

/// The code of service `s` in `d`, if it is a service with code.
pub fn code_in(d: &Accounts, s: u32) -> Option<Vec<u8>> {
    match d.get(&s) {
        Some(a) => code_of(a),
        None => None,
    }
}

/// Service `s`'s account in `d` with the incoming transfers credited, if it is a service.
pub fn credited_in(d: &Accounts, s: u32, to_bal: u64, to_sup: u64) -> Option<ServiceAccount> {
    match d.get(&s) {
        Some(a) => Some(credited(a, to_bal, to_sup)),
        None => None,
    }
}

/// $\Psi_A$'s arguments $\mathcal{E}(t, s, |\mathbf{i}|)$.
pub fn psi_a_args(slot: u32, s: u32, n: usize) -> Vec<u8> {
    let mut args: Vec<u8> = Vec::new();
    encode_nat(slot as u64, &mut args);
    encode_nat(s as u64, &mut args);
    encode_nat(n as u64, &mut args);
    args
}

/// The first 32 octets of `out` as a hash (`out` has 32).
fn hash_of(out: &[u8]) -> [u8; 32] {
    let mut y = [0u8; 32];
    let mut i: usize = 0;
    while i < 32 {
        y[i] = out[i];
        i += 1;
    }
    y
}

/// Δ₁'s result from one dimension of the final context, with the gas used and the yield.
fn out_of(x: Implications, yield_: Option<[u8; 32]>, gas_used: u64) -> AccOut {
    AccOut {
        state: x.state,
        modified: x.modified,
        xfers: x.xfers,
        yield_,
        gas_used,
        provisions: x.provisions,
    }
}

/// Nothing happened: the state, the modified set, and no transfers, yield, gas or provisions.
fn unchanged(st: PartialState, m: SortedSet<u32>) -> AccOut {
    let xfers: Vec<DeferredTransfer> = Vec::new();
    let provisions: Vec<Provision> = Vec::new();
    AccOut { state: st, modified: m, xfers, yield_: None, gas_used: 0, provisions }
}

/// $\Psi_A$ from the state `st` with the incoming transfers credited and the modified set `m`: look
/// up $s$'s code and run it (jam-lean's `psiARun`). `g` is $\min(g, 2^{64} - 1)$.
pub fn psi_a_run<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    st: PartialState,
    slot: u32,
    s: u32,
    g: u64,
    inputs: Vec<AccumulateInput>,
    m: SortedSet<u32>,
) -> AccOut {
    let code = code_in(&st.accounts, s);
    match code {
        None => unchanged(st, m),
        Some(c) => {
            if c.len() > MAX_SERVICE_CODE {
                unchanged(st, m)
            } else {
                let args = psi_a_args(slot, s, inputs.len());
                let x = init_implications::<H>(st, s, slot, entropy, m);
                let y = x.clone();
                let b = copy_bytes(&c);
                let env = AccEnv { params: clone_params(params), slot, entropy: *entropy, inputs, code: c };
                let mut h: AccHandler<H> = AccHandler { env, ctx: AccCtx { x, y }, hasher: PhantomData };
                let (u, o) = inv.invoke(&b, 5, g, &args, &mut h);
                let ctx = h.ctx;
                match o {
                    InvOutput::Oog => {
                        let yy = ctx.y.yield_;
                        out_of(ctx.y, yy, u)
                    }
                    InvOutput::Panic => {
                        let yy = ctx.y.yield_;
                        out_of(ctx.y, yy, u)
                    }
                    InvOutput::Ok(out) => {
                        if out.len() == 32 {
                            out_of(ctx.x, Some(hash_of(&out)), u)
                        } else {
                            let yx = ctx.x.yield_;
                            out_of(ctx.x, yx, u)
                        }
                    }
                }
            }
        }
    }
}

/// $\Psi_A(\mathbf{e}, t, s, g, \mathbf{i})$ (GP v0.8.1 eq. `accinvocation`): nothing if $s$ is not a
/// service; otherwise credit the incoming transfers to $s$'s balance or, with the
/// destination-supervisor flag, its supervisor balance, mark $s$ modified if any transfer came in, and
/// run $s$'s code ([`psi_a_run`]). `g` is $\min(g, 2^{64} - 1)$.
///
/// Refines `JAM.psiA params entropy e slot s g inputs`.
pub fn psi_a<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    e: &PartialState,
    slot: u32,
    s: u32,
    g: u64,
    inputs: Vec<AccumulateInput>,
) -> AccOut {
    if !e.accounts.contains(&s) {
        return unchanged(e.clone(), SortedSet::empty());
    }
    let (to_bal, to_sup, any) = transfer_sums(&inputs);
    let a2 = credited_in(&e.accounts, s, to_bal, to_sup);
    match a2 {
        None => unchanged(e.clone(), SortedSet::empty()),
        Some(a2) => {
            let mut st = e.clone();
            st.accounts.insert(s, a2);
            let mut m: SortedSet<u32> = SortedSet::empty();
            if any {
                m.insert(s);
            }
            psi_a_run::<I, M, H>(inv, params, entropy, st, slot, s, g, inputs, m)
        }
    }
}

/// $a + b$, saturating at $2^{64} - 1$.
pub fn sat_add(a: u64, b: u64) -> u64 {
    if a > 18446744073709551615 - b {
        18446744073709551615
    } else {
        a + b
    }
}

/// $\mathbf{f}[s]$, or 0 when $s$ has no free gas.
pub fn free_gas(f: &SortedMap<u32, u64>, s: u32) -> u64 {
    match f.get(&s) {
        Some(x) => *x,
        None => 0,
    }
}

/// The operand tuple of digest `d` of report `w` (GP v0.8.1 eq. `accone`).
pub fn operand_of(w: &WorkReport, d: &WorkDigest) -> AccumulateInput {
    AccumulateInput::Operand(OperandTuple {
        package_hash: w.spec.package_hash,
        segment_root: w.spec.segment_root,
        authorizer: w.authorizer_hash,
        payload_hash: d.payload_hash,
        gas_limit: d.gas_limit,
        auth_trace: copy_bytes(&w.auth_trace),
        result: clone_result(&d.result),
    })
}

/// Δ₁'s inputs for service `s`: the transfers to `s` in order, then the operand tuples of the
/// digests for `s`, report by report.
pub fn acc_inputs(t: &[DeferredTransfer], r: &[WorkReport], s: u32) -> Vec<AccumulateInput> {
    let mut v: Vec<AccumulateInput> = Vec::new();
    let mut k: usize = 0;
    while k < t.len() {
        if t[k].dest == s {
            v.push(AccumulateInput::Transfer(t[k].clone()));
        }
        k += 1;
    }
    let mut i: usize = 0;
    while i < r.len() {
        v = report_inputs(&r[i], s, v);
        i += 1;
    }
    v
}

/// `v` with the operand tuples of report `w`'s digests for service `s` appended.
pub fn report_inputs(w: &WorkReport, s: u32, v: Vec<AccumulateInput>) -> Vec<AccumulateInput> {
    let mut v = v;
    let mut j: usize = 0;
    while j < w.digests.len() {
        if w.digests[j].service == s {
            v.push(operand_of(w, &w.digests[j]));
        }
        j += 1;
    }
    v
}

/// `g` plus the gas limits of report `w`'s digests for service `s`, saturating.
pub fn report_gas(w: &WorkReport, s: u32, g: u64) -> u64 {
    let mut g = g;
    let mut j: usize = 0;
    while j < w.digests.len() {
        if w.digests[j].service == s {
            g = sat_add(g, w.digests[j].gas_limit);
        }
        j += 1;
    }
    g
}

/// Δ₁'s gas for service `s`, $\min(\mathbf{f}[s] + \sum \mathbf{t}_g + \sum \mathbf{d}_g, 2^{64} - 1)$.
pub fn acc_gas(t: &[DeferredTransfer], r: &[WorkReport], f: &SortedMap<u32, u64>, s: u32) -> u64 {
    let mut g = free_gas(f, s);
    let mut k: usize = 0;
    while k < t.len() {
        if t[k].dest == s {
            g = sat_add(g, t[k].gas);
        }
        k += 1;
    }
    let mut i: usize = 0;
    while i < r.len() {
        g = report_gas(&r[i], s, g);
        i += 1;
    }
    g
}

/// $\Delta_1(\mathbf{e}, \mathbf{t}, \mathbf{r}, \mathbf{f}, s)$ (GP v0.8.1 eq. `accone`): $\Psi_A$ of `s`
/// with its transfers and operands as inputs and their gas plus its free gas.
///
/// Refines `JAM.accOne params entropy slot e t r f s`.
pub fn acc_one<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    slot: u32,
    e: &PartialState,
    t: &[DeferredTransfer],
    r: &[WorkReport],
    f: &SortedMap<u32, u64>,
    s: u32,
) -> AccOut {
    let inputs = acc_inputs(t, r, s);
    let g = acc_gas(t, r, f, s);
    psi_a::<I, M, H>(inv, params, entropy, e, slot, s, g, inputs)
}
