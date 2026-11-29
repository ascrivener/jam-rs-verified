//! Differential cases for `jam_work`. Each line is checked by the `work_*` arms of
//! `lean/DiffTest/JamWork.lean`.

use std::io::{self, Write};

use jam_codec::{Encode, WorkError, WorkResult};
use jam_work::{AccumulateInput, DeferredTransfer, OperandTuple, Params};

use crate::{hex, Lcg};

fn bytes(rng: &mut Lcg, len: usize) -> Vec<u8> {
    (0..len).map(|_| rng.next() as u8).collect()
}

fn hash(rng: &mut Lcg) -> [u8; 32] {
    let mut h = [0u8; 32];
    h.copy_from_slice(&bytes(rng, 32));
    h
}

/// `work_params <29 decimals, ,-separated> <encoding>`.
fn params_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let v: Vec<u64> = (0..29).map(|_| rng.spread()).collect();
    let u = |x: u64| x as u32;
    let p = Params {
        item_deposit: v[0], byte_deposit: v[1], base_deposit: v[2], core_count: u(v[3]),
        expunge_period: u(v[4]), epoch_len: u(v[5]), report_acc_gas: v[6], package_auth_gas: v[7],
        package_ref_gas: v[8], block_acc_gas: v[9], recent_history_len: u(v[10]),
        max_package_items: u(v[11]), max_report_deps: u(v[12]), max_block_tickets: u(v[13]),
        max_lookup_anchor_age: u(v[14]), auth_pool_size: u(v[15]), slot_seconds: u(v[16]),
        auth_queue_size: u(v[17]), rotation_period: u(v[18]), max_package_xts: u(v[19]),
        assurance_timeout: u(v[20]), max_auth_code_size: u(v[21]), max_input_size: u(v[22]),
        max_service_code_size: u(v[23]), max_package_imports: u(v[24]), max_report_var_size: u(v[25]),
        memo_size: u(v[26]), max_package_exports: u(v[27]), epoch_tail_start: u(v[28]),
    };
    let wide = [0usize, 1, 2, 6, 7, 8, 9];
    let fields: Vec<String> = (0..29)
        .map(|i| if wide.contains(&i) { v[i].to_string() } else { (v[i] as u32).to_string() })
        .collect();
    let mut out = Vec::new();
    p.encode(&mut out);
    writeln!(w, "work_params {} {}", fields.join(","), hex(&out))
}

/// A work result: `o<hex>` for output, `e<0..5>` for an error.
fn result(rng: &mut Lcg) -> (WorkResult, String) {
    match rng.next() % 7 {
        6 => {
            let n = (rng.next() % 5) as usize;
            let o = bytes(rng, n);
            let s = format!("o{}", hex(&o));
            (WorkResult::Ok(o), s)
        }
        k => {
            let e = match k {
                0 => WorkError::OutOfGas,
                1 => WorkError::Panic,
                2 => WorkError::BadExports,
                3 => WorkError::Oversize,
                4 => WorkError::Bad,
                _ => WorkError::Big,
            };
            (WorkResult::Err(e), format!("e{k}"))
        }
    }
}

/// `work_operand <p> <e> <a> <y> <g> <t> <result> <encoding>` (as an `AccumulateInput`).
fn operand_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (p, e, a, y) = (hash(rng), hash(rng), hash(rng), hash(rng));
    let g = rng.spread();
    let tn = (rng.next() % 6) as usize;
    let t = bytes(rng, tn);
    let (r, rs) = result(rng);
    let o = OperandTuple {
        package_hash: p, segment_root: e, authorizer: a, payload_hash: y, gas_limit: g,
        auth_trace: t.clone(), result: r,
    };
    let mut out = Vec::new();
    AccumulateInput::Operand(o).encode(&mut out);
    writeln!(w, "work_operand {} {} {} {} {g} {} {rs} {}", hex(&p), hex(&e), hex(&a), hex(&y), hex(&t), hex(&out))
}

/// `work_transfer <s> <d> <0|1> <amount> <memo> <gas> <encoding>` (as an `AccumulateInput`).
fn transfer_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (s, d) = (rng.next() as u32, rng.next() as u32);
    let u = rng.next() % 2 == 0;
    let (amount, gas) = (rng.spread(), rng.spread());
    let mn = (rng.next() % 8) as usize;
    let memo = bytes(rng, mn);
    let x = DeferredTransfer { source: s, dest: d, dest_supervisor: u, amount, memo: memo.clone(), gas };
    let mut out = Vec::new();
    AccumulateInput::Transfer(x).encode(&mut out);
    writeln!(w, "work_transfer {s} {d} {} {amount} {} {gas} {}", u as u8, hex(&memo), hex(&out))
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 8 {
        params_case(w, rng)?;
        operand_case(w, rng)?;
        transfer_case(w, rng)?;
    }
    Ok(())
}
