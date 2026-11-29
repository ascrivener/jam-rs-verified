//! Differential cases for `crates/jam-pvm/src/blob.rs`, checked by `lean/DiffTest/JamPvmBlob.lean`:
//! `pvm_parse <blob> <result>` (result `-` for none, else `code:mask:jt` with the mask as 0/1 and the
//! jump table as comma-separated decimals), `pvm_vinst <code> <mask> <i> <0|1>`,
//! `pvm_vblob <code> <mask> <0|1>` and `pvm_deblob <blob> <i> <result>`.

use crate::{hex, Lcg};
use jam_pvm::blob::{deblob, encode_nat, parse, v_blob, v_inst};
use jam_pvm::instr::format_of;
use jam_pvm::terminator::is_terminator;
use std::io::{self, Write};

fn bits(m: &[bool]) -> String {
    if m.is_empty() {
        return "-".into();
    }
    m.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn nums(v: &[u32]) -> String {
    if v.is_empty() {
        return "-".into();
    }
    let parts: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    parts.join(",")
}

/// A random, mostly well-formed blob.
fn random_blob(rng: &mut Lcg) -> Vec<u8> {
    let jl = (rng.next() >> 32) % 5;
    let z = ((rng.next() >> 32) % 6) as u8; // 5 is invalid
    let cl = (rng.next() >> 32) % 20;
    let mut v = Vec::new();
    encode_nat(jl, &mut v);
    v.push(z);
    encode_nat(cl, &mut v);
    for _ in 0..jl * (z.min(4) as u64) {
        v.push((rng.next() >> 32) as u8);
    }
    for _ in 0..cl {
        v.push((rng.next() >> 32) as u8);
    }
    let kl = (cl + 7) / 8;
    for i in 0..kl {
        let mut b = (rng.next() >> 32) as u8;
        if i + 1 == kl && (rng.next() >> 32) % 3 != 0 {
            // usually clear the padding bits
            let used = cl - 8 * i;
            if used < 8 {
                b &= (1u8 << used) - 1;
            }
        }
        v.push(b);
    }
    // Sometimes corrupt: drop or append an octet, or flip one.
    match (rng.next() >> 32) % 6 {
        0 if !v.is_empty() => {
            v.pop();
        }
        1 => v.push((rng.next() >> 32) as u8),
        2 if !v.is_empty() => {
            let i = ((rng.next() >> 32) as usize) % v.len();
            v[i] ^= 1 << ((rng.next() >> 32) % 8);
        }
        _ => {}
    }
    v
}

/// A structured program: valid opcodes, each followed by a few argument octets, the mask set at each
/// instruction start; usually ending with a block terminator.
fn random_program(rng: &mut Lcg) -> (Vec<u8>, Vec<bool>) {
    let valid: Vec<u8> = (0..=255u8).filter(|&o| format_of(o).is_some()).collect();
    let term: Vec<u8> = valid.iter().copied().filter(|&o| is_terminator(o)).collect();
    let (mut code, mut mask) = (Vec::new(), Vec::new());
    let n = (rng.next() >> 32) % 6;
    for k in 0..=n {
        let last = k == n;
        let op = if last && (rng.next() >> 32) % 4 != 0 {
            term[((rng.next() >> 32) as usize) % term.len()]
        } else if (rng.next() >> 32) % 10 == 0 {
            ((rng.next() >> 32) % 256) as u8
        } else {
            valid[((rng.next() >> 32) as usize) % valid.len()]
        };
        code.push(op);
        mask.push(true);
        for _ in 0..((rng.next() >> 32) % 4) {
            code.push((rng.next() >> 32) as u8);
            mask.push(false);
        }
    }
    if (rng.next() >> 32) % 10 == 0 {
        mask.pop();
    }
    (code, mask)
}

fn pack(mask: &[bool]) -> Vec<u8> {
    let mut v = vec![0u8; (mask.len() + 7) / 8];
    for (i, &b) in mask.iter().enumerate() {
        if b {
            v[i / 8] |= 1 << (i % 8);
        }
    }
    v
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 4 {
        let p = random_blob(rng);
        let r = match parse(&p) {
            None => "-".to_string(),
            Some(b) => format!("{}:{}:{}", hex(&b.code), bits(&b.mask), nums(&b.jump_table)),
        };
        writeln!(w, "pvm_parse {} {r}", hex(&p))?;

        let len = (rng.next() % 12) as usize;
        let code: Vec<u8> = (0..len).map(|_| (rng.next() % 256) as u8).collect();
        let ml = if rng.next() % 5 == 0 { (rng.next() % 12) as usize } else { len };
        let mask: Vec<bool> = (0..ml).map(|_| rng.next() % 2 == 0).collect();
        let i = (rng.next() % 14) as usize;
        writeln!(w, "pvm_vinst {} {} {i} {}", hex(&code), bits(&mask), v_inst(&code, &mask, i) as u8)?;

        let (code, mask) = random_program(rng);
        writeln!(w, "pvm_vblob {} {} {}", hex(&code), bits(&mask), v_blob(&code, &mask) as u8)?;
        if code.len() == mask.len() {
            let mut p = Vec::new();
            encode_nat(0, &mut p);
            p.push(0);
            encode_nat(code.len() as u64, &mut p);
            p.extend_from_slice(&code);
            p.extend_from_slice(&pack(&mask));
            let i = (rng.next() % (code.len() as u64 + 2)) as usize;
            let r = match deblob(&p, i) {
                None => "-".to_string(),
                Some(b) => format!("{}:{}:{}", hex(&b.code), bits(&b.mask), nums(&b.jump_table)),
            };
            writeln!(w, "pvm_deblob {} {i} {r}", hex(&p))?;
        }
    }
    Ok(())
}
