//! Differential cases for `crates/jam-pvm/src/blob.rs`, checked by `lean/DiffTest/JamPvmBlob.lean`:
//! `pvm_parse <blob> <result>` (result `-` for none, else `code:mask:jt` with the mask as 0/1 and the
//! jump table as comma-separated decimals) and `pvm_vinst <code> <mask> <i> <0|1>`.

use crate::{hex, Lcg};
use jam_pvm::blob::{encode_nat, parse, v_inst};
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
    let jl = rng.next() % 5;
    let z = (rng.next() % 6) as u8; // 5 is invalid
    let cl = rng.next() % 20;
    let mut v = Vec::new();
    encode_nat(jl, &mut v);
    v.push(z);
    encode_nat(cl, &mut v);
    for _ in 0..jl * (z.min(4) as u64) {
        v.push(rng.next() as u8);
    }
    for _ in 0..cl {
        v.push(rng.next() as u8);
    }
    let kl = (cl + 7) / 8;
    for i in 0..kl {
        let mut b = rng.next() as u8;
        if i + 1 == kl && rng.next() % 3 != 0 {
            // usually clear the padding bits
            let used = cl - 8 * i;
            if used < 8 {
                b &= (1u8 << used) - 1;
            }
        }
        v.push(b);
    }
    // Sometimes corrupt: drop or append an octet, or flip one.
    match rng.next() % 6 {
        0 if !v.is_empty() => {
            v.pop();
        }
        1 => v.push(rng.next() as u8),
        2 if !v.is_empty() => {
            let i = (rng.next() as usize) % v.len();
            v[i] ^= 1 << (rng.next() % 8);
        }
        _ => {}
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
    }
    Ok(())
}
