//! Timing harness for jam-rs-verified (docs/bench.md). Not proved code, never extracted.
//!
//! Each row times one operation (median of several batches, after a warm-up) and prints a markdown
//! table, with absolute time and the share of JAM's 6 s slot. Rows marked "reference" time an
//! outside crate for comparison; they are not our code. A per-block estimate combines the rows
//! with the Gray Paper's per-block counts at full size (V = 1023 validators, C = 341 cores).
//!
//! Usage: `jam-bench [--quick]` (`--quick` shrinks the inputs, for a smoke test).

use std::hint::black_box;
use std::time::Instant;

use jam_hash::Blake2b256;

const SLOT_S: f64 = 6.0;

/// Median seconds per call of `f`, over `batches` batches of `iters` calls, after one warm-up batch.
fn time<F: FnMut()>(iters: u32, batches: u32, mut f: F) -> f64 {
    for _ in 0..iters {
        f();
    }
    let mut v: Vec<f64> = (0..batches)
        .map(|_| {
            let t = Instant::now();
            for _ in 0..iters {
                f();
            }
            t.elapsed().as_secs_f64() / iters as f64
        })
        .collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

struct Row {
    name: String,
    kind: &'static str,
    secs: f64,
    note: String,
}

fn fmt_time(s: f64) -> String {
    if s < 1e-6 {
        format!("{:.1} ns", s * 1e9)
    } else if s < 1e-3 {
        format!("{:.2} µs", s * 1e6)
    } else if s < 1.0 {
        format!("{:.2} ms", s * 1e3)
    } else {
        format!("{:.2} s", s)
    }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

// ---- hash adapters ----

struct OurBlake;
impl jam_trie::Hasher for OurBlake {
    fn hash256(m: &[u8]) -> [u8; 32] {
        jam_hash::Blake2b::hash256(m)
    }
}

/// Reference SHA-512 (the `sha2` crate), until our proved SHA-512 lands.
struct RefSha512;
impl jam_crypto_field::Sha512 for RefSha512 {
    fn sha512(m: &[u8]) -> [u8; 64] {
        use sha2::Digest;
        sha2::Sha512::digest(m).into()
    }
}

fn ref_blake2b256(m: &[u8]) -> [u8; 32] {
    use blake2::digest::{Update, VariableOutput};
    let mut h = blake2::Blake2bVar::new(32).unwrap();
    h.update(m);
    let mut out = [0u8; 32];
    h.finalize_variable(&mut out).unwrap();
    out
}

// ---- PVM program ----

/// `jam_pvm` blob with an empty jump table and every listed offset an instruction start.
fn blob(code: &[u8], starts: &[usize]) -> Vec<u8> {
    let mut p = Vec::new();
    jam_pvm::blob::encode_nat(0, &mut p);
    p.push(1);
    jam_pvm::blob::encode_nat(code.len() as u64, &mut p);
    p.extend_from_slice(code);
    let mut packed = vec![0u8; code.len().div_ceil(8)];
    for &k in starts {
        packed[k / 8] |= 1 << (k % 8);
    }
    p.extend_from_slice(&packed);
    p
}

/// A loop of `n` iterations, 5 instructions each (add_64, xor, mul_64, add_imm_64, branch_ne_imm),
/// then halt. Returns the blob and its instruction count.
fn alu_loop(n: u32) -> (Vec<u8>, u64) {
    let b = n.to_le_bytes();
    let mut code = Vec::new();
    let mut starts = Vec::new();
    let mut ins = |code: &mut Vec<u8>, bytes: &[u8]| {
        starts.push(code.len());
        code.extend_from_slice(bytes);
    };
    ins(&mut code, &[51, 2, b[0], b[1], b[2], b[3]]); // load_imm φ2 ← n
    ins(&mut code, &[51, 4, 7]); // load_imm φ4 ← 7
    ins(&mut code, &[1]); // fallthrough: the loop head starts a block
    let head = code.len();
    ins(&mut code, &[200, 3 | (4 << 4), 3]); // add_64 φ3 ← φ3 + φ4
    ins(&mut code, &[211, 3 | (2 << 4), 5]); // xor φ5 ← φ3 ⊕ φ2
    ins(&mut code, &[202, 5 | (4 << 4), 6]); // mul_64 φ6 ← φ5 · φ4
    ins(&mut code, &[149, 2 | (2 << 4), 0xFF]); // add_imm_64 φ2 ← φ2 − 1
    let br = code.len();
    let off = (head as i64 - br as i64) as i8 as u8;
    ins(&mut code, &[82, 2, off]); // branch_ne_imm φ2 ≠ 0 → head
    ins(&mut code, &[51, 1, 0, 0, 0xFF, 0xFF]); // load_imm φ1 ← 2^32 − 2^16
    ins(&mut code, &[50, 1]); // jump_ind φ1: halt
    (blob(&code, &starts), 3 + 5 * n as u64 + 2)
}

/// The ALU loop on the recompiler with the real `NativeRuntime`: compile + install once, then time
/// Ψ_H execution alone, and separately the compile + install step. Checks the gas used equals the
/// interpreter's. Returns the execution gas rate.
#[cfg(target_arch = "aarch64")]
fn recompiler_rows(
    p: &[u8],
    gas0: u64,
    gas_interp: u64,
    instrs: u64,
    rows: &mut Vec<Row>,
) -> Option<f64> {
    use jam_recomp_rt::host_loop::{psi_h_native, Ctx};
    use jam_recomp_rt::native_mem::NativeMem;
    use jam_recomp_rt::psi_m::Runtime;
    let mut rt = jam_recomp_native::NativeRuntime::default();
    let t_compile = time(1, 5, || {
        let m = jam_recomp_arm64::compile::compile(black_box(p));
        black_box(rt.install(&m.code));
    });
    let m = jam_recomp_arm64::compile::compile(p);
    let (code, exit) = rt.install(&m.code);
    let pl = jam_recomp_rt::place::place_code(&m, code, exit)
        .expect("place_code accepts the runtime's bases");
    let mut mem = NativeMem::new();
    let run = |mem: &mut NativeMem, rt: &mut jam_recomp_native::NativeRuntime| {
        let mut regs = [0u64; 13];
        let mut ctx = Ctx { w: [0; 22] };
        let mut host = jam_pvm::psi_h::CountingHost { calls: 0 };
        psi_h_native(
            p, &pl, rt, &mut ctx, mem, 0, gas0, false, &mut regs, &mut host,
        )
    };
    let (st, _, g, _) = run(&mut mem, &mut rt);
    assert!(
        st == jam_pvm::exec::Status::Halt,
        "the ALU loop halts on the recompiler"
    );
    assert_eq!(
        gas0 - g,
        gas_interp,
        "recompiler and interpreter charge the same gas"
    );
    let t = time(1, 5, || {
        black_box(run(&mut mem, &mut rt));
    });
    let rate = gas_interp as f64 / t;
    rows.push(Row {
        name: format!("PVM ALU loop, {} instructions", instrs),
        kind: "ours (recompiler, NativeRuntime; execution only)",
        secs: t,
        note: format!(
            "{:.2} ns/instr; {:.0} Mgas/s",
            t / instrs as f64 * 1e9,
            rate / 1e6
        ),
    });
    rows.push(Row {
        name: "PVM ALU loop: compile + install".into(),
        kind: "ours (recompiler compile, ExecBuf)",
        secs: t_compile,
        note: format!("{} code bytes", m.code.len()),
    });
    Some(rate)
}

#[cfg(not(target_arch = "aarch64"))]
fn recompiler_rows(_: &[u8], _: u64, _: u64, _: u64, rows: &mut Vec<Row>) -> Option<f64> {
    rows.push(Row {
        name: "PVM ALU loop, recompiler".into(),
        kind: "n/a (ARM64 only)",
        secs: f64::NAN,
        note: String::new(),
    });
    None
}

/// A loop of `n` iterations of `body` (decrementing φ2, branching back while non-zero), after the
/// `pre` instructions, then halt. Returns the blob and its instruction count.
fn loop_blob(n: u32, pre: &[&[u8]], body: &[&[u8]]) -> (Vec<u8>, u64) {
    let b = n.to_le_bytes();
    let mut code = Vec::new();
    let mut starts = Vec::new();
    let mut ins = |code: &mut Vec<u8>, bytes: &[u8]| {
        starts.push(code.len());
        code.extend_from_slice(bytes);
    };
    ins(&mut code, &[51, 2, b[0], b[1], b[2], b[3]]); // load_imm φ2 ← n
    for i in pre {
        ins(&mut code, i);
    }
    ins(&mut code, &[1]); // fallthrough: the loop head starts a block
    let head = code.len();
    for i in body {
        ins(&mut code, i);
    }
    ins(&mut code, &[149, 2 | (2 << 4), 0xFF]); // add_imm_64 φ2 ← φ2 − 1
    let br = code.len();
    ins(&mut code, &[82, 2, (head as i64 - br as i64) as i8 as u8]); // branch_ne_imm φ2 ≠ 0
    ins(&mut code, &[51, 1, 0, 0, 0xFF, 0xFF]);
    ins(&mut code, &[50, 1]); // halt
    let k = 1 + pre.len() as u64 + 1;
    (
        blob(&code, &starts),
        k + (body.len() as u64 + 2) * n as u64 + 2,
    )
}

/// The RW page the memory loop uses.
const DATA_PAGE: u32 = 0x2_0000;

/// One workload on the interpreter (Ψ_H with `CountingHost`) and, on ARM64, the recompiler: times
/// both, checks they halt with the same gas, and returns the two rates.
fn pair_rows(name: &str, p: &[u8], instrs: u64, rows: &mut Vec<Row>) -> (f64, Option<f64>) {
    let gas0 = u64::MAX / 4;
    let run_i = || {
        let mut regs = [0u64; 13];
        let mut mem = jam_pvm::memory::Memory::empty();
        mem.set_page(DATA_PAGE, jam_pvm::memory::Perm::Write);
        let mut host = jam_pvm::psi_h::CountingHost { calls: 0 };
        jam_pvm::psi_h::psi_h(p, 0, gas0, &mut regs, &mut mem, &mut host)
    };
    let (st, _, g, _) = run_i();
    assert!(
        st == jam_pvm::exec::Status::Halt,
        "{name} halts on the interpreter"
    );
    let gas = gas0 - g;
    let t = time(1, 3, || {
        black_box(run_i());
    });
    let ri = gas as f64 / t;
    rows.push(Row {
        name: format!("{name}, {instrs} instructions"),
        kind: "ours (proved interpreter)",
        secs: t,
        note: format!(
            "{:.1} ns/instr; {} gas, {:.0} Mgas/s",
            t / instrs as f64 * 1e9,
            gas,
            ri / 1e6
        ),
    });
    (ri, native_pair(name, p, instrs, gas0, gas, rows))
}

#[cfg(target_arch = "aarch64")]
fn native_pair(
    name: &str,
    p: &[u8],
    instrs: u64,
    gas0: u64,
    gas: u64,
    rows: &mut Vec<Row>,
) -> Option<f64> {
    use jam_pvm::mem::Mem;
    use jam_recomp_rt::host_loop::{psi_h_native, Ctx};
    use jam_recomp_rt::native_mem::NativeMem;
    use jam_recomp_rt::psi_m::Runtime;
    let mut rt = jam_recomp_native::NativeRuntime::default();
    let m = jam_recomp_arm64::compile::compile(p);
    let (code, exit) = rt.install(&m.code);
    let pl = jam_recomp_rt::place::place_code(&m, code, exit)
        .expect("place_code accepts the runtime's bases");
    let mut mem = NativeMem::new();
    mem.set_page(DATA_PAGE, jam_pvm::memory::Perm::Write);
    let mut run = |mem: &mut NativeMem| {
        let mut regs = [0u64; 13];
        let mut ctx = Ctx { w: [0; 22] };
        let mut host = jam_pvm::psi_h::CountingHost { calls: 0 };
        psi_h_native(
            p, &pl, &mut rt, &mut ctx, mem, 0, gas0, false, &mut regs, &mut host,
        )
    };
    let (st, _, g, _) = run(&mut mem);
    assert!(
        st == jam_pvm::exec::Status::Halt,
        "{name} halts on the recompiler"
    );
    assert_eq!(
        gas0 - g,
        gas,
        "{name}: recompiler and interpreter charge the same gas"
    );
    let t = time(1, 5, || {
        black_box(run(&mut mem));
    });
    let r = gas as f64 / t;
    rows.push(Row {
        name: format!("{name}, {instrs} instructions"),
        kind: "ours (recompiler, NativeRuntime; execution only)",
        secs: t,
        note: format!(
            "{:.2} ns/instr; {:.0} Mgas/s",
            t / instrs as f64 * 1e9,
            r / 1e6
        ),
    });
    Some(r)
}

#[cfg(not(target_arch = "aarch64"))]
fn native_pair(name: &str, _: &[u8], _: u64, _: u64, _: u64, rows: &mut Vec<Row>) -> Option<f64> {
    rows.push(Row {
        name: format!("{name}, recompiler"),
        kind: "n/a (ARM64 only)",
        secs: f64::NAN,
        note: String::new(),
    });
    None
}

fn main() {
    let quick = std::env::args().any(|a| a == "--quick");
    let scale = if quick { 0.01 } else { 1.0 };
    let it = |n: f64| ((n * scale).max(1.0)) as u32;
    let mut rows: Vec<Row> = Vec::new();

    // ---- Blake2b-256 ----
    for &(len, iters) in &[(64usize, 200_000.0), (1024, 50_000.0), (1 << 20, 50.0)] {
        let m = vec![0xA5u8; len];
        let s = time(it(iters), 7, || {
            black_box(jam_hash::Blake2b::hash256(black_box(&m)));
        });
        let r = time(it(iters), 7, || {
            black_box(ref_blake2b256(black_box(&m)));
        });
        let mbs = |s: f64| len as f64 / s / 1e6;
        rows.push(Row {
            name: format!("Blake2b-256, {} B", len),
            kind: "ours (proved)",
            secs: s,
            note: format!("{:.0} MB/s", mbs(s)),
        });
        rows.push(Row {
            name: format!("Blake2b-256, {} B", len),
            kind: "reference (blake2 crate)",
            secs: r,
            note: format!("{:.0} MB/s", mbs(r)),
        });
    }

    // ---- Keccak-256, SHA-512: reference only until ours land ----
    for &(len, iters) in &[(64usize, 200_000.0), (1 << 20, 50.0)] {
        let m = vec![0x5Au8; len];
        let k = time(it(iters), 7, || {
            use sha3::Digest;
            black_box(sha3::Keccak256::digest(black_box(&m)));
        });
        let s = time(it(iters), 7, || {
            use sha2::Digest;
            black_box(sha2::Sha512::digest(black_box(&m)));
        });
        rows.push(Row {
            name: format!("Keccak-256, {} B", len),
            kind: "reference (sha3 crate); ours: no impl on main yet",
            secs: k,
            note: format!("{:.0} MB/s", len as f64 / k / 1e6),
        });
        rows.push(Row {
            name: format!("SHA-512, {} B", len),
            kind: "reference (sha2 crate); ours: no impl on main yet",
            secs: s,
            note: format!("{:.0} MB/s", len as f64 / s / 1e6),
        });
    }

    // ---- Ed25519 verify (RFC 8032 test 2) ----
    let key = unhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c");
    let msg = unhex("72");
    let sig = unhex("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00");
    assert!(jam_ed25519::verify::<RefSha512>(&key, &msg, &sig));
    let ed = time(it(200.0), 7, || {
        black_box(jam_ed25519::verify::<RefSha512>(
            black_box(&key),
            &msg,
            &sig,
        ));
    });
    rows.push(Row {
        name: "Ed25519 verify (ZIP-215)".into(),
        kind: "ours (proved curve); SHA-512 = sha2 crate",
        secs: ed,
        note: String::new(),
    });

    // ---- Bandersnatch VRFs: not on main yet ----
    for name in [
        "Thin VRF verify (Bandersnatch)",
        "Ring VRF verify (Bandersnatch)",
    ] {
        rows.push(Row {
            name: name.into(),
            kind: "n/a (not on main yet)",
            secs: f64::NAN,
            note: String::new(),
        });
    }

    // ---- Trie root ----
    let sizes: &[usize] = if quick {
        &[1_000]
    } else {
        &[1_000, 10_000, 100_000]
    };
    for &n in sizes {
        let mut d: Vec<jam_trie::Entry> = (0..n as u64)
            .map(|i| {
                let h = jam_hash::Blake2b::hash256(&i.to_le_bytes());
                let mut k = [0u8; 31];
                k.copy_from_slice(&h[..31]);
                // Values: a mix of short (embedded) and long (hashed) leaves.
                let len = if i % 3 == 0 { 24 } else { 96 };
                (k, vec![(i & 0xFF) as u8; len])
            })
            .collect();
        d.sort_by_key(|a| a.0);
        let t = time(1, if n >= 100_000 { 3 } else { 5 }, || {
            black_box(jam_trie::root::<OurBlake>(black_box(&d)));
        });
        rows.push(Row {
            name: format!("Trie root, {} entries", n),
            kind: "ours (proved)",
            secs: t,
            note: "2/3 values 96 B (hashed), 1/3 24 B (embedded)".into(),
        });
    }

    // ---- PVM: ALU loop, interpreter ----
    let n = it(2_000_000.0);
    let (p, instrs) = alu_loop(n);
    let mut regs = [0u64; 13];
    let mut mem = jam_pvm::memory::Memory::empty();
    let gas0 = u64::MAX / 4;
    let (st, _, g, _) = jam_pvm::exec::psi(&p, 0, gas0, false, &mut regs, &mut mem);
    assert!(st == jam_pvm::exec::Status::Halt, "the ALU loop must halt");
    let gas = gas0 - g;
    let gas_per_s = gas as f64;
    let t = time(1, 5, || {
        let mut regs = [0u64; 13];
        let mut mem = jam_pvm::memory::Memory::empty();
        black_box(jam_pvm::exec::psi(
            black_box(&p),
            0,
            gas0,
            false,
            &mut regs,
            &mut mem,
        ));
    });
    rows.push(Row {
        name: format!("PVM ALU loop, {} instructions", instrs),
        kind: "ours (proved interpreter)",
        secs: t,
        note: format!(
            "{:.1} ns/instr; {} gas, {:.0} Mgas/s",
            t / instrs as f64 * 1e9,
            gas,
            gas as f64 / t / 1e6
        ),
    });
    let gas_rate = gas_per_s / t;
    // ---- PVM: the same loop on the recompiler (ARM64 only) ----
    let rec_rate = recompiler_rows(&p, gas0, gas, instrs, &mut rows);

    // ---- PVM: memory-heavy and host-call-heavy loops (bracketing the ALU best case) ----
    let nm = it(1_000_000.0);
    let (pm, im) = loop_blob(
        nm,
        &[&[51, 7, 0x00, 0x00, 0x02]], // load_imm φ7 ← 0x20000 (the RW page)
        &[
            &[123, 3 | (7 << 4), 0],  // store_ind_u64 [φ7 + 0] ← φ3
            &[130, 5 | (7 << 4), 8],  // load_ind_u64 φ5 ← [φ7 + 8]
            &[200, 3 | (5 << 4), 3],  // add_64 φ3 ← φ3 + φ5
            &[120, 3 | (7 << 4), 16], // store_ind_u8 [φ7 + 16] ← φ3
        ],
    );
    let (_, mem_rate) = pair_rows(
        "PVM memory loop (2 stores, 1 load per 6 instr)",
        &pm,
        im,
        &mut rows,
    );
    let nh = it(100_000.0);
    let (ph, ih) = loop_blob(nh, &[], &[&[10, 0], &[200, 3 | (4 << 4), 3]]); // ecalli 0; add_64
    let (_, host_rate) = pair_rows(
        "PVM host-call loop (1 ecalli per 4 instr)",
        &ph,
        ih,
        &mut rows,
    );

    // ---- table ----
    println!("| Operation | Implementation | Time | % of 6 s slot | Notes |");
    println!("|---|---|---|---|---|");
    for r in &rows {
        if r.secs.is_nan() {
            println!("| {} | {} | — | — | {} |", r.name, r.kind, r.note);
        } else {
            println!(
                "| {} | {} | {} | {:.3e}% | {} |",
                r.name,
                r.kind,
                fmt_time(r.secs),
                r.secs / SLOT_S * 100.0,
                r.note
            );
        }
    }

    // ---- per-block estimate (full size: V = 1023, C = 341) ----
    // Assurances: up to V Ed25519 signatures. Guarantees: up to C reports, each with up to 3
    // guarantor signatures. Tickets: up to K = 16 ring VRF proofs. Seal and entropy: 2 thin
    // (IETF) VRF verifies.
    let ed_n = 1023.0 + 3.0 * 341.0;
    println!();
    println!("Per-block crypto estimate (full size, worst case):");
    println!("| Item | Count | Unit time | Total | % of 6 s slot |");
    println!("|---|---|---|---|---|");
    println!(
        "| Ed25519 verify (assurances V = 1023 + guarantees 3 × C = 1023) | {} | {} | {} | {:.2}% |",
        ed_n,
        fmt_time(ed),
        fmt_time(ed * ed_n),
        ed * ed_n / SLOT_S * 100.0
    );
    println!("| Ring VRF verify (tickets, K = 16) | 16 | — | — | n/a (not on main) |");
    println!("| Thin VRF verify (seal + entropy) | 2 | — | — | n/a (not on main) |");
    // Accumulation: up to G_T = 16.45 × 10^9 gas per block (GP v0.8.1 `Cblockaccgas`, "3.5 s on
    // the reference hardware at 4.7 GHz", i.e. 4.7 Ggas/s), at this loop's rate.
    let gt = 16.45e9;
    for (label, r) in [("memory loop", mem_rate), ("host-call loop", host_rate)] {
        if let Some(r) = r {
            println!(
                "| Accumulation PVM at G_T = 16.45e9 gas, recompiler at the {label} rate ({:.0} Mgas/s) | 1 | — | {} | {:.0}% |",
                r / 1e6,
                fmt_time(gt / r),
                gt / r / SLOT_S * 100.0
            );
        }
    }
    if let Some(r) = rec_rate {
        println!(
            "| Accumulation PVM at G_T = 16.45e9 gas, recompiler (ALU-loop rate {:.0} Mgas/s; GP reference 4700 Mgas/s) | 1 | — | {} | {:.0}% |",
            r / 1e6,
            fmt_time(gt / r),
            gt / r / SLOT_S * 100.0
        );
    }
    println!(
        "| Accumulation PVM at G_T = 16.45e9 gas, interpreter (ALU-loop rate {:.0} Mgas/s; GP reference 4700 Mgas/s) | 1 | — | {} | {:.0}% |",
        gas_rate / 1e6,
        fmt_time(gt / gas_rate),
        gt / gas_rate / SLOT_S * 100.0
    );
}
