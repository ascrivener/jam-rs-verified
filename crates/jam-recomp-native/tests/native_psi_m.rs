//! End to end on ARM64: Ψ_M on the recompiler with the real `NativeRuntime` (mmap'd code, the
//! trampoline) gives the same gas and output as the proved interpreter's Ψ_M on the same blobs.
//! The rest of the chain is proved; this test exercises the trusted crate itself. It runs only on
//! aarch64 (the benchmark workflow's runner, or an ARM64 CI job).
#![cfg(target_arch = "aarch64")]

use jam_pvm::psi_h::CountingHost;
use jam_pvm::psi_m::{psi_m, InvOutput};
use jam_recomp_native::NativeRuntime;
use jam_recomp_rt::psi_m::psi_m_native;

/// A PVM code blob: empty jump table, `code`, every offset in `starts` an instruction start.
fn code_blob(code: &[u8], starts: &[usize]) -> Vec<u8> {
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

/// Y's standard blob around `c`: no metadata, no RO/RW data, no stack.
fn standard(c: &[u8]) -> Vec<u8> {
    let mut b = vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    b.extend_from_slice(&(c.len() as u32).to_le_bytes());
    b.extend_from_slice(c);
    b
}

/// `n` iterations of add_64 / xor / mul_64 / add_imm_64 / branch_ne_imm, then halt.
fn alu_loop(n: u32) -> Vec<u8> {
    let b = n.to_le_bytes();
    let mut code = Vec::new();
    let mut starts = Vec::new();
    let mut ins = |code: &mut Vec<u8>, bytes: &[u8]| {
        starts.push(code.len());
        code.extend_from_slice(bytes);
    };
    ins(&mut code, &[51, 2, b[0], b[1], b[2], b[3]]);
    ins(&mut code, &[51, 4, 7]);
    ins(&mut code, &[1]);
    let head = code.len();
    ins(&mut code, &[200, 3 | (4 << 4), 3]);
    ins(&mut code, &[211, 3 | (2 << 4), 5]);
    ins(&mut code, &[202, 5 | (4 << 4), 6]);
    ins(&mut code, &[149, 2 | (2 << 4), 0xFF]);
    let br = code.len();
    ins(&mut code, &[82, 2, (head as i64 - br as i64) as i8 as u8]);
    ins(&mut code, &[51, 1, 0, 0, 0xFF, 0xFF]);
    ins(&mut code, &[50, 1]);
    standard(&code_blob(&code, &starts))
}

fn same(b: &[u8], gas: u64, args: &[u8]) {
    let mut h1 = CountingHost { calls: 0 };
    let (u1, o1) = psi_m(b, 0, gas, args, &mut h1);
    let mut rt = NativeRuntime::default();
    let mut h2 = CountingHost { calls: 0 };
    let (u2, o2) = psi_m_native(&mut rt, b, 0, gas, args, &mut h2);
    assert_eq!(u1, u2, "gas used");
    match (o1, o2) {
        (InvOutput::Ok(a), InvOutput::Ok(b)) => assert_eq!(a, b, "output"),
        (InvOutput::Panic, InvOutput::Panic) | (InvOutput::Oog, InvOutput::Oog) => {}
        _ => panic!("different exit kinds"),
    }
}

#[test]
fn trap_panics_on_both() {
    same(&standard(&code_blob(&[0], &[0])), 100, &[1, 2, 3]);
}

#[test]
fn alu_loop_matches_interpreter() {
    same(&alu_loop(1000), 1 << 40, &[]);
}

#[test]
fn alu_loop_out_of_gas_matches() {
    same(&alu_loop(1000), 500, &[]);
}

#[test]
fn reinstall_replaces_code() {
    // Two Ψ_M runs on one runtime: the second installs over the first.
    let mut rt = NativeRuntime::default();
    let b = alu_loop(10);
    for _ in 0..2 {
        let mut h = CountingHost { calls: 0 };
        let (_, o) = psi_m_native(&mut rt, &b, 0, 1 << 30, &[], &mut h);
        assert!(matches!(o, InvOutput::Ok(_)));
    }
}
