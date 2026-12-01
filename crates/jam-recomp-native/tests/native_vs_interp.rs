//! The recompiler on the real `NativeRuntime` against the proved interpreter, over a generated
//! corpus of standard programs (the PVM difftest's instruction templates: traps, ecalli, loads and
//! stores at probe addresses, jumps, branches, halts; with random RO/RW data, stack and arguments).
//! For each program both sides run Ψ_H from the same `Y` initial state, with the same host, and
//! must agree on the status, pc, gas, charged flag, all 13 registers, the page permissions and
//! every readable octet of the standard layout's regions. ARM64 only.
#![cfg(target_arch = "aarch64")]

use jam_pvm::blob::{encode_fixed, encode_nat, standard_init, standard_init_into};
use jam_pvm::mem::Mem;
use jam_pvm::psi_h::{psi_h, CountingHost};
use jam_recomp_arm64::compile::compile;
use jam_recomp_native::NativeRuntime;
use jam_recomp_rt::host_loop::{psi_h_native, Ctx};
use jam_recomp_rt::native_mem::NativeMem;
use jam_recomp_rt::place::place_code;
use jam_recomp_rt::psi_m::Runtime;

/// A 64-bit LCG (Knuth's MMIX constants), as in the difftest.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        z >> 11
    }
}

/// Addresses the loads and stores aim at (3-octet immediates): unmapped low memory, the RO data
/// (0x10000), the RW data / heap (0x20000) and their edges.
const PROBES: [u32; 8] = [
    0x0, 0x7FF8, 0x1_0000, 0x1_0010, 0x1_FFFF, 0x2_0000, 0x2_0FF8, 0x3_0000,
];

fn instr(rng: &mut Lcg) -> Vec<u8> {
    let r = (rng.next() % 13) as u8;
    let p = PROBES[(rng.next() % PROBES.len() as u64) as usize].to_le_bytes();
    match rng.next() % 17 {
        0 => vec![0],                          // trap
        1 => vec![1],                          // fallthrough
        2 => vec![10, (rng.next() % 4) as u8], // ecalli
        3 => vec![51, r, rng.next() as u8],    // load_imm
        4 => vec![51, r, p[0], p[1], p[2], 0], // load_imm probe
        5 => vec![
            200,
            (rng.next() % 13 * 16) as u8 | r,
            (rng.next() % 13) as u8,
        ], // add_64
        6 => vec![
            202,
            (rng.next() % 13 * 16) as u8 | r,
            (rng.next() % 13) as u8,
        ], // mul_64
        7 => vec![40, (rng.next() % 16) as u8 ^ 0xF8], // jump −8…7
        8 => vec![
            81,
            0x10 | r,
            (rng.next() % 4) as u8,
            (rng.next() % 16) as u8 ^ 0xF8,
        ], // branch_eq_imm
        9 => vec![59, r, p[0], p[1], p[2]],    // store_u8
        10 => vec![52, r, p[0], p[1], p[2]],   // load_u8
        11 => vec![120, r, p[0], p[1], p[2]],  // store_ind_u8
        12 => vec![123, r, p[0], p[1], p[2]],  // store_ind_u64
        13 => vec![130, r, p[0], p[1], p[2]],  // load_ind_u64
        14 => vec![2],                         // unlikely
        15 => vec![149, (rng.next() % 13 * 16) as u8 | r, rng.next() as u8], // add_imm_64
        _ => vec![51, r, 0, 0, 0xFF, 0xFF, 50, r], // halt
    }
}

/// A code blob: 1–24 template instructions and a jump table into them.
fn code_blob(rng: &mut Lcg) -> Vec<u8> {
    let (mut code, mut mask, mut starts) = (Vec::new(), Vec::new(), Vec::new());
    for _ in 0..1 + rng.next() % 24 {
        let ins = instr(rng);
        starts.push(code.len() as u64);
        let second = if ins.len() == 8 && ins[6] == 50 {
            6
        } else {
            usize::MAX
        };
        for (k, b) in ins.iter().enumerate() {
            code.push(*b);
            mask.push(k == 0 || k == second);
        }
    }
    let jt: Vec<u64> = (0..rng.next() % 4)
        .map(|_| starts[(rng.next() % starts.len() as u64) as usize])
        .collect();
    let mut p = Vec::new();
    encode_nat(jt.len() as u64, &mut p);
    p.push(2);
    encode_nat(code.len() as u64, &mut p);
    for &e in &jt {
        encode_fixed(2, e, &mut p);
    }
    p.extend_from_slice(&code);
    let mut packed = vec![0u8; mask.len().div_ceil(8)];
    for (k, &m) in mask.iter().enumerate() {
        if m {
            packed[k / 8] |= 1 << (k % 8);
        }
    }
    p.extend_from_slice(&packed);
    p
}

/// Y's standard blob: E(|m|) m E_3(|o|) E_3(|w|) E_2(z) E_3(s) o w E_4(|c|) c.
fn standard_blob(rng: &mut Lcg) -> Vec<u8> {
    let o: Vec<u8> = (0..rng.next() % 40).map(|_| rng.next() as u8).collect();
    let w: Vec<u8> = (0..rng.next() % 40).map(|_| rng.next() as u8).collect();
    let c = code_blob(rng);
    let mut b = Vec::new();
    encode_nat(0, &mut b);
    encode_fixed(3, o.len() as u64, &mut b);
    encode_fixed(3, w.len() as u64, &mut b);
    encode_fixed(2, rng.next() % 3, &mut b);
    encode_fixed(3, rng.next() % 9000, &mut b);
    b.extend_from_slice(&o);
    b.extend_from_slice(&w);
    encode_fixed(4, c.len() as u64, &mut b);
    b.extend_from_slice(&c);
    b
}

/// The pages the standard layout can map with these sizes: the low 1 MiB (RO, RW, heap) and the
/// top 8 MiB (stack, arguments).
fn layout_pages() -> impl Iterator<Item = u32> {
    (0u32..256).chain(0xFF800u32..0x100000)
}

fn compare(seed: u64, b: &[u8], args: &[u8], gas: u64) {
    let (p, mut r1, mut m1) = match standard_init(b, args) {
        Some(t) => t,
        None => return,
    };
    let mut m2 = NativeMem::new();
    let (p2, mut r2) = standard_init_into(b, args, &mut m2).expect("Y agrees on both memories");
    assert_eq!(p, p2);
    assert_eq!(r1, r2);

    let mut h1 = CountingHost { calls: 0 };
    let (s1, pc1, g1, c1) = psi_h(&p, 0, gas, &mut r1, &mut m1, &mut h1);

    let mut rt = NativeRuntime::default();
    let m = compile(&p);
    let (code, exit) = rt.install(&m.code);
    let pl = place_code(&m, code, exit).expect("the runtime's bases pass place_code");
    let mut ctx = Ctx { w: [0; 22] };
    let mut h2 = CountingHost { calls: 0 };
    let (s2, pc2, g2, c2) = psi_h_native(
        &p, &pl, &mut rt, &mut ctx, &mut m2, 0, gas, false, &mut r2, &mut h2,
    );

    let ctxt = format!("seed {seed}, gas {gas}, blob {b:02x?}");
    assert!(s1 == s2, "status: {ctxt}");
    assert_eq!(pc1 as u64, pc2, "pc: {ctxt}");
    assert_eq!(g1, g2, "gas: {ctxt}");
    assert_eq!(c1, c2, "charged flag: {ctxt}");
    assert_eq!(r1, r2, "registers: {ctxt}");
    assert_eq!(h1.calls, h2.calls, "host calls: {ctxt}");
    for k in layout_pages() {
        let a = k << 12;
        assert_eq!(
            m1.readable(a),
            Mem::readable(&m2, a),
            "page {k:#x} readable: {ctxt}"
        );
        assert_eq!(
            m1.writable(a),
            Mem::writable(&m2, a),
            "page {k:#x} writable: {ctxt}"
        );
        if m1.readable(a) {
            for o in 0..4096u32 {
                assert_eq!(
                    m1.read(a + o),
                    Mem::read(&m2, a + o),
                    "octet {:#x}: {ctxt}",
                    a + o
                );
            }
        }
    }
}

#[test]
fn corpus_matches_interpreter() {
    let mut rng = Lcg(0x5EED_0001);
    let n = std::env::var("NATIVE_CORPUS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1000u64);
    for seed in 0..n {
        let b = standard_blob(&mut rng);
        let args: Vec<u8> = (0..rng.next() % 16).map(|_| rng.next() as u8).collect();
        // Plenty of gas, and a small budget that runs out part-way.
        compare(seed, &b, &args, 1 << 30);
        compare(seed, &b, &args, rng.next() % 40);
    }
}
