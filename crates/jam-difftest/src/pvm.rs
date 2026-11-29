//! Differential cases for `jam-pvm` (checked by `lean/DiffTest.lean`).
//!
//! Lines: `sext n x out`, `zeta code i off out`, `mask_ext mask i off out`, `skip mask i out`,
//! `read_le code i off n out`, `imm_at code i off n out`. `code` is hex (`-` for empty), `mask` a
//! string of `0`/`1` (`-` for empty), booleans `0`/`1`. `offset_at code i off n out` and
//! `decode code mask i out`, where a decoded instruction is `-` for none, else its opcode then its
//! operands in order, comma-separated. `alu op a b d out` for the functions of `jam_pvm::alu`. `ctl code mask jt i b c a out` for
//! `jam_pvm::control`, `jt` comma-separated (`-` for empty), `out` the comma-separated results.
//! `exec code mask jt i regs out` for `jam_pvm::exec::exec_reg` on the instruction decoded at `i`.
//! `psi blob i gas charged regs pages out` for `jam_pvm::exec::psi`.
//! `psim blob i gas args out` for `jam_pvm::psi_m::psi_m` with the null handler.

use super::{hex, Lcg};
use jam_pvm::alu;
use jam_pvm::control;
use jam_pvm::exec::Status;
use jam_pvm::memory::{Memory, Perm};
use jam_pvm::program::Program;
use jam_pvm::decode;
use jam_pvm::instr::{self, Instr};
use std::io::{self, Write};

fn bits(mask: &[bool]) -> String {
    if mask.is_empty() {
        return "-".to_string();
    }
    mask.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn random_program(rng: &mut Lcg) -> (Vec<u8>, Vec<bool>) {
    let len = (rng.next() % 48) as usize;
    let code: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
    // Sparse masks too, so skip reaches its cap of 24.
    let density = rng.next() % 8;
    let mlen = if rng.next() % 4 == 0 { (rng.next() % 48) as usize } else { len };
    let mask: Vec<bool> = (0..mlen).map(|_| rng.next() % 8 < density).collect();
    (code, mask)
}

/// An index: mostly near the program, sometimes huge (to exercise the overflow-free reads).
fn index(rng: &mut Lcg, len: usize) -> usize {
    match rng.next() % 16 {
        0 => usize::MAX - (rng.next() % 4) as usize,
        1 => rng.next() as usize,
        _ => (rng.next() % (len as u64 + 30)) as usize,
    }
}

/// A program for the control-flow cases: mostly valid opcodes, often terminators, a dense mask and
/// a jump table pointing near the program.
fn control_program(rng: &mut Lcg) -> (Vec<u8>, Vec<bool>, Vec<u32>) {
    const OPS: [u8; 12] = [0, 1, 40, 50, 80, 90, 100, 170, 180, 190, 255, 3];
    let len = 1 + (rng.next() % 40) as usize;
    let code: Vec<u8> = (0..len)
        .map(|_| {
            if rng.next() % 2 == 0 {
                OPS[(rng.next() % 12) as usize]
            } else {
                rng.next() as u8
            }
        })
        .collect();
    let density = 5 + rng.next() % 4;
    let mlen = if rng.next() % 8 == 0 { (rng.next() % 48) as usize } else { len };
    let mask: Vec<bool> = (0..mlen).map(|_| rng.next() % 8 < density).collect();
    let jt: Vec<u32> = (0..rng.next() % 6)
        .map(|_| {
            if rng.next() % 8 == 0 {
                u32::MAX
            } else {
                (rng.next() % (len as u64 + 3)) as u32
            }
        })
        .collect();
    (code, mask, jt)
}

/// Addresses read back after Ψ: around the edges of pages 31–33, and one below $2^{16}$.
const PROBES: [u32; 6] = [0xFFFF, 0x1FFFF, 0x20000, 0x20001, 0x21000, 0x21FFF];

/// One instruction for the Ψ cases, as octets (the first is the opcode).
fn psi_instr(rng: &mut Lcg) -> Vec<u8> {
    let r = (rng.next() % 13) as u8;
    let probe = PROBES[(rng.next() % PROBES.len() as u64) as usize].to_le_bytes();
    match rng.next() % 15 {
        0 => vec![0],                            // trap
        1 => vec![1],                            // fallthrough
        2 => vec![10, (rng.next() % 4) as u8],   // ecalli
        3 => vec![51, r, rng.next() as u8],      // load_imm, one octet
        4 => vec![51, r, probe[0], probe[1], probe[2], 0], // load_imm of a probe address
        5 => vec![51, r, 0, 0, 0xFF, 0xFF],      // load_imm 2^32 − 2^16 (sign-extended)
        6 => vec![50, r],                        // jump_ind φ_r: the halt address, or a jump-table entry
        7 => vec![200, (rng.next() % 13 * 16) as u8 | r, (rng.next() % 13) as u8], // add_64
        8 => vec![40, (rng.next() % 16) as u8 ^ 0xF8], // jump by −8…7
        9 => vec![81, 0x10 | r, (rng.next() % 4) as u8, (rng.next() % 16) as u8 ^ 0xF8], // branch_eq_imm
        10 => vec![59, r, probe[0], probe[1], probe[2]], // store_u8 at a probe
        11 => vec![52, r, probe[0], probe[1], probe[2]], // load_u8 at a probe
        12 => vec![120, r, probe[0], probe[1], probe[2]], // store_ind_u8 φ_r + probe
        13 => vec![2],                                   // unlikely
        // load_imm φ_r ← 2^32 − 2^16, then jump_ind φ_r: ∎.
        _ => vec![51, r, 0, 0, 0xFF, 0xFF, 50, r],
    }
}

/// A blob for the Ψ cases: 1–15 template instructions, a jump table into them, and sometimes a
/// corrupted octet or a truncation.
fn psi_blob(rng: &mut Lcg) -> Vec<u8> {
    let mut code = Vec::new();
    let mut mask = Vec::new();
    let mut starts = Vec::new();
    for _ in 0..1 + rng.next() % 15 {
        let ins = psi_instr(rng);
        starts.push(code.len() as u32);
        let second = if ins.len() == 8 && ins[6] == 50 { 6 } else { usize::MAX };
        for (k, b) in ins.iter().enumerate() {
            code.push(*b);
            mask.push(k == 0 || k == second);
        }
    }
    let jt: Vec<u32> = (0..rng.next() % 4)
        .map(|_| {
            if rng.next() % 4 == 0 {
                (rng.next() % (code.len() as u64 + 2)) as u32
            } else {
                starts[(rng.next() % starts.len() as u64) as usize]
            }
        })
        .collect();
    let z = 1 + (rng.next() % 2) as usize;
    let mut p = Vec::new();
    jam_pvm::blob::encode_nat(jt.len() as u64, &mut p);
    p.push(z as u8);
    jam_pvm::blob::encode_nat(code.len() as u64, &mut p);
    for &e in &jt {
        jam_pvm::blob::encode_fixed(z, e as u64 % (1 << (8 * z)), &mut p);
    }
    p.extend_from_slice(&code);
    let mut packed = vec![0u8; (mask.len() + 7) / 8];
    for (k, &m) in mask.iter().enumerate() {
        if m {
            packed[k / 8] |= 1 << (k % 8);
        }
    }
    p.extend_from_slice(&packed);
    match rng.next() % 16 {
        0 => {
            let k = (rng.next() % p.len() as u64) as usize;
            p[k] ^= 1 << (rng.next() % 8);
        }
        1 => {
            let k = (rng.next() % p.len() as u64) as usize;
            p.truncate(k);
        }
        _ => {}
    }
    p
}

/// A jump result as `<status letter>:<pc>`.
fn jump((s, pc): (Status, usize)) -> String {
    let l = match s {
        Status::Cont => "C",
        Status::Halt => "H",
        Status::Panic => "P",
        _ => "?",
    };
    format!("{l}:{pc}")
}

fn render(r: Option<Instr>) -> String {
    let Some(ins) = r else { return "-".to_string() };
    let f: Vec<String> = match ins {
        Instr::NoArgs(o) => vec![(o as u8).to_string()],
        Instr::OneImm(o, x) => vec![(o as u8).to_string(), x.to_string()],
        Instr::RegExtImm(o, a, x) => vec![(o as u8).to_string(), a.index().to_string(), x.to_string()],
        Instr::TwoImm(o, x, y) => vec![(o as u8).to_string(), x.to_string(), y.to_string()],
        Instr::OneOffset(o, x) => vec![(o as u8).to_string(), x.to_string()],
        Instr::RegImm(o, a, x) => vec![(o as u8).to_string(), a.index().to_string(), x.to_string()],
        Instr::RegTwoImm(o, a, x, y) => {
            vec![(o as u8).to_string(), a.index().to_string(), x.to_string(), y.to_string()]
        }
        Instr::RegImmOffset(o, a, x, y) => {
            vec![(o as u8).to_string(), a.index().to_string(), x.to_string(), y.to_string()]
        }
        Instr::TwoReg(o, d, a) => vec![(o as u8).to_string(), d.index().to_string(), a.index().to_string()],
        Instr::TwoRegImm(o, a, b, x) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), x.to_string()]
        }
        Instr::TwoRegOffset(o, a, b, x) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), x.to_string()]
        }
        Instr::TwoRegTwoImm(o, a, b, x, y) => vec![
            (o as u8).to_string(),
            a.index().to_string(),
            b.index().to_string(),
            x.to_string(),
            y.to_string(),
        ],
        Instr::ThreeReg(o, a, b, d) => {
            vec![(o as u8).to_string(), a.index().to_string(), b.index().to_string(), d.index().to_string()]
        }
    };
    f.join(",")
}

/// The register-arithmetic functions of `jam_pvm::alu` by name.
const ALU: [&str; 41] = ["add_64", "sub_64", "mul_64", "div_u_64", "div_s_64", "rem_u_64", "rem_s_64", "shlo_l_64", "shlo_r_64", "shar_r_64", "and", "xor", "or", "and_inv", "or_inv", "xnor", "mul_upper_s_s", "mul_upper_u_u", "mul_upper_s_u", "set_lt_u", "set_lt_s", "rot_l_64", "rot_r_64", "max", "max_u", "min", "min_u", "cmov_iz", "cmov_nz", "add_32", "sub_32", "mul_32", "div_u_32", "div_s_32", "rem_u_32", "rem_s_32", "shlo_l_32", "shlo_r_32", "shar_r_32", "rot_l_32", "rot_r_32"];

fn alu_apply(op: &str, a: u64, b: u64, d: u64) -> u64 {
    match op {
        "add_64" => alu::add_64(a, b),
        "sub_64" => alu::sub_64(a, b),
        "mul_64" => alu::mul_64(a, b),
        "div_u_64" => alu::div_u_64(a, b),
        "div_s_64" => alu::div_s_64(a, b),
        "rem_u_64" => alu::rem_u_64(a, b),
        "rem_s_64" => alu::rem_s_64(a, b),
        "shlo_l_64" => alu::shlo_l_64(a, b),
        "shlo_r_64" => alu::shlo_r_64(a, b),
        "shar_r_64" => alu::shar_r_64(a, b),
        "and" => alu::and(a, b),
        "xor" => alu::xor(a, b),
        "or" => alu::or(a, b),
        "and_inv" => alu::and_inv(a, b),
        "or_inv" => alu::or_inv(a, b),
        "xnor" => alu::xnor(a, b),
        "mul_upper_s_s" => alu::mul_upper_s_s(a, b),
        "mul_upper_u_u" => alu::mul_upper_u_u(a, b),
        "mul_upper_s_u" => alu::mul_upper_s_u(a, b),
        "set_lt_u" => alu::set_lt_u(a, b),
        "set_lt_s" => alu::set_lt_s(a, b),
        "rot_l_64" => alu::rot_l_64(a, b),
        "rot_r_64" => alu::rot_r_64(a, b),
        "max" => alu::max(a, b),
        "max_u" => alu::max_u(a, b),
        "min" => alu::min(a, b),
        "min_u" => alu::min_u(a, b),
        "cmov_iz" => alu::cmov_iz(a, b, d),
        "cmov_nz" => alu::cmov_nz(a, b, d),
        "add_32" => alu::add_32(a, b),
        "sub_32" => alu::sub_32(a, b),
        "mul_32" => alu::mul_32(a, b),
        "div_u_32" => alu::div_u_32(a, b),
        "div_s_32" => alu::div_s_32(a, b),
        "rem_u_32" => alu::rem_u_32(a, b),
        "rem_s_32" => alu::rem_s_32(a, b),
        "shlo_l_32" => alu::shlo_l_32(a, b),
        "shlo_r_32" => alu::shlo_r_32(a, b),
        "shar_r_32" => alu::shar_r_32(a, b),
        "rot_l_32" => alu::rot_l_32(a, b),
        "rot_r_32" => alu::rot_r_32(a, b),
        _ => unreachable!(),
    }
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let mut xs = vec![0u64, 1, u64::MAX];
    for k in 1..64 {
        xs.extend([(1u64 << k) - 1, 1u64 << k, (1u64 << k) + 1]);
    }
    for sn in 0..=9usize {
        for &x in &xs {
            writeln!(w, "sext {sn} {x} {}", jam_pvm::operands::sext(sn, x))?;
        }
    }
    for _ in 0..n {
        let sn = (rng.next() % 10) as usize;
        let x = rng.spread();
        writeln!(w, "sext {sn} {x} {}", jam_pvm::operands::sext(sn, x))?;

        let (code, mask) = random_program(rng);
        let (c, k) = (hex(&code), bits(&mask));
        let i = index(rng, code.len());
        let off = (rng.next() % 16) as usize;
        writeln!(w, "zeta {c} {i} {off} {}", jam_pvm::operands::zeta(&code, i, off))?;
        let b = jam_pvm::operands::mask_ext(&mask, i, off) as u8;
        writeln!(w, "mask_ext {k} {i} {off} {b}")?;
        writeln!(w, "skip {k} {i} {}", jam_pvm::operands::skip(&mask, i))?;
        let ln = (rng.next() % 9) as usize;
        writeln!(w, "read_le {c} {i} {off} {ln} {}", jam_pvm::operands::read_le(&code, i, off, ln))?;
        writeln!(w, "imm_at {c} {i} {off} {ln} {}", jam_pvm::operands::imm_at(&code, i, off, ln))?;
        let on = (rng.next() % 5) as usize;
        writeln!(w, "offset_at {c} {i} {off} {on} {}", decode::offset_at(&code, i, off, on))?;
        writeln!(w, "decode {c} {k} {i} {}", render(decode::decode(&code, &mask, i)))?;
    }
    // Register arithmetic: `alu <op> a b d out`, on boundary values and random operands.
    let edge = [0u64, 1, 2, 63, 64, 65, 1 << 31, 1 << 32, 1 << 63, (1 << 63) - 1, u64::MAX];
    for op in ALU {
        for &a in &edge {
            for &b in &edge {
                writeln!(w, "alu {op} {a} {b} 7 {}", alu_apply(op, a, b, 7))?;
            }
        }
        for _ in 0..(n / 20).max(10) {
            let (a, b, d) = (rng.spread(), rng.spread(), rng.next());
            writeln!(w, "alu {op} {a} {b} {d} {}", alu_apply(op, a, b, d))?;
        }
    }
    // Two registers: `alu2 <opcode> a out`, every opcode 100..110, on single bits, masks and random values.
    for op in 100..=110u8 {
        let o = instr::two_reg_op_of(op).expect("two-register opcode");
        for k in 0..64 {
            for a in [1u64 << k, (1u64 << k) - 1, !(1u64 << k)] {
                writeln!(w, "alu2 {op} {a} {}", alu::two_reg_alu(o, a))?;
            }
        }
        for _ in 0..(n / 100).max(10) {
            let a = rng.spread();
            writeln!(w, "alu2 {op} {a} {}", alu::two_reg_alu(o, a))?;
        }
    }
    // Two registers and one immediate: `alu2i <opcode> a b x out` (`-` for None), every opcode 120..161.
    for op in 120..=161u8 {
        let o = instr::two_reg_imm_op_of(op).expect("two-register-immediate opcode");
        for _ in 0..(n / 100).max(10) {
            let (a, b, x) = (rng.next(), rng.spread(), rng.spread());
            let out = alu::two_reg_imm_alu(o, a, b, x).map_or("-".to_string(), |v| v.to_string());
            writeln!(w, "alu2i {op} {a} {b} {x} {out}")?;
        }
    }
    // The dispatcher: `alu3 <opcode> a b d out` for every three-register opcode.
    for op in 190..=230u8 {
        let o = instr::three_reg_op_of(op).expect("three-register opcode");
        for _ in 0..(n / 100).max(10) {
            let (a, b, d) = (rng.spread(), rng.spread(), rng.next());
            writeln!(w, "alu3 {op} {a} {b} {d} {}", alu::three_reg_alu(o, a, b, d))?;
        }
    }
    // T: `term <op> <0|1>` for every octet.
    for op in 0..=255u8 {
        writeln!(w, "term {op} {}", jam_pvm::terminator::is_terminator(op) as u8)?;
    }
    // Every opcode octet at index 0, with random operands and skip.
    for op in 0..=255u8 {
        for _ in 0..(n / 200).max(4) {
            let (mut code, mask) = random_program(rng);
            if code.is_empty() {
                code.push(0);
            }
            code[0] = op;
            let (c, k) = (hex(&code), bits(&mask));
            writeln!(w, "decode {c} {k} 0 {}", render(decode::decode(&code, &mask, 0)))?;
        }
    }
    // Control flow: `ctl code mask jt i b c a out` on small programs dense in terminators.
    for _ in 0..(n / 4).max(50) {
        let (code, mask, jt) = control_program(rng);
        let p = Program { code: &code, mask: &mask, jump_table: &jt };
        let (c, k) = (hex(&code), bits(&mask));
        let j = if jt.is_empty() {
            "-".to_string()
        } else {
            jt.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
        };
        for _ in 0..4 {
            let i = (rng.next() % (code.len() as u64 + 4)) as usize;
            let b: i128 = match rng.next() % 8 {
                0 => -((rng.next() % 4) as i128) - 1,
                1 => usize::MAX as i128 + 1 + (rng.next() % 2) as i128,
                _ => (rng.next() % (code.len() as u64 + 4)) as i128,
            };
            let cnd = rng.next() % 2 == 0;
            let a: u64 = match rng.next() % 8 {
                0 => (1 << 32) - (1 << 16),
                1 => 0,
                2 => rng.next() % (2 * jt.len() as u64 + 6),
                3 => rng.next(),
                _ => 2 * (rng.next() % (jt.len() as u64 + 2)),
            };
            let out = [
                (control::is_instr_start(p, i) as u8).to_string(),
                (control::follows_terminator(p, i) as u8).to_string(),
                (control::is_block_start(p, i) as u8).to_string(),
                (control::is_block_start_int(p, b) as u8).to_string(),
                control::block_start_of(p, i).to_string(),
                control::next(p, i).to_string(),
                jump(control::sjump(p, i, b)),
                jump(control::branch(p, i, b, cnd)),
                jump(control::djump(p, i, a)),
            ]
            .join(",");
            writeln!(w, "ctl {c} {k} {j} {i} {b} {} {a} {out}", cnd as u8)?;
        }
    }

    // Regular execution of non-memory rows: `exec code mask jt i regs out`, the instruction decoded at
    // `i` from a program dense in valid opcodes, `regs` and `out`'s registers comma-separated.
    for _ in 0..(n / 4).max(50) {
        let (code, mask, jt) = control_program(rng);
        let p = Program { code: &code, mask: &mask, jump_table: &jt };
        let (c, k) = (hex(&code), bits(&mask));
        let j = if jt.is_empty() {
            "-".to_string()
        } else {
            jt.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
        };
        let i = (rng.next() % code.len() as u64) as usize;
        let Some(ins) = decode::decode(&code, &mask, i) else {
            continue;
        };
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = match rng.next() % 4 {
                0 => rng.next() % (2 * jt.len() as u64 + 4),
                1 => rng.next() % (code.len() as u64 + 4),
                _ => rng.spread(),
            };
        }
        let (s, pc, out) = jam_pvm::exec::exec_reg(p, i, ins, regs);
        let st = match s {
            Status::Host(h) => format!("h{h}"),
            s => jump((s, pc)).split(':').next().unwrap().to_string(),
        };
        let join = |r: &[u64; 13]| r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        writeln!(w, "exec {c} {k} {j} {i} {} {st}:{pc}:{}", join(&regs), join(&out))?;
    }

    // Ψ: `psi blob i gas charged regs pages out`, on blobs built from instruction templates that reach
    // every exit (☇ from invalid blobs and jumps, ∎ via the halt address, ħ, ∞ at block boundaries,
    // page faults at page edges), plus corrupted blobs. `pages` is `page:r|w` comma-separated (`-` for
    // none); `out` is `status:pc:gas:charged:regs:probes`, `probes` the octets at PROBES afterwards.
    let psi_count = if crate::full_scale() { (n / 2).max(200) } else { (n * 3 / 40).max(200) };
    for _ in 0..psi_count {
        let p = psi_blob(rng);
        let i = if rng.next() % 8 == 0 { (rng.next() % 40) as usize } else { 0 };
        let gas = match rng.next() % 4 {
            0 => rng.next() % 8,
            1 => rng.next() % 64,
            _ => rng.next() % 4096,
        };
        let charged = rng.next() % 4 == 0;
        let mut regs = [0u64; 13];
        for r in regs.iter_mut() {
            *r = match rng.next() % 4 {
                0 => PROBES[(rng.next() % PROBES.len() as u64) as usize] as u64,
                1 => rng.next() % 16,
                _ => rng.spread(),
            };
        }
        let mut mem = Memory::empty();
        let mut pages = Vec::new();
        for pg in [15u32, 31, 32, 33] {
            match rng.next() % 3 {
                0 => {}
                1 => {
                    mem.set_page(pg * 4096, Perm::Read);
                    pages.push(format!("{pg}:r"));
                }
                _ => {
                    mem.set_page(pg * 4096, Perm::Write);
                    pages.push(format!("{pg}:w"));
                }
            }
        }
        let pages = if pages.is_empty() { "-".to_string() } else { pages.join(",") };
        let join = |r: &[u64; 13]| r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let regs_in = join(&regs);
        let (s, pc, g, ch) = jam_pvm::exec::psi(&p, i, gas, charged, &mut regs, &mut mem);
        let st = match s {
            Status::Cont => "C".to_string(),
            Status::Halt => "H".to_string(),
            Status::Panic => "P".to_string(),
            Status::Oog => "O".to_string(),
            Status::Fault(a) => format!("F{a}"),
            Status::Host(h) => format!("h{h}"),
        };
        let probes: Vec<String> = PROBES.iter().map(|&a| mem.read(a).to_string()).collect();
        writeln!(
            w,
            "psi {} {i} {gas} {} {regs_in} {pages} {st}:{pc}:{g}:{}:{}:{}",
            hex(&p),
            charged as u8,
            ch as u8,
            join(&regs),
            probes.join(",")
        )?;
    }

    // Ψ_M with the null handler: `psim blob i gas args out`, `blob` a standard program blob around
    // a Ψ test blob (random data sections, heap, stack and metadata; sometimes corrupted), `out`
    // `u:O`, `u:P` or `u:K<hex>` (`-` for no octets).
    let psim_count = if crate::full_scale() { (n / 10).max(100) } else { (n / 100).max(100) };
    for _ in 0..psim_count {
        let p = psi_blob(rng);
        let mut b = Vec::new();
        let meta = (rng.next() % 3) as usize;
        jam_pvm::blob::encode_nat(meta as u64, &mut b);
        b.extend((0..meta).map(|_| rng.next() as u8));
        let ro: Vec<u8> = (0..rng.next() % 6).map(|_| rng.next() as u8).collect();
        let rw: Vec<u8> = (0..rng.next() % 6).map(|_| rng.next() as u8).collect();
        jam_pvm::blob::encode_fixed(3, ro.len() as u64, &mut b);
        jam_pvm::blob::encode_fixed(3, rw.len() as u64, &mut b);
        jam_pvm::blob::encode_fixed(2, rng.next() % 3, &mut b);
        jam_pvm::blob::encode_fixed(3, rng.next() % 9000, &mut b);
        b.extend_from_slice(&ro);
        b.extend_from_slice(&rw);
        jam_pvm::blob::encode_fixed(4, p.len() as u64, &mut b);
        b.extend_from_slice(&p);
        if rng.next() % 16 == 0 {
            let k = (rng.next() % b.len() as u64) as usize;
            b[k] ^= 1 << (rng.next() % 8);
        }
        let args: Vec<u8> = (0..rng.next() % 6).map(|_| rng.next() as u8).collect();
        let i = if rng.next() % 8 == 0 { (rng.next() % 40) as usize } else { 0 };
        // Sometimes little gas, so ∞ (out of gas) is reached even at the reduced CI count.
        let gas = if (rng.next() >> 32) % 8 == 0 { (rng.next() >> 32) % 32 } else { rng.next() % 4096 };
        let (u, out) = jam_pvm::psi_m::psi_m(&b, i, gas, &args, &mut jam_pvm::psi_h::NullHost);
        let o = match out {
            jam_pvm::psi_m::InvOutput::Oog => "O".to_string(),
            jam_pvm::psi_m::InvOutput::Panic => "P".to_string(),
            jam_pvm::psi_m::InvOutput::Ok(v) => format!("K{}", hex(&v)),
        };
        writeln!(w, "psim {} {i} {gas} {} {u}:{o}", hex(&b), hex(&args))?;
    }

    Ok(())
}
