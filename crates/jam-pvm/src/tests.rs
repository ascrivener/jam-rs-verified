use crate::operands::*;

/// Paper formula for $\mathcal{X}_n$ over u128: $x + \lfloor x / 2^{8n-1} \rfloor (2^{64} - 2^{8n})$, with x reduced mod $2^{8n}$.
fn sext_ref(n: usize, x: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let w: u128 = 1u128 << (8 * n.min(16));
    let x = (x as u128) % w;
    let top = x >> (8 * n.min(16) - 1);
    let k = (1u128 << 64).saturating_sub(w);
    (x + top * k) as u64
}

#[test]
fn sext_examples() {
    assert_eq!(sext(0, 0xff), 0);
    assert_eq!(sext(1, 0x7f), 0x7f);
    assert_eq!(sext(1, 0x80), 0xffff_ffff_ffff_ff80);
    assert_eq!(sext(1, 0x1ff), u64::MAX);
    assert_eq!(sext(2, 0x8000), 0xffff_ffff_ffff_8000);
    assert_eq!(sext(4, 0x8000_0000), 0xffff_ffff_8000_0000);
    assert_eq!(sext(4, 0x7fff_ffff), 0x7fff_ffff);
    assert_eq!(sext(8, u64::MAX), u64::MAX);
    assert_eq!(sext(9, 0x1234), 0x1234);
}

#[test]
fn sext_matches_reference() {
    let mut x: u64 = 7;
    for _ in 0..20_000 {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        for n in 0..=10 {
            assert_eq!(sext(n, x), sext_ref(n, x), "n={n} x={x:#x}");
        }
    }
}

#[test]
fn zeta_and_mask_padding() {
    let c = [1u8, 2, 3];
    assert_eq!(zeta(&c, 0, 0), 1);
    assert_eq!(zeta(&c, 1, 1), 3);
    assert_eq!(zeta(&c, 1, 2), 0);
    assert_eq!(zeta(&c, usize::MAX, usize::MAX), 0);
    let k = [true, false];
    assert!(mask_ext(&k, 0, 0));
    assert!(!mask_ext(&k, 0, 1));
    assert!(mask_ext(&k, 1, 1));
    assert!(mask_ext(&k, usize::MAX, 5));
}

#[test]
fn skip_examples() {
    let k = [true, false, false, true, true];
    assert_eq!(skip(&k, 0), 2);
    assert_eq!(skip(&k, 3), 0);
    assert_eq!(skip(&k, 4), 0); // past the end the mask reads 1
    let k = [false; 40];
    assert_eq!(skip(&k, 0), 24);
    assert_eq!(skip(&k, 20), 19);
}

#[test]
fn read_le_and_imm() {
    let c = [0xaa, 0x01, 0x02, 0x83];
    assert_eq!(read_le(&c, 0, 1, 3), 0x83_0201);
    assert_eq!(read_le(&c, 0, 1, 0), 0);
    assert_eq!(read_le(&c, 2, 1, 4), 0x83); // zero padding
    assert_eq!(imm_at(&c, 0, 1, 3), 0xffff_ffff_ff83_0201);
    assert_eq!(imm_at(&c, 0, 1, 2), 0x0201);
    let c = [0xffu8; 8];
    assert_eq!(read_le(&c, 0, 0, 8), u64::MAX);
}

mod decode {
    use crate::decode::*;
    use crate::instr::*;

    fn dec(code: &[u8], mask: &[bool], i: usize) -> Option<Instr> {
        decode(code, mask, i)
    }

    #[test]
    fn three_reg() {
        // add_32 r_A = 1, r_B = 2, r_D = 3
        let r = dec(&[190, 0x21, 0x03], &[true, false, false], 0);
        assert!(
            r == Some(Instr::ThreeReg(
                ThreeRegOp::Add32,
                Reg::R1,
                Reg::R2,
                Reg::R3
            ))
        );
    }

    #[test]
    fn register_indices_cap_at_12() {
        let r = dec(&[100, 0xff], &[true, false], 0);
        assert!(r == Some(Instr::TwoReg(TwoRegOp::MoveReg, Reg::R12, Reg::R12)));
    }

    #[test]
    fn immediates_are_sign_extended() {
        // load_imm r_A = 5, ℓ = 2, l_X = 1, ν_X = X_1(0xff)
        let r = dec(&[51, 0x05, 0xff], &[true, false, false], 0);
        assert!(r == Some(Instr::RegImm(RegImmOp::LoadImm, Reg::R5, u64::MAX)));
        // load_imm_64 reads 8 octets without sign extension
        let r = dec(&[20, 0x0c, 1, 2, 3, 4, 5, 6, 7, 0x88], &[true; 1], 0);
        assert!(
            r == Some(Instr::RegExtImm(
                RegExtImmOp::LoadImm64,
                Reg::R12,
                0x8807_0605_0403_0201
            ))
        );
    }

    #[test]
    fn two_immediates() {
        // store_imm_u8: ℓ = 3, l_X = 1, l_Y = min(4, 3 - 1 - 1) = 1
        let r = dec(&[30, 0x01, 0x10, 0x20], &[true, false, false, false], 0);
        assert!(r == Some(Instr::TwoImm(TwoImmOp::StoreImmU8, 0x10, 0x20)));
    }

    #[test]
    fn offsets_are_relative_and_signed() {
        // jump at ı = 2 with offset Z_1(0xfe) = -2
        let r = dec(&[1, 1, 40, 0xfe], &[true, true, true, false], 2);
        assert!(r == Some(Instr::OneOffset(OneOffsetOp::Jump, 0)));
        let r = dec(&[40, 0x10], &[true, false], 0);
        assert!(r == Some(Instr::OneOffset(OneOffsetOp::Jump, 16)));
    }

    #[test]
    fn invalid_opcodes() {
        for op in [3u8, 9, 11, 255] {
            assert!(dec(&[op, 0, 0], &[true, false, false], 0).is_none());
        }
        // Past the end, ζ reads 0 = trap.
        assert!(dec(&[], &[], 5) == Some(Instr::NoArgs(NoArgsOp::Trap)));
    }

    #[test]
    fn every_valid_opcode_decodes() {
        let mut n = 0;
        for op in 0..=255u8 {
            if format_of(op).is_some() {
                assert!(dec(&[op, 0, 0, 0], &[true, false, false, false], 0).is_some());
                n += 1;
            }
        }
        assert_eq!(n, 139);
    }
}

mod alu64 {
    use crate::alu::*;

    // Reference formulas from GP §A.5.13, over i128/u128 as the paper's ℤ and ℕ.
    fn z(a: u64) -> i128 {
        if a < 1 << 63 {
            a as i128
        } else {
            a as i128 - (1i128 << 64)
        }
    }
    fn zi(x: i128) -> u64 {
        x.rem_euclid(1i128 << 64) as u64
    }
    fn fdiv64(x: i128) -> i128 {
        x.div_euclid(1i128 << 64) // 2^64 > 0, so Euclidean = floor
    }
    fn smod(a: i128, b: i128) -> i128 {
        if b == 0 {
            a
        } else {
            a.signum() * (a.abs() % b.abs())
        }
    }

    fn check(a: u64, b: u64, d: u64) {
        let (au, bu) = (a as u128, b as u128);
        let m = 1u128 << 64;
        assert_eq!(add_64(a, b) as u128, (au + bu) % m);
        assert_eq!(sub_64(a, b) as u128, (au + m - bu) % m);
        assert_eq!(mul_64(a, b) as u128, (au * bu) % m);
        assert_eq!(div_u_64(a, b), if b == 0 { u64::MAX } else { a / b });
        let ds = if b == 0 {
            u64::MAX
        } else if z(a) == -(1 << 63) && z(b) == -1 {
            a
        } else {
            zi(z(a) / z(b))
        };
        assert_eq!(div_s_64(a, b), ds);
        assert_eq!(rem_u_64(a, b), if b == 0 { a } else { a % b });
        let rs = if z(a) == -(1 << 63) && z(b) == -1 {
            0
        } else {
            zi(smod(z(a), z(b)))
        };
        assert_eq!(rem_s_64(a, b), rs);
        let s = (b % 64) as u32;
        assert_eq!(shlo_l_64(a, b) as u128, (au << s) % m);
        assert_eq!(shlo_r_64(a, b), a >> s);
        assert_eq!(shar_r_64(a, b), zi(z(a) >> s));
        assert_eq!(mul_upper_u_u(a, b) as u128, au * bu / m);
        assert_eq!(mul_upper_s_s(a, b), zi(fdiv64(z(a) * z(b))));
        assert_eq!(mul_upper_s_u(a, b), zi(fdiv64(z(a) * b as i128)));
        assert_eq!(set_lt_u(a, b), (a < b) as u64);
        assert_eq!(set_lt_s(a, b), (z(a) < z(b)) as u64);
        assert_eq!(cmov_iz(a, b, d), if b == 0 { a } else { d });
        assert_eq!(cmov_nz(a, b, d), if b != 0 { a } else { d });
        // Rotations bit by bit: result bit i is bit (i + s) mod 64 (right) / (i - s) mod 64 (left).
        for i in 0..64u32 {
            assert_eq!(rot_r_64(a, b) >> i & 1, a >> ((i + s) % 64) & 1);
            assert_eq!(rot_l_64(a, b) >> i & 1, a >> ((i + 64 - s) % 64) & 1);
        }
        assert_eq!(max(a, b), zi(z(a).max(z(b))));
        assert_eq!(min(a, b), zi(z(a).min(z(b))));
        assert_eq!(max_u(a, b), a.max(b));
        assert_eq!(min_u(a, b), a.min(b));
        assert_eq!(and_inv(a, b), a & !b);
        assert_eq!(or_inv(a, b), a | !b);
        assert_eq!(xnor(a, b), !(a ^ b));
    }

    #[test]
    fn matches_paper_formulas() {
        let edge = [
            0u64,
            1,
            2,
            63,
            64,
            65,
            1 << 63,
            (1 << 63) - 1,
            u64::MAX,
            u64::MAX - 1,
        ];
        for &a in &edge {
            for &b in &edge {
                check(a, b, 0xdead_beef);
            }
        }
        let mut x: u64 = 3;
        for _ in 0..20_000 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let a = x >> (x % 61);
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            check(a, x, a ^ x);
        }
    }
}

/// Tests aimed at the mutants `cargo mutants` found that no test caught (each check alone).
mod mutant_kills {
    use crate::alu::*;
    use crate::decode::*;
    use crate::instr::*;
    use crate::operands::*;

    #[test]
    fn bitwise_ops() {
        let (a, b) = (0b1100u64 | 1 << 63, 0b1010u64 | 1 << 40);
        assert_eq!(and(a, b), 0b1000);
        assert_eq!(or(a, b), 0b1110 | 1 << 63 | 1 << 40);
        assert_eq!(xor(a, b), 0b0110 | 1 << 63 | 1 << 40);
    }

    #[test]
    fn every_register_octet() {
        // reg_idx is min(12, x), and Reg::index reads it back, for every octet.
        for x in 0..=255u8 {
            assert_eq!(reg_idx(x).index(), (x as usize).min(12), "x = {x}");
        }
        // Each register has a distinct index.
        let mut seen = [false; 13];
        for x in 0..13u8 {
            let k = reg_idx(x).index();
            assert!(!seen[k]);
            seen[k] = true;
        }
    }

    #[test]
    fn sub_sat_and_min4() {
        for a in 0..10usize {
            for b in 0..10usize {
                assert_eq!(sub_sat(a, b), a.saturating_sub(b));
            }
            assert_eq!(min4(a), a.min(4));
        }
    }

    #[test]
    fn reads_at_the_end_of_the_data() {
        // The last octet is read; the next one is padding (0 for ζ, 1 for the bitmask).
        let c = [7u8, 8, 9];
        assert_eq!(zeta(&c, 0, 2), 9);
        assert_eq!(zeta(&c, 0, 3), 0);
        assert_eq!(zeta(&c, 1, 2), 0);
        let k = [false, false, false];
        assert!(!mask_ext(&k, 0, 2));
        assert!(mask_ext(&k, 0, 3));
        assert!(mask_ext(&k, 2, 1));
    }

    /// The paper's $\imath + \mathcal{Z}_n(\dots)$ over i128.
    fn offset_ref(code: &[u8], i: usize, off: usize, n: usize) -> i128 {
        let mut a: i128 = 0;
        for k in (0..n).rev() {
            a = a * 256 + *code.get(i + off + k).unwrap_or(&0) as i128;
        }
        let w = 1i128 << (8 * n);
        let z = if n > 0 && a >= w / 2 { a - w } else { a };
        i as i128 + z
    }

    #[test]
    fn offsets_at_the_sign_boundary() {
        for n in 1..=4usize {
            let half = 1u64 << (8 * n - 1);
            for a in [0, 1, half - 1, half, half + 1, (half << 1) - 1] {
                let mut code = vec![0u8; 1];
                code.extend_from_slice(&a.to_le_bytes()[..n]);
                for i in [0usize, 5, 1000] {
                    let mut c = vec![0u8; i];
                    c.extend_from_slice(&code[1..]);
                    assert_eq!(
                        offset_at(&c, i, 0, n),
                        offset_ref(&c, i, 0, n),
                        "n={n} a={a} i={i}"
                    );
                }
            }
        }
    }

    /// An instruction as (opcode, operands): registers as indices, immediates as u64, offsets as i128.
    fn flat(ins: Instr) -> (u8, Vec<i128>) {
        let r = |x: Reg| x.index() as i128;
        let u = |x: u64| x as i128;
        match ins {
            Instr::NoArgs(o) => (o as u8, vec![]),
            Instr::OneImm(o, x) => (o as u8, vec![u(x)]),
            Instr::RegExtImm(o, a, x) => (o as u8, vec![r(a), u(x)]),
            Instr::TwoImm(o, x, y) => (o as u8, vec![u(x), u(y)]),
            Instr::OneOffset(o, x) => (o as u8, vec![x]),
            Instr::RegImm(o, a, x) => (o as u8, vec![r(a), u(x)]),
            Instr::RegTwoImm(o, a, x, y) => (o as u8, vec![r(a), u(x), u(y)]),
            Instr::RegImmOffset(o, a, x, y) => (o as u8, vec![r(a), u(x), y]),
            Instr::TwoReg(o, d, a) => (o as u8, vec![r(d), r(a)]),
            Instr::TwoRegImm(o, a, b, x) => (o as u8, vec![r(a), r(b), u(x)]),
            Instr::TwoRegOffset(o, a, b, x) => (o as u8, vec![r(a), r(b), x]),
            Instr::TwoRegTwoImm(o, a, b, x, y) => (o as u8, vec![r(a), r(b), u(x), u(y)]),
            Instr::ThreeReg(o, a, b, d) => (o as u8, vec![r(a), r(b), r(d)]),
        }
    }

    /// Decoding from the paper's operand definitions (GP v0.8.1 §A.5), independently of `decode`.
    fn decode_ref(c: &[u8], k: &[bool], i: usize) -> Option<(u8, Vec<i128>)> {
        let z = |j: usize| *c.get(j).unwrap_or(&0) as u128;
        let ext = |j: usize| *k.get(j).unwrap_or(&true);
        let l = (0..24).find(|&j| ext(i + 1 + j)).unwrap_or(24);
        let le = |s: usize, n: usize| (0..n).rev().fold(0u128, |acc, j| acc * 256 + z(s + j));
        let sx = |s: usize, n: usize| -> i128 {
            let v = le(s, n);
            if n > 0 && v >= 1 << (8 * n - 1) {
                (v + (1u128 << 64) - (1u128 << (8 * n))) as i128
            } else {
                v as i128
            }
        };
        let off = |s: usize, n: usize| -> i128 {
            let v = le(s, n) as i128;
            i as i128
                + if n > 0 && v >= 1 << (8 * n - 1) {
                    v - (1i128 << (8 * n))
                } else {
                    v
                }
        };
        let lo = (z(i + 1) % 16).min(12) as i128;
        let hi = (z(i + 1) / 16).min(12) as i128;
        let op = z(i) as u8;
        let sub = |a: usize, b: usize| a.saturating_sub(b);
        let f = format_of(op)?;
        let v = match f {
            ArgFormat::NoArgs => vec![],
            ArgFormat::OneImm => vec![sx(i + 1, l.min(4))],
            ArgFormat::RegExtImm => vec![lo, le(i + 2, 8) as i128],
            ArgFormat::TwoImm => {
                let lx = ((z(i + 1) % 8) as usize).min(4);
                let ly = sub(sub(l, lx), 1).min(4);
                vec![sx(i + 2, lx), sx(i + 2 + lx, ly)]
            }
            ArgFormat::OneOffset => vec![off(i + 1, l.min(4))],
            ArgFormat::RegImm => vec![lo, sx(i + 2, sub(l, 1).min(4))],
            ArgFormat::RegTwoImm | ArgFormat::RegImmOffset => {
                let lx = ((z(i + 1) / 16 % 8) as usize).min(4);
                let ly = sub(sub(l, lx), 1).min(4);
                let y = if f == ArgFormat::RegTwoImm {
                    sx(i + 2 + lx, ly)
                } else {
                    off(i + 2 + lx, ly)
                };
                vec![lo, sx(i + 2, lx), y]
            }
            ArgFormat::TwoReg => vec![lo, hi],
            ArgFormat::TwoRegImm => vec![lo, hi, sx(i + 2, sub(l, 1).min(4))],
            ArgFormat::TwoRegOffset => vec![lo, hi, off(i + 2, sub(l, 1).min(4))],
            ArgFormat::TwoRegTwoImm => {
                let lx = ((z(i + 2) % 8) as usize).min(4);
                let ly = sub(sub(l, lx), 2).min(4);
                vec![lo, hi, sx(i + 3, lx), sx(i + 3 + lx, ly)]
            }
            ArgFormat::ThreeReg => vec![lo, hi, (z(i + 2) % 16).min(12) as i128],
        };
        Some((op, v))
    }

    #[test]
    fn decode_matches_paper_operands() {
        let mut x: u64 = 99;
        let mut next = || {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            x >> 24
        };
        for op in 0..=255u8 {
            for skip_len in 0..=26usize {
                for _ in 0..6 {
                    let len = 1 + skip_len + (next() % 12) as usize;
                    let mut code: Vec<u8> = (0..len).map(|_| next() as u8).collect();
                    code[0] = op;
                    let mut mask = vec![false; len];
                    mask[0] = true;
                    if 1 + skip_len < len {
                        mask[1 + skip_len] = true;
                    }
                    let got = decode(&code, &mask, 0).map(flat);
                    assert_eq!(
                        got,
                        decode_ref(&code, &mask, 0),
                        "op={op} skip={skip_len} code={code:?}"
                    );
                }
            }
        }
    }
}

mod alu32 {
    use crate::alu::*;
    use crate::instr::ThreeRegOp;

    /// $\mathcal{X}_4$ over i128.
    fn x4(v: u128) -> u64 {
        let v = v % (1 << 32);
        if v < 1 << 31 {
            v as u64
        } else {
            (v as i128 - (1i128 << 32)).rem_euclid(1i128 << 64) as u64
        }
    }
    fn z4(a: u64) -> i128 {
        let v = (a % (1 << 32)) as i128;
        if v < 1 << 31 {
            v
        } else {
            v - (1i128 << 32)
        }
    }
    fn zi(x: i128) -> u64 {
        x.rem_euclid(1i128 << 64) as u64
    }
    fn smod(a: i128, b: i128) -> i128 {
        if b == 0 {
            a
        } else {
            a.signum() * (a.abs() % b.abs())
        }
    }

    fn check(a: u64, b: u64) {
        let (au, bu) = ((a as u128) % (1 << 32), (b as u128) % (1 << 32));
        let m = 1u128 << 32;
        assert_eq!(add_32(a, b), x4(au + bu));
        assert_eq!(sub_32(a, b), x4((au + m - bu) % m));
        assert_eq!(mul_32(a, b), x4(au * bu));
        assert_eq!(div_u_32(a, b), if bu == 0 { u64::MAX } else { x4(au / bu) });
        let ds = if z4(b) == 0 {
            u64::MAX
        } else if z4(a) == -(1 << 31) && z4(b) == -1 {
            zi(z4(a))
        } else {
            zi(z4(a) / z4(b))
        };
        assert_eq!(div_s_32(a, b), ds);
        assert_eq!(rem_u_32(a, b), if bu == 0 { x4(au) } else { x4(au % bu) });
        let rs = if z4(a) == -(1 << 31) && z4(b) == -1 {
            0
        } else {
            zi(smod(z4(a), z4(b)))
        };
        assert_eq!(rem_s_32(a, b), rs);
        let s = (b % 32) as u32;
        assert_eq!(shlo_l_32(a, b), x4((au << s) % m));
        assert_eq!(shlo_r_32(a, b), x4(au >> s));
        assert_eq!(shar_r_32(a, b), zi(z4(a) >> s));
        let mut rl = 0u128;
        let mut rr = 0u128;
        for i in 0..32u32 {
            rl |= ((au >> ((i + 32 - s) % 32)) & 1) << i;
            rr |= ((au >> ((i + s) % 32)) & 1) << i;
        }
        assert_eq!(rot_l_32(a, b), x4(rl));
        assert_eq!(rot_r_32(a, b), x4(rr));
        // The dispatcher agrees with the row functions.
        assert_eq!(three_reg_alu(ThreeRegOp::DivS32, a, b, 0), ds);
        assert_eq!(three_reg_alu(ThreeRegOp::Add64, a, b, 0), a.wrapping_add(b));
        assert_eq!(
            three_reg_alu(ThreeRegOp::CmovIz, a, b, 7),
            if b == 0 { a } else { 7 }
        );
    }

    #[test]
    fn matches_paper_formulas() {
        let edge = [
            0u64,
            1,
            31,
            32,
            33,
            1 << 31,
            (1 << 31) - 1,
            1 << 32,
            (1 << 32) - 1,
            u64::MAX,
        ];
        for &a in &edge {
            for &b in &edge {
                check(a, b);
            }
        }
        let mut x: u64 = 11;
        for _ in 0..20_000 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let a = x;
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            check(a, x >> (x % 40));
        }
    }
}

mod alu_imm {
    use crate::alu::*;
    use crate::instr::{two_reg_imm_op_of, TwoRegImmOp};

    fn check(a: u64, b: u64, x: u64) {
        assert_eq!(
            add_imm_32(a, b, x),
            x4((b as u128 + x as u128) % (1 << 32)),
            "add_imm_32"
        );
        assert_eq!(and_imm(a, b, x), b & x, "and_imm");
        assert_eq!(xor_imm(a, b, x), b ^ x, "xor_imm");
        assert_eq!(or_imm(a, b, x), b | x, "or_imm");
        assert_eq!(set_lt_u_imm(a, b, x), (b < x) as u64, "set_lt_u_imm");
        assert_eq!(
            set_lt_s_imm(a, b, x),
            ((b as i64) < (x as i64)) as u64,
            "set_lt_s_imm"
        );
        assert_eq!(
            neg_add_imm_32(a, b, x),
            x4((x as u128 + (1 << 32) - (b as u128 % (1 << 32))) % (1 << 32)),
            "neg_add_imm_32"
        );
        assert_eq!(set_gt_u_imm(a, b, x), (b > x) as u64, "set_gt_u_imm");
        assert_eq!(
            set_gt_s_imm(a, b, x),
            ((b as i64) > (x as i64)) as u64,
            "set_gt_s_imm"
        );
        assert_eq!(
            cmov_iz_imm(a, b, x),
            if b == 0 { x } else { a },
            "cmov_iz_imm"
        );
        assert_eq!(
            cmov_nz_imm(a, b, x),
            if b != 0 { x } else { a },
            "cmov_nz_imm"
        );
        assert_eq!(add_imm_64(a, b, x), b.wrapping_add(x), "add_imm_64");
        assert_eq!(shlo_l_imm_64(a, b, x), b << (x % 64), "shlo_l_imm_64");
        assert_eq!(shlo_r_imm_64(a, b, x), b >> (x % 64), "shlo_r_imm_64");
        assert_eq!(neg_add_imm_64(a, b, x), x.wrapping_sub(b), "neg_add_imm_64");
        assert_eq!(
            shlo_l_imm_alt_64(a, b, x),
            x << (b % 64),
            "shlo_l_imm_alt_64"
        );
        assert_eq!(
            shlo_r_imm_alt_64(a, b, x),
            x >> (b % 64),
            "shlo_r_imm_alt_64"
        );
        assert_eq!(
            rot_r_64_imm(a, b, x),
            b.rotate_right((x % 64) as u32),
            "rot_r_64_imm"
        );
        assert_eq!(
            rot_r_64_imm_alt(a, b, x),
            x.rotate_right((b % 64) as u32),
            "rot_r_64_imm_alt"
        );
        // The dispatcher: Some(row) on the ALU rows, None on the 11 loads and stores.
        for op in 120..=161u8 {
            let o = two_reg_imm_op_of(op).unwrap();
            let r = two_reg_imm_alu(o, a, b, x);
            assert_eq!(r.is_none(), op <= 130, "op={op}");
        }
        assert_eq!(
            two_reg_imm_alu(TwoRegImmOp::CmovIzImm, a, b, x),
            Some(cmov_iz_imm(a, b, x))
        );
    }

    fn x4(v: u128) -> u64 {
        if v < 1 << 31 {
            v as u64
        } else {
            (v as u64) | 0xffff_ffff_0000_0000
        }
    }

    #[test]
    fn matches_paper_formulas() {
        let edge = [0u64, 1, 31, 32, 63, 64, 1 << 31, 1 << 32, 1 << 63, u64::MAX];
        for &a in &edge {
            for &b in &edge {
                for &x in &edge {
                    check(a, b, x);
                }
            }
        }
        let mut s: u64 = 5;
        for _ in 0..5_000 {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let (a, b) = (s, s.rotate_left(17) >> (s % 40));
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            check(a, b, s >> (s % 50));
        }
    }
}

mod alu_two {
    use crate::alu::*;
    use crate::instr::TwoRegOp;

    fn check(a: u64) {
        assert_eq!(move_reg(a), a);
        assert_eq!(count_set_bits_64(a), a.count_ones() as u64);
        assert_eq!(count_set_bits_32(a), (a as u32).count_ones() as u64);
        assert_eq!(leading_zero_bits_64(a), a.leading_zeros() as u64);
        assert_eq!(leading_zero_bits_32(a), (a as u32).leading_zeros() as u64);
        assert_eq!(trailing_zero_bits_64(a), a.trailing_zeros() as u64);
        assert_eq!(trailing_zero_bits_32(a), (a as u32).trailing_zeros() as u64);
        assert_eq!(sign_extend_8(a), a as u8 as i8 as i64 as u64);
        assert_eq!(sign_extend_16(a), a as u16 as i16 as i64 as u64);
        assert_eq!(zero_extend_16(a), a & 0xffff);
        assert_eq!(reverse_bytes(a), a.swap_bytes());
        assert_eq!(two_reg_alu(TwoRegOp::ReverseBytes, a), a.swap_bytes());
        assert_eq!(
            two_reg_alu(TwoRegOp::LeadingZeroBits32, a),
            (a as u32).leading_zeros() as u64
        );
    }

    #[test]
    fn matches_std() {
        for k in 0..64 {
            check(1 << k);
            check((1 << k) - 1);
            check(!(1u64 << k));
        }
        check(0);
        check(u64::MAX);
        let mut s: u64 = 17;
        for _ in 0..20_000 {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            check(s >> (s >> 58)); // shift from the high bits: the low 6 bits cycle with period 64
        }
    }
}

mod terminator {
    use crate::terminator::is_terminator;

    #[test]
    fn exactly_the_paper_set() {
        let t = [
            0u8, 1, 40, 50, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 170, 171, 172, 173, 174,
            175, 180,
        ];
        for op in 0..=255u8 {
            assert_eq!(is_terminator(op), t.contains(&op), "op = {op}");
        }
    }
}

mod control {
    use crate::control::*;
    use crate::exec::Status;
    use crate::instr::format_of;
    use crate::program::Program;

    // 0: fallthrough (T), 1: move_reg (one operand octet at 2), 3: trap (T), 4: fallthrough (T).
    const CODE: [u8; 5] = [1, 100, 0x12, 0, 1];
    const MASK: [bool; 5] = [true, true, false, true, true];

    fn prog(jt: &[u32]) -> Program<'_> {
        Program {
            code: &CODE,
            mask: &MASK,
            jump_table: jt,
        }
    }

    fn is(r: (Status, usize), s: Status, pc: usize) -> bool {
        r.0 == s && r.1 == pc
    }

    #[test]
    fn fixture() {
        assert!(format_of(100).is_some());
        assert!(format_of(255).is_none());
        let p = prog(&[]);
        assert_eq!([0, 1, 3, 4].map(|i| next(p, i)), [1, 3, 4, 5]);
    }

    #[test]
    fn instr_start_each_check() {
        let p = prog(&[]);
        assert!(is_instr_start(p, 1));
        assert!(!is_instr_start(p, 5)); // n ≥ |c| only
        assert!(!is_instr_start(p, 2)); // k_n = 0 only
        let code = [1u8, 255];
        let q = Program {
            code: &code,
            mask: &[true, true],
            jump_table: &[],
        };
        assert!(!is_instr_start(q, 1)); // c_n ∉ U only
        let q = Program {
            code: &CODE,
            mask: &[true],
            jump_table: &[],
        };
        assert!(!is_instr_start(q, 1)); // n beyond k only (reads as 0)
    }

    #[test]
    fn follows_terminator_each_check() {
        let p = prog(&[]);
        assert!(follows_terminator(p, 1));
        assert!(follows_terminator(p, 4));
        assert!(!follows_terminator(p, 0)); // no m ≤ n - 1
        assert!(!follows_terminator(p, 3)); // c_1 ∉ T, k_2 = 0, next(0) ≠ 3
                                            // m < |c| only: the terminator sits past the end of c.
        let q = Program {
            code: &[1],
            mask: &[true, true],
            jump_table: &[],
        };
        assert!(follows_terminator(q, 1));
        assert!(!follows_terminator(q, 2));
        // k_m only.
        let q = Program {
            code: &[1, 1],
            mask: &[false, true],
            jump_table: &[],
        };
        assert!(!follows_terminator(q, 1));
        // next(m) = n only: a 2-octet terminator (jump, one offset octet).
        let q = Program {
            code: &[40, 0, 1],
            mask: &[true, false, true],
            jump_table: &[],
        };
        assert!(!follows_terminator(q, 1));
        assert!(follows_terminator(q, 2));
        // The window is 25 wide: a terminator with the maximal skip, 24, still counts.
        let mut code = vec![0u8; 27];
        code[0] = 40;
        code[25] = 100;
        let mut mask = vec![false; 27];
        mask[0] = true;
        mask[25] = true;
        mask[26] = true;
        let q = Program {
            code: &code,
            mask: &mask,
            jump_table: &[],
        };
        assert_eq!(next(q, 0), 25);
        assert!(follows_terminator(q, 25));
        assert!(!follows_terminator(q, 26));
    }

    #[test]
    fn block_starts() {
        let p = prog(&[]);
        let bs: Vec<usize> = (0..8).filter(|&n| is_block_start(p, n)).collect();
        assert_eq!(bs, [0, 1, 4]);
        // n = 0 needs an instruction start too.
        assert!(!is_block_start(
            Program {
                code: &[255],
                mask: &[true],
                jump_table: &[]
            },
            0
        ));
        assert!(is_block_start_int(p, 4));
        assert!(!is_block_start_int(p, -4)); // negative only
        assert!(!is_block_start_int(p, usize::MAX as i128 + 1)); // beyond usize only
        assert!(!is_block_start_int(p, 3)); // not in ϖ only
        assert_eq!(
            [0, 1, 2, 3, 4, 5, 100].map(|i| block_start_of(p, i)),
            [0, 1, 1, 1, 4, 4, 4]
        );
        // An index far past the code returns at once (regression: the walk used to start
        // at i itself, so this took about 2^64 steps; found by the difftest RNG fix).
        assert_eq!(block_start_of(p, usize::MAX), 4);
        assert_eq!(block_start_of(p, usize::MAX - 1), 4);
    }

    #[test]
    fn sjump_each_path() {
        let p = prog(&[]);
        assert!(is(sjump(p, 3, 4), Status::Cont, 4));
        assert!(is(sjump(p, 3, 3), Status::Panic, 3));
        assert!(is(sjump(p, 3, -1), Status::Panic, 3));
    }

    #[test]
    fn branch_each_path() {
        let p = prog(&[]);
        // From 0, next is 1 ∈ ϖ.
        assert!(is(branch(p, 0, 4, true), Status::Cont, 4));
        assert!(is(branch(p, 0, 4, false), Status::Cont, 1));
        assert!(is(branch(p, 0, 3, false), Status::Panic, 0)); // b ∉ ϖ only
                                                               // From 1, next is 3 ∉ ϖ.
        assert!(is(branch(p, 1, 4, true), Status::Panic, 1)); // next ∉ ϖ only
        assert!(is(branch(p, 1, 4, false), Status::Panic, 1));
    }

    #[test]
    fn djump_each_path() {
        let p = prog(&[4, 3, 1]);
        assert!(is(djump(p, 3, 2), Status::Cont, 4));
        assert!(is(djump(p, 3, 6), Status::Cont, 1));
        assert!(is(djump(p, 3, (1 << 32) - (1 << 16)), Status::Halt, 3)); // halt address only
        assert!(is(djump(p, 3, 0), Status::Panic, 3)); // a = 0 only
        assert!(is(djump(p, 3, 5), Status::Panic, 3)); // a odd only
        assert!(is(djump(p, 3, 8), Status::Panic, 3)); // a > 2|j| only
        assert!(is(djump(p, 3, 4), Status::Panic, 3)); // j_1 = 3 ∉ ϖ only
    }
}

mod exec_reg {
    use crate::exec::{exec_reg, Status};
    use crate::instr::*;
    use crate::program::{Program, Regs};

    // As in `control`: 0 fallthrough, 1 move_reg (+1 operand), 3 trap, 4 fallthrough; ϖ = {0, 1, 4}.
    const CODE: [u8; 5] = [1, 100, 0x12, 0, 1];
    const MASK: [bool; 5] = [true, true, false, true, true];
    const JT: [u32; 2] = [4, 3];

    fn p() -> Program<'static> {
        Program {
            code: &CODE,
            mask: &MASK,
            jump_table: &JT,
        }
    }

    fn regs() -> Regs {
        let mut r = [0u64; 13];
        for (k, v) in r.iter_mut().enumerate() {
            *v = 10 * k as u64;
        }
        r
    }

    fn with(k: usize, v: u64) -> Regs {
        let mut r = regs();
        r[k] = v;
        r
    }

    fn check(r: (Status, usize, Regs), s: Status, pc: usize, regs: Regs) {
        assert!(r.0 == s, "status");
        assert_eq!(r.1, pc);
        assert_eq!(r.2, regs);
    }

    #[test]
    fn no_args_and_imm() {
        check(
            exec_reg(p(), 1, Instr::NoArgs(NoArgsOp::Trap), regs()),
            Status::Panic,
            3,
            regs(),
        );
        check(
            exec_reg(p(), 1, Instr::NoArgs(NoArgsOp::Unlikely), regs()),
            Status::Cont,
            3,
            regs(),
        );
        // fallthrough: next ∈ ϖ continues there, next ∉ ϖ panics at i.
        check(
            exec_reg(p(), 0, Instr::NoArgs(NoArgsOp::Fallthrough), regs()),
            Status::Cont,
            1,
            regs(),
        );
        check(
            exec_reg(p(), 1, Instr::NoArgs(NoArgsOp::Fallthrough), regs()),
            Status::Panic,
            1,
            regs(),
        );
        check(
            exec_reg(p(), 1, Instr::OneImm(OneImmOp::Ecalli, 7), regs()),
            Status::Host(7),
            3,
            regs(),
        );
        let ins = Instr::RegExtImm(RegExtImmOp::LoadImm64, Reg::R5, u64::MAX);
        check(
            exec_reg(p(), 1, ins, regs()),
            Status::Cont,
            3,
            with(5, u64::MAX),
        );
        let ins = Instr::RegImm(RegImmOp::LoadImm, Reg::R12, 9);
        check(exec_reg(p(), 1, ins, regs()), Status::Cont, 3, with(12, 9));
    }

    #[test]
    fn jumps() {
        check(
            exec_reg(p(), 3, Instr::OneOffset(OneOffsetOp::Jump, 4), regs()),
            Status::Cont,
            4,
            regs(),
        );
        check(
            exec_reg(p(), 3, Instr::OneOffset(OneOffsetOp::Jump, 3), regs()),
            Status::Panic,
            3,
            regs(),
        );
        // jump_ind: (φ_A + ν_X) mod 2^32, here wrapping: (2^64 - 1) + 3 ≡ 2, so j_0 = 4.
        let ins = Instr::RegImm(RegImmOp::JumpInd, Reg::R1, 3);
        check(
            exec_reg(p(), 3, ins, with(1, u64::MAX)),
            Status::Cont,
            4,
            with(1, u64::MAX),
        );
        // load_imm_jump sets φ_A whatever the jump does.
        let ins = Instr::RegImmOffset(RegImmOffsetOp::LoadImmJump, Reg::R2, 5, 3);
        check(exec_reg(p(), 0, ins, regs()), Status::Panic, 0, with(2, 5));
        // load_imm_jump_ind with A = B: the address reads φ_B before φ_A is set.
        let ins = Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, Reg::R3, Reg::R3, 99, 0);
        check(
            exec_reg(p(), 3, ins, with(3, 2)),
            Status::Cont,
            4,
            with(3, 99),
        );
        let ins = Instr::TwoRegTwoImm(TwoRegTwoImmOp::LoadImmJumpInd, Reg::R3, Reg::R3, 99, 2);
        check(
            exec_reg(p(), 3, ins, with(3, 2)),
            Status::Panic,
            3,
            with(3, 99),
        ); // j_1 = 3 ∉ ϖ
    }

    #[test]
    fn branches() {
        // From 0 the next index, 1, is in ϖ.
        let b = |op, a: u64, x: u64| {
            exec_reg(p(), 0, Instr::RegImmOffset(op, Reg::R1, x, 4), with(1, a))
        };
        check(
            b(RegImmOffsetOp::BranchEqImm, 5, 5),
            Status::Cont,
            4,
            with(1, 5),
        );
        check(
            b(RegImmOffsetOp::BranchEqImm, 5, 6),
            Status::Cont,
            1,
            with(1, 5),
        );
        // Signed: 2^64 - 1 reads as -1 < 0; unsigned it is the largest.
        check(
            b(RegImmOffsetOp::BranchLtSImm, u64::MAX, 0),
            Status::Cont,
            4,
            with(1, u64::MAX),
        );
        check(
            b(RegImmOffsetOp::BranchLtUImm, u64::MAX, 0),
            Status::Cont,
            1,
            with(1, u64::MAX),
        );
        let ins = Instr::TwoRegOffset(TwoRegOffsetOp::BranchGeS, Reg::R1, Reg::R2, 4);
        check(
            exec_reg(p(), 0, ins, with(1, u64::MAX)),
            Status::Cont,
            1,
            with(1, u64::MAX),
        );
        let ins = Instr::TwoRegOffset(TwoRegOffsetOp::BranchGeU, Reg::R1, Reg::R2, 4);
        check(
            exec_reg(p(), 0, ins, with(1, u64::MAX)),
            Status::Cont,
            4,
            with(1, u64::MAX),
        );
        // From 1 the next index, 3, is not in ϖ: panic even when not taken.
        let ins = Instr::TwoRegOffset(TwoRegOffsetOp::BranchNe, Reg::R1, Reg::R1, 4);
        check(exec_reg(p(), 1, ins, regs()), Status::Panic, 1, regs());
    }

    #[test]
    fn alu_rows() {
        let ins = Instr::ThreeReg(ThreeRegOp::Add64, Reg::R1, Reg::R2, Reg::R0);
        check(exec_reg(p(), 1, ins, regs()), Status::Cont, 3, with(0, 30));
        let ins = Instr::TwoReg(TwoRegOp::CountSetBits64, Reg::R0, Reg::R4);
        check(exec_reg(p(), 1, ins, regs()), Status::Cont, 3, with(0, 2)); // popcount(40)
        let ins = Instr::TwoRegImm(TwoRegImmOp::AddImm64, Reg::R0, Reg::R1, 5);
        check(exec_reg(p(), 1, ins, regs()), Status::Cont, 3, with(0, 15));
    }

    /// The memory rows are `exec_mem`'s; `exec_reg` returns (☇, ı, φ) there, a value Ψ₁ never uses.
    #[test]
    fn memory_rows_off_precondition() {
        let rows = [
            Instr::TwoImm(TwoImmOp::StoreImmU8, 0, 0),
            Instr::RegImm(RegImmOp::LoadU8, Reg::R0, 0),
            Instr::RegImm(RegImmOp::StoreU64, Reg::R0, 0),
            Instr::RegTwoImm(RegTwoImmOp::StoreImmIndU32, Reg::R0, 0, 0),
            Instr::TwoRegImm(TwoRegImmOp::LoadIndI16, Reg::R0, Reg::R1, 0),
            Instr::TwoRegImm(TwoRegImmOp::StoreIndU16, Reg::R0, Reg::R1, 0),
        ];
        for ins in rows {
            check(exec_reg(p(), 1, ins, regs()), Status::Panic, 1, regs());
        }
    }
}

mod step {
    use crate::control::block_start_of;
    use crate::exec::{step, Status};
    use crate::gas::block_cost;
    use crate::memory::{Memory, Perm};
    use crate::program::{Program, Regs};

    // 0 fallthrough (T), 1 move_reg φ2 ← φ1, 3 trap (T), 4 fallthrough (T).
    const CODE: [u8; 5] = [1, 100, 0x12, 0, 1];
    const MASK: [bool; 5] = [true, true, false, true, true];

    fn p() -> Program<'static> {
        Program {
            code: &CODE,
            mask: &MASK,
            jump_table: &[],
        }
    }

    fn regs() -> Regs {
        let mut r = [0u64; 13];
        r[1] = 7;
        r
    }

    #[test]
    fn charged_runs_without_charging() {
        let (mut r, mut m) = (regs(), Memory::empty());
        let out = step(p(), 1, 50, true, &mut r, &mut m);
        assert!(out.0 == Status::Cont);
        assert_eq!((out.1, out.2, out.3), (3, 50, true)); // not a terminator: still charged
        assert_eq!(r[2], 7);
    }

    #[test]
    fn terminator_clears_charged_on_cont_only() {
        let (mut r, mut m) = (regs(), Memory::empty());
        let out = step(p(), 0, 50, true, &mut r, &mut m); // fallthrough to 1 ∈ ϖ
        assert!(out.0 == Status::Cont);
        assert_eq!((out.1, out.3), (1, false));
        let out = step(p(), 3, 50, true, &mut r, &mut m); // trap: ☇ keeps the flag
        assert!(out.0 == Status::Panic);
        assert_eq!((out.1, out.3), (4, true));
    }

    #[test]
    fn charging_and_out_of_gas() {
        let cost = block_cost(&p(), block_start_of(p(), 1));
        assert!(cost >= 1);
        let (mut r, mut m) = (regs(), Memory::empty());
        let out = step(p(), 1, cost, false, &mut r, &mut m);
        assert!(out.0 == Status::Cont);
        assert_eq!((out.2, out.3), (0, true));
        assert_eq!(r[2], 7);
        // One short: ∞ at ı, nothing executed, flag stays clear.
        let (mut r, mut m) = (regs(), Memory::empty());
        let out = step(p(), 1, cost - 1, false, &mut r, &mut m);
        assert!(out.0 == Status::Oog);
        assert_eq!((out.1, out.2, out.3), (1, cost - 1, false));
        assert_eq!(r, regs());
    }

    #[test]
    fn memory_row_goes_through_exec_mem() {
        // store_imm_u8 [2^17] ← 42 (an address at or above 2^16, so an inaccessible page faults).
        let code = [30u8, 0x03, 0x00, 0x00, 0x02, 0x2a];
        let mask = [true, false, false, false, false, false];
        let p = Program {
            code: &code,
            mask: &mask,
            jump_table: &[],
        };
        let (mut r, mut m) = (regs(), Memory::empty());
        let out = step(p, 0, 50, true, &mut r, &mut m);
        assert!(out.0 == Status::Fault(1 << 17)); // page 32 inaccessible
        assert_eq!(out.1, 0);
        m.set_page(32 * 4096, Perm::Write);
        let out = step(p, 0, 50, true, &mut r, &mut m);
        assert!(out.0 == Status::Cont);
        assert_eq!(out.1, 6);
        assert_eq!(m.read(1 << 17), 42);
    }
}

mod psi {
    use crate::blob::encode_nat;
    use crate::exec::{psi, Status};
    use crate::memory::{Memory, Perm};

    /// A blob with an empty jump table (z = 1), code `code` and instruction starts `starts`.
    fn blob(code: &[u8], starts: &[usize]) -> Vec<u8> {
        let mut p = Vec::new();
        encode_nat(0, &mut p);
        p.push(1);
        encode_nat(code.len() as u64, &mut p);
        p.extend_from_slice(code);
        let mut packed = vec![0u8; code.len().div_ceil(8)];
        for &k in starts {
            packed[k / 8] |= 1 << (k % 8);
        }
        p.extend_from_slice(&packed);
        p
    }

    // load_imm φ1 ← 2^32 − 2^16 (sign-extended); jump_ind φ1: ∎.
    const HALT: [u8; 8] = [51, 1, 0, 0, 0xFF, 0xFF, 50, 1];

    fn run(
        p: &[u8],
        i: usize,
        gas: u64,
        mem: &mut Memory,
    ) -> ((Status, usize, u64, bool), [u64; 13]) {
        let mut regs = [0u64; 13];
        let out = psi(p, i, gas, false, &mut regs, mem);
        (out, regs)
    }

    #[test]
    fn halts() {
        let ((s, pc, g, ch), regs) = run(&blob(&HALT, &[0, 6]), 0, 1000, &mut Memory::empty());
        assert!(s == Status::Halt);
        assert_eq!((pc, ch), (0, false));
        assert!(g < 1000);
        assert_eq!(regs[1], 0xFFFF_FFFF_FFFF_0000);
    }

    #[test]
    fn invalid_blob_and_index_panic() {
        let mut m = Memory::empty();
        let p = blob(&HALT, &[0, 6]);
        // A truncated blob, and a valid blob entered at a non-instruction index: ☇ at 0, gas kept.
        let ((s, pc, g, _), _) = run(&p[..p.len() - 1], 0, 1000, &mut m);
        assert!(s == Status::Panic);
        assert_eq!((pc, g), (0, 1000));
        let ((s, pc, g, _), _) = run(&p, 2, 1000, &mut m);
        assert!(s == Status::Panic);
        assert_eq!((pc, g), (0, 1000));
        // Falling off the end of the code: ☇.
        let ((s, _, _, _), _) = run(&blob(&[1], &[0]), 0, 1000, &mut m);
        assert!(s == Status::Panic);
    }

    #[test]
    fn out_of_gas_and_host_keep_the_index() {
        let mut m = Memory::empty();
        let ((s, pc, g, ch), _) = run(&blob(&HALT, &[0, 6]), 0, 0, &mut m);
        assert!(s == Status::Oog);
        assert_eq!((pc, g, ch), (0, 0, false));
        // unlikely; ecalli 3 alone does not end in a terminator, so 𝔳_blob fails: ☇ at 0.
        let ((s, pc, _, _), _) = run(&blob(&[2, 10, 3], &[0, 1]), 0, 1000, &mut m);
        assert!(s == Status::Panic);
        assert_eq!(pc, 0);
        // With a trap after it: ħ at the ecalli's own index (not the next one), still charged.
        let ((s, pc, _, ch), _) = run(&blob(&[2, 10, 3, 0], &[0, 1, 3]), 0, 1000, &mut m);
        assert!(s == Status::Host(3));
        assert_eq!((pc, ch), (1, true));
    }

    #[test]
    fn page_fault_keeps_state() {
        // load_imm φ2 ← 5; store_u8 [2^17] ← φ2; trap.
        let code = [51, 2, 5, 59, 2, 0x00, 0x00, 0x02, 0];
        let p = blob(&code, &[0, 3, 8]);
        let mut m = Memory::empty();
        let ((s, pc, _, _), regs) = run(&p, 0, 1000, &mut m);
        assert!(s == Status::Fault(1 << 17));
        assert_eq!(pc, 3);
        assert_eq!(regs[2], 5);
        m.set_page(32 * 4096, Perm::Write);
        let ((s, _, _, _), _) = run(&p, 0, 1000, &mut m);
        assert!(s == Status::Panic); // the trap
        assert_eq!(m.read(1 << 17), 5);
    }
}

/// Tests for the survivors of the CI mutation run of 2026-11-29 that a proof kills but no test did.
mod ci_mutant_kills {
    use crate::alu::*;
    use crate::control::*;
    use crate::program::Program;

    fn x4(v: u32) -> u64 {
        v as i32 as i64 as u64
    }

    fn check(a: u64, b: u64, x: u64) {
        let (s, t) = ((x % 32) as u32, (b % 32) as u32);
        assert_eq!(mul_imm_32(a, b, x), x4((b as u32).wrapping_mul(x as u32)));
        assert_eq!(shlo_l_imm_32(a, b, x), x4((b as u32) << s));
        assert_eq!(shlo_r_imm_32(a, b, x), x4((b as u32) >> s));
        assert_eq!(
            shar_r_imm_32(a, b, x),
            ((b as u32 as i32) >> s) as i64 as u64
        );
        assert_eq!(shlo_l_imm_alt_32(a, b, x), x4((x as u32) << t));
        assert_eq!(shlo_r_imm_alt_32(a, b, x), x4((x as u32) >> t));
        assert_eq!(
            shar_r_imm_alt_32(a, b, x),
            ((x as u32 as i32) >> t) as i64 as u64
        );
        assert_eq!(mul_imm_64(a, b, x), b.wrapping_mul(x));
        assert_eq!(shar_r_imm_64(a, b, x), ((b as i64) >> (x % 64)) as u64);
        assert_eq!(shar_r_imm_alt_64(a, b, x), ((x as i64) >> (b % 64)) as u64);
        assert_eq!(rot_r_32_imm(a, b, x), x4((b as u32).rotate_right(s)));
        assert_eq!(rot_r_32_imm_alt(a, b, x), x4((x as u32).rotate_right(t)));
    }

    /// The 12 wrappers of §A.5.10 whose `-> 0` and `-> 1` mutants survived (each also breaks its
    /// `Refines.JamPvmAlu.<op>_spec`).
    #[test]
    fn imm_wrappers_match_std() {
        let edge = [
            0u64,
            1,
            2,
            31,
            32,
            33,
            63,
            64,
            1 << 31,
            1 << 32,
            1 << 63,
            u64::MAX,
        ];
        for &b in &edge {
            for &x in &edge {
                check(7, b, x);
            }
        }
        let mut s: u64 = 99;
        for _ in 0..20_000 {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let b = s;
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            check(s, b, s >> (s >> 58)); // shift from the high bits
        }
    }

    /// `n < |c|` alone: a mask longer than the code must not read past `c` (the `<=` mutant panics).
    #[test]
    fn instr_start_mask_longer_than_code() {
        let q = Program {
            code: &[0],
            mask: &[true, true],
            jump_table: &[],
        };
        assert!(is_instr_start(q, 0));
        assert!(!is_instr_start(q, 1));
    }

    /// `b < 0` alone: index 0 is a block start (the `<=` and `==` mutants reject it).
    #[test]
    fn zero_is_a_block_start_target() {
        let q = Program {
            code: &[0],
            mask: &[true],
            jump_table: &[],
        };
        assert!(is_block_start_int(q, 0));
        assert!(!is_block_start_int(q, -1));
    }

    /// 𝔏 stops at 0 even when 0 is not a block start (the `n >= 0` mutant underflows).
    #[test]
    fn block_start_of_without_block_at_zero() {
        let q = Program {
            code: &[255, 0],
            mask: &[true, true],
            jump_table: &[],
        };
        assert!(!is_block_start(q, 0));
        assert_eq!(block_start_of(q, 0), 0);
        assert_eq!(block_start_of(q, 1), 0);
    }
}

mod psi_m {
    use crate::blob::{encode_fixed, encode_nat};
    use crate::memory::Memory;
    use crate::program::Regs;
    use crate::psi_h::{Host, HostStatus, NullHost};
    use crate::psi_m::{psi_m, InvOutput};

    /// A PVM blob: empty jump table, code `code`, instruction starts `starts`.
    fn pvm_blob(code: &[u8], starts: &[usize]) -> Vec<u8> {
        let mut p = Vec::new();
        encode_nat(0, &mut p);
        p.push(1);
        encode_nat(code.len() as u64, &mut p);
        p.extend_from_slice(code);
        let mut packed = vec![0u8; code.len().div_ceil(8)];
        for &k in starts {
            packed[k / 8] |= 1 << (k % 8);
        }
        p.extend_from_slice(&packed);
        p
    }

    /// A standard program blob (GP eq. `jamblobformat`): no metadata, no data sections, one page of
    /// stack, the PVM blob `p`.
    fn jam_blob(p: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        encode_nat(0, &mut b); // ↕m, empty
        encode_fixed(3, 0, &mut b); // |o|
        encode_fixed(3, 0, &mut b); // |w|
        encode_fixed(2, 0, &mut b); // z
        encode_fixed(3, 4096, &mut b); // s
        encode_fixed(4, p.len() as u64, &mut b);
        b.extend_from_slice(p);
        b
    }

    fn ok(r: &InvOutput) -> Option<&Vec<u8>> {
        match r {
            InvOutput::Ok(v) => Some(v),
            _ => None,
        }
    }

    // jump_ind φ0: φ0 starts at 2^32 − 2^16, so this halts at once with φ7, φ8 = the arguments.
    const HALT: [u8; 2] = [50, 0];

    #[test]
    fn invalid_blob_panics_with_no_gas_used() {
        let (u, r) = psi_m(&[1, 2, 3], 0, 1000, b"xy", &mut NullHost);
        assert_eq!(u, 0);
        assert!(matches!(r, InvOutput::Panic));
    }

    #[test]
    fn halt_returns_the_readable_range() {
        let b = jam_blob(&pvm_blob(&HALT, &[0]));
        let (u, r) = psi_m(&b, 0, 1000, b"hello", &mut NullHost);
        assert_eq!(ok(&r).map(|v| v.as_slice()), Some(&b"hello"[..]));
        assert!(u > 0 && u < 1000);
    }

    #[test]
    fn halt_with_unreadable_range_or_empty_range_returns_empty() {
        // load_imm φ7 ← 0 (page 0 is never readable); halt: the range [0, 5) is unreadable.
        let b = jam_blob(&pvm_blob(&[51, 7, 0, 50, 0], &[0, 3]));
        let (_, r) = psi_m(&b, 0, 1000, b"hello", &mut NullHost);
        assert_eq!(ok(&r).map(|v| v.len()), Some(0));
        // load_imm φ8 ← 0; halt: n = 0, readable trivially, empty output.
        let b = jam_blob(&pvm_blob(&[51, 8, 0, 50, 0], &[0, 3]));
        let (_, r) = psi_m(&b, 0, 1000, b"hello", &mut NullHost);
        assert_eq!(ok(&r).map(|v| v.len()), Some(0));
    }

    #[test]
    fn out_of_gas_and_panic() {
        let b = jam_blob(&pvm_blob(&HALT, &[0]));
        let (u, r) = psi_m(&b, 0, 0, b"", &mut NullHost);
        assert!(matches!(r, InvOutput::Oog));
        assert_eq!(u, 0);
        let b = jam_blob(&pvm_blob(&[0], &[0])); // trap
        let (_, r) = psi_m(&b, 0, 1000, b"", &mut NullHost);
        assert!(matches!(r, InvOutput::Panic));
        // Arguments longer than Z_I: Y fails.
        let big = vec![0u8; (1 << 24) + 1];
        let (u, r) = psi_m(
            &jam_blob(&pvm_blob(&HALT, &[0])),
            0,
            1000,
            &big,
            &mut NullHost,
        );
        assert!(matches!(r, InvOutput::Panic));
        assert_eq!(u, 0);
    }

    /// A handler that writes the output length into φ8 and charges 10 gas.
    struct SetLen;
    impl Host<Memory> for SetLen {
        fn call(
            &mut self,
            _h: u64,
            gas: u64,
            regs: &mut Regs,
            _mem: &mut Memory,
        ) -> (HostStatus, u64) {
            regs[8] = 2;
            (HostStatus::Cont, gas.saturating_sub(10))
        }
    }

    #[test]
    fn host_call_then_halt() {
        // ecalli 1; jump_ind φ0: the handler shortens the output to 2 octets.
        let b = jam_blob(&pvm_blob(&[10, 1, 50, 0], &[0, 2]));
        let (u, r) = psi_m(&b, 0, 1000, b"hello", &mut SetLen);
        assert_eq!(ok(&r).map(|v| v.as_slice()), Some(&b"he"[..]));
        assert!(u >= 10);
    }
}

/// `range_readable` boundaries, one test per check (the mutation run on `psi_m.rs` found each of these
/// caught only by `Refines.JamPvm.range_readable_spec`).
mod range_readable {
    use crate::memory::{Memory, Perm};
    use crate::psi_m::range_readable;

    const P: u64 = 4096;
    const TOP: u64 = 1u64 << 32;

    fn mem(pages: &[u32]) -> Memory {
        let mut m = Memory::empty();
        for &p in pages {
            m.set_page(p * 4096, Perm::Read);
        }
        m
    }

    /// The range must end at or below 2^32: the last page plus one octet is rejected even when the
    /// address would wrap to a readable page 0 (`n > 2^32 - a`; kills `||`→`&&`, `-`→`+`, `>`→`==`).
    #[test]
    fn range_past_top_rejected() {
        let m = mem(&[0, (TOP / P - 1) as u32]);
        assert!(!range_readable(&m, TOP - P, P + 1));
    }

    /// A range ending exactly at 2^32 is accepted (`n = 2^32 - a`; kills `>`→`>=`).
    #[test]
    fn range_to_top_accepted() {
        let m = mem(&[(TOP / P - 1) as u32]);
        assert!(range_readable(&m, TOP - P, P));
    }

    /// An address above 2^32 is rejected without computing `2^32 - a`.
    #[test]
    fn address_above_top_rejected() {
        let m = mem(&[0]);
        assert!(!range_readable(&m, TOP + 1, 1));
        assert!(!range_readable(&m, TOP, 1));
        assert!(range_readable(&m, TOP + 1, 0));
    }

    /// The last page is `(a + n - 1) / P`: a range ending exactly at a page boundary does not look at
    /// the next page, and a two-page range looks at both.
    #[test]
    fn last_page_boundary() {
        let m = mem(&[0, 1]);
        assert!(range_readable(&m, 0, P));
        assert!(range_readable(&m, 0, 2 * P));
        assert!(!range_readable(&m, 0, 2 * P + 1));
        let m0 = mem(&[0]);
        assert!(range_readable(&m0, 0, P));
        assert!(!range_readable(&m0, 0, P + 1));
    }

    /// The first page is `a / P`: an unreadable first page is rejected.
    #[test]
    fn first_page_checked() {
        let m = mem(&[0, 2]);
        assert!(!range_readable(&m, P, 1));
        assert!(!range_readable(&m, P - 1, 2));
        assert!(range_readable(&m, 2 * P + 5, 7));
    }
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): every register–immediate and
/// two-register branch condition on operands below, equal to and above each other, unsigned and
/// signed (−1 is above 1 unsigned and below it signed).
#[test]
fn branch_conditions_every_op() {
    use crate::exec::{reg_imm_branch_cond, two_reg_branch_cond};
    use crate::instr::{RegImmOffsetOp as I, TwoRegOffsetOp as T};
    let m1 = u64::MAX; // −1
    // (a, b) pairs: a < b unsigned and signed; a = b; a > b unsigned, a < b signed
    let pairs = [(1u64, 2u64), (5, 5), (m1, 1)];
    let imm: [(I, [bool; 3]); 11] = [
        (I::LoadImmJump, [false, false, false]),
        (I::BranchEqImm, [false, true, false]),
        (I::BranchNeImm, [true, false, true]),
        (I::BranchLtUImm, [true, false, false]),
        (I::BranchLeUImm, [true, true, false]),
        (I::BranchGeUImm, [false, true, true]),
        (I::BranchGtUImm, [false, false, true]),
        (I::BranchLtSImm, [true, false, true]),
        (I::BranchLeSImm, [true, true, true]),
        (I::BranchGeSImm, [false, true, false]),
        (I::BranchGtSImm, [false, false, false]),
    ];
    for (n, (op, want)) in imm.into_iter().enumerate() {
        for (k, (a, b)) in pairs.iter().enumerate() {
            assert_eq!(reg_imm_branch_cond(op, *a, *b), want[k], "row {n}: {a} {b}");
        }
    }
    // the signed ops on a > b signed
    assert!(reg_imm_branch_cond(I::BranchGtSImm, 1, m1) && reg_imm_branch_cond(I::BranchGeSImm, 1, m1));
    let two: [(T, [bool; 3]); 6] = [
        (T::BranchEq, [false, true, false]),
        (T::BranchNe, [true, false, true]),
        (T::BranchLtU, [true, false, false]),
        (T::BranchLtS, [true, false, true]),
        (T::BranchGeU, [false, true, true]),
        (T::BranchGeS, [false, true, false]),
    ];
    for (n, (op, want)) in two.into_iter().enumerate() {
        for (k, (a, b)) in pairs.iter().enumerate() {
            assert_eq!(two_reg_branch_cond(op, *a, *b), want[k], "row {n}: {a} {b}");
        }
    }
}

/// Mutation triage: ε ∈ {▸} ∪ {ħ} × N_R.
#[test]
fn continues_or_host_cases() {
    use crate::exec::continues_or_host;
    use crate::exec::Status;
    assert!(continues_or_host(Status::Cont));
    assert!(continues_or_host(Status::Host(7)));
    assert!(!continues_or_host(Status::Halt));
    assert!(!continues_or_host(Status::Panic));
}
