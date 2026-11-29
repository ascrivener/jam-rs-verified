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
