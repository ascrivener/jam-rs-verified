//! Field operations against values computed independently (Python big integers, `cases.rs`).

mod cases;
use jam_crypto_field::{fq, fr};

fn parse_le(hex: &str, n: usize) -> Vec<u8> {
    let s = format!("{:0>width$}", hex, width = 2 * n);
    let mut be: Vec<u8> = (0..n).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect();
    be.reverse();
    be
}

macro_rules! field_test {
    ($name:ident, $f:ident, $cases:ident, $n:expr) => {
        #[test]
        fn $name() {
            for c in cases::$cases {
                let v: Vec<Vec<u8>> = c.iter().map(|h| parse_le(h, $n)).collect();
                let a = $f::from_le_checked(&v[0], 0).unwrap();
                let b = $f::from_le_checked(&v[1], 0).unwrap();
                assert_eq!($f::to_le(&a).to_vec(), v[0], "roundtrip");
                assert_eq!($f::to_le(&$f::add(&a, &b)).to_vec(), v[2], "add");
                assert_eq!($f::to_le(&$f::sub(&a, &b)).to_vec(), v[3], "sub");
                assert_eq!($f::to_le(&$f::mul(&a, &b)).to_vec(), v[4], "mul");
                assert_eq!($f::to_le(&$f::inv(&a)).to_vec(), v[5], "inv");
                assert_eq!($f::to_le(&$f::inv_euclid(&a)).to_vec(), v[5], "inv_euclid");
                assert_eq!($f::to_le(&$f::inv_euclid(&b)), $f::to_le(&$f::inv(&b)), "inv_euclid b");
                assert_eq!($f::to_le(&$f::sq(&a)), $f::to_le(&$f::mul(&a, &a)), "sq");
                assert!($f::eq(&$f::add(&a, &$f::neg(&a)), &$f::ZERO), "neg");
            }
        }
    };
}

field_test!(fr_ops, fr, FR_CASES, 32);
field_test!(fq_ops, fq, FQ_CASES, 48);

/// `from_le_checked` rejects exactly the integers ≥ p (here p itself and 2^(8n) − 1).
#[test]
fn rejects_non_canonical() {
    let p = fr::to_le(&fr::ZERO); // 0
    assert!(fr::from_le_checked(&p, 0).is_some());
    let mut pr = [0u8; 32];
    jam_crypto_field::mont::limbs_to_le(&fr::FR.p, &mut pr, 0);
    assert!(fr::from_le_checked(&pr, 0).is_none());
    pr[0] -= 1;
    assert!(fr::from_le_checked(&pr, 0).is_some());
    assert!(fr::from_le_checked(&[0xff; 32], 0).is_none());
    let mut pq = [0u8; 48];
    jam_crypto_field::mont::limbs_to_le(&fq::FQ.p, &mut pq, 0);
    assert!(fq::from_le_checked(&pq, 0).is_none());
    assert!(fq::from_le_checked(&[0xff; 48], 0).is_none());
}

/// Tonelli–Shanks: every square has a root squaring to it; 7 (the non-residue) has none.
#[test]
fn fr_sqrt() {
    for c in cases::FR_CASES {
        let a = fr::from_le_checked(&parse_le(c[0], 32), 0).unwrap();
        let a2 = fr::sq(&a);
        let r = fr::sqrt(&a2).expect("square has a root");
        assert!(fr::eq(&fr::sq(&r), &a2));
        assert_eq!(fr::is_square(&a2), !fr::is_zero(&a));
    }
    assert!(fr::sqrt(&fr::from_u64(7)).is_none());
    assert!(!fr::is_square(&fr::from_u64(7)));
}

/// The extended Euclidean inverse at the boundaries: 0, 1, 2, p − 1.
#[test]
fn inv_euclid_edges() {
    for v in [0u64, 1, 2, 3] {
        let a = fq::from_u64(v);
        assert_eq!(fq::to_le(&fq::inv_euclid(&a)), fq::to_le(&fq::inv(&a)), "fq {v}");
        let b = fr::from_u64(v);
        assert_eq!(fr::to_le(&fr::inv_euclid(&b)), fr::to_le(&fr::inv(&b)), "fr {v}");
    }
    let m1 = fq::neg(&fq::ONE);
    assert_eq!(fq::to_le(&fq::inv_euclid(&m1)), fq::to_le(&m1), "fq: (-1)^-1 = -1");
    let m1 = fr::neg(&fr::ONE);
    assert_eq!(fr::to_le(&fr::inv_euclid(&m1)), fr::to_le(&m1), "fr: (-1)^-1 = -1");
}

/// Long division, bit length and shifts on two limbs, against `u128`.
#[test]
fn divmod_two_limbs() {
    use jam_crypto_field::limbs::{divmod_n, log2_n, shl1_n};
    let limbs = |x: u128| [x as u64, (x >> 64) as u64];
    let val = |l: [u64; 2]| (l[0] as u128) | ((l[1] as u128) << 64);
    let mut s: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;
    for _ in 0..2000 {
        s = s.wrapping_mul(0x2545_f491_4f6c_dd1d_9e37_79b9_7f4a_7c15).wrapping_add(1);
        let a = s;
        // divisors of every size, at most 2^127 (2b <= 2^128)
        let b = (s.rotate_left(17) >> (s % 127 + 1) as u32).max(1);
        let (q, r) = divmod_n(&limbs(a), &limbs(b));
        assert_eq!((val(q), val(r)), (a / b, a % b), "{a} / {b}");
        assert_eq!(log2_n(&limbs(a)) as u32, if a == 0 { 0 } else { 127 - a.leading_zeros() });
        let (d, c) = shl1_n(&limbs(a), 1);
        assert_eq!((val(d), c), (a.wrapping_shl(1) | 1, (a >> 127) as u64));
    }
    assert_eq!(log2_n(&[0u64, 0]), 0);
    assert_eq!(divmod_n(&limbs(u128::MAX), &limbs(1 << 127)), (limbs(1), limbs((1 << 127) - 1)));
}

/// Mutation triage (docs/audits/2026-12-mutation-triage.md): the big-endian decoding and the
/// canonicity test at the boundary P - 1 / P.
#[test]
fn fq_from_be_checked_and_is_canonical_at_p() {
    let pm1 = jam_crypto_field::fq::neg(&jam_crypto_field::fq::one());
    let pm1_be = jam_crypto_field::fq::to_be(&pm1);
    let got = jam_crypto_field::fq::from_be_checked(&pm1_be, 0).expect("P - 1 is canonical");
    assert!(jam_crypto_field::fq::eq(&got, &pm1));
    let mut p_be = pm1_be;
    p_be[47] += 1; // P (P - 1 ends in 0xaa)
    assert!(jam_crypto_field::fq::from_be_checked(&p_be, 0).is_none());
    let mut padded = [0u8; 50];
    padded[2..].copy_from_slice(&pm1_be);
    assert!(jam_crypto_field::fq::from_be_checked(&padded, 2).is_some());
    let pm1_int = jam_crypto_field::fq::to_int(&pm1);
    assert!(jam_crypto_field::fq::is_canonical(&pm1_int));
    let mut p_int = pm1_int;
    p_int[0] += 1;
    assert!(!jam_crypto_field::fq::is_canonical(&p_int));
}

/// Mutation triage: little-endian output of a limb at its maximum (2^64 - 1).
#[test]
fn fq_to_le_of_a_full_limb() {
    let a = jam_crypto_field::fq::from_u64(u64::MAX);
    let le = jam_crypto_field::fq::to_le(&a);
    assert_eq!(&le[..8], &[0xff; 8]);
    assert_eq!(&le[8..], &[0u8; 40][..]);
}

/// Mutation triage: an element near p/φ, whose Euclid run on (p, a) takes 413 steps (many quotients
/// of 1). `inv_euclid`'s fuel 2·⌊log2 p⌋ + 4 = 764 covers it; a fuel of ⌊log2 p⌋ + 6 = 386 would not.
#[test]
fn fq_inverse_of_a_long_euclid_input() {
    let hex = "10124ba6c1fb0b0be6abb6169495f63e47dd493bc753c2d3fb9eab100ad2e789ac3283dfa4245ec4b88cb2566a202739";
    let be: Vec<u8> = (0..48).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
    let a = fq::from_be_checked(&be, 0).expect("below p");
    let ai = fq::inv_euclid(&a);
    assert!(fq::eq(&fq::mul(&a, &ai), &fq::one()));
}
