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
