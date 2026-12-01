//! Cases added by the mutation triage (docs/audits/2026-12-mutation-triage.md).

use jam_bandersnatch::{bytes, edwards};

#[test]
fn push_u64_le_full_word() {
    let mut v = Vec::new();
    bytes::push_u64_le(&mut v, u64::MAX);
    bytes::push_u64_le(&mut v, 0x0102_0304_0506_0708);
    assert_eq!(v[..8], [0xff; 8]);
    assert_eq!(v[8..], [8, 7, 6, 5, 4, 3, 2, 1]);
}

#[test]
fn neutral_and_exceptional_points() {
    assert!(edwards::is_zero(&edwards::ZERO));
    assert!(edwards::valid(&edwards::ZERO));
    let mut p = edwards::ZERO;
    p.z = jam_crypto_field::fr::zero();
    assert!(!edwards::valid(&p));
}

/// `field_from_be48` reduces a low part at or above q (2^256 − 1 < 3q needs two subtractions);
/// the expected values are (2^256 − 1) mod q and (2^384 − 1) mod q, computed with Python integers.
#[test]
fn field_from_be48_reduces() {
    let le = |a: &jam_crypto_field::fr::Fr| jam_crypto_field::fr::to_le(a).to_vec();
    let hex = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
    let mut b = [0u8; 48];
    b[16..].copy_from_slice(&[0xff; 32]);
    assert_eq!(le(&jam_bandersnatch::h2c::field_from_be48(&b, 0)), hex("fdffffff0100000002480300fab78458f54fbcecef4f8c996f05c5ac59b12418"));
    let b = [0xffu8; 48];
    assert_eq!(le(&jam_bandersnatch::h2c::field_from_be48(&b, 0)), hex("2c711ff81bb22acf0d600aacb8ef77920a51697368e5bb7acb3a84d41fafbe2d"));
}
