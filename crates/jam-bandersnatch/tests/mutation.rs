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
