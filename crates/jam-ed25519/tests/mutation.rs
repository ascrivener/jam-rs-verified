//! Cases added by the mutation triage (docs/audits/2026-12-mutation-triage.md): the neutral and
//! invalid (Z = 0) points.

use jam_ed25519::{edwards, field};

#[test]
fn invalid_point_is_never_equal() {
    let mut bad = edwards::ZERO;
    bad.z = field::ZERO;
    assert!(edwards::valid(&edwards::ZERO));
    assert!(!edwards::valid(&bad));
    assert!(edwards::eq(&edwards::ZERO, &edwards::ZERO));
    assert!(!edwards::eq(&edwards::ZERO, &bad));
    assert!(!edwards::eq(&bad, &edwards::ZERO));
    // (0, 1) and (0, −1): equal X/Z, different Y/Z
    let mut m1 = edwards::ZERO;
    m1.y = field::sub(&field::ZERO, &field::ONE);
    assert!(edwards::valid(&m1));
    assert!(!edwards::eq(&edwards::ZERO, &m1));
    assert!(field::is_zero(&field::ZERO));
    assert!(!field::is_zero(&field::ONE));
}
