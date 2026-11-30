//! The Thin VRF against the Draft 35 vectors, and each rejection path on its own.

mod common;
use common::{lines, unhex, TestSha};
use jam_bandersnatch::{codec, edwards, h2c, thin};

#[test]
fn sha512_known() {
    assert_eq!(
        common::sha512(b"abc")[..8],
        [0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba]
    );
}

#[test]
fn expand_message_xmd_rfc9380() {
    let dst = b"QUUX-V01-CS02-with-expander-SHA512-256";
    for f in lines("expand_message_xmd_sha512.txt") {
        let len: usize = f[1].parse().unwrap();
        let out = h2c::expand_message_xmd::<TestSha>(128, dst, &unhex(&f[0]), len);
        assert_eq!(out, unhex(&f[2]), "msg {}", f[0]);
    }
}

fn sig_of(f: &[String]) -> Vec<u8> {
    let mut s = unhex(&f[6]);
    s.extend(unhex(&f[8]));
    s.extend(unhex(&f[9]));
    s
}

#[test]
fn thin_vectors() {
    let v = lines("bandersnatch_thin.txt");
    assert_eq!(v.len(), 7);
    for f in &v {
        let (pk, alpha, ad) = (unhex(&f[2]), unhex(&f[3]), unhex(&f[4]));
        // the input point
        let h = h2c::hash_to_curve::<TestSha>(&alpha).unwrap();
        assert_eq!(codec::encode(&h).to_vec(), unhex(&f[5]), "{} h", f[0]);
        let sig = sig_of(f);
        assert!(thin::verify::<TestSha>(&pk, &alpha, &ad, &sig), "{} verify", f[0]);
        assert_eq!(thin::output::<TestSha>(&sig).to_vec(), unhex(&f[7]), "{} beta", f[0]);
    }
}

/// Each rejection path, alone: every other part of the signature is the valid vector's.
#[test]
fn thin_rejections() {
    let f = &lines("bandersnatch_thin.txt")[1];
    let (pk, alpha, ad, sig) = (unhex(&f[2]), unhex(&f[3]), unhex(&f[4]), sig_of(f));
    let ok = |k: &[u8], c: &[u8], m: &[u8], s: &[u8]| thin::verify::<TestSha>(k, c, m, s);
    assert!(ok(&pk, &alpha, &ad, &sig));
    // lengths
    assert!(!ok(&pk[..31], &alpha, &ad, &sig), "key length");
    assert!(!ok(&pk, &alpha, &ad, &sig[..95]), "sig length");
    // s ≥ r: s + r (still < 2^256)
    let mut s2 = sig.clone();
    let mut c = 0u16;
    let r = codec::ORDER;
    for i in 0..32 {
        let rb = (r[i / 8] >> (8 * (i % 8))) as u8;
        let t = s2[64 + i] as u16 + rb as u16 + c;
        s2[64 + i] = t as u8;
        c = t >> 8;
    }
    assert_eq!(c, 0);
    assert!(!ok(&pk, &alpha, &ad, &s2), "s >= r");
    // not in the subgroup: O + (0, −1), the 2-torsion point (y = q − 1 encodes (0, −1))
    let t2 = codec::decode_on_curve(&{
        let mut b = jam_crypto_field::fr::to_le(&jam_crypto_field::fr::neg(&jam_crypto_field::fr::ONE));
        b[31] &= 0x7f;
        b
    })
    .unwrap();
    assert!(!codec::in_subgroup(&t2));
    for (part, off) in [("O", 0), ("R", 32)] {
        let p = codec::decode_at(&sig, off).unwrap();
        let q = edwards::add(&p, &t2);
        assert!(codec::decode_on_curve(&codec::encode(&q)).is_some());
        let mut s3 = sig.clone();
        s3[off..off + 32].copy_from_slice(&codec::encode(&q));
        assert!(!ok(&pk, &alpha, &ad, &s3), "{part} not in subgroup");
    }
    let kq = edwards::add(&codec::decode_at(&pk, 0).unwrap(), &t2);
    assert!(!ok(&codec::encode(&kq), &alpha, &ad, &sig), "key not in subgroup");
    // not on the curve: find a y with no x
    let mut bad = [0u8; 32];
    let mut y = 2u8;
    loop {
        bad[0] = y;
        if codec::decode_on_curve(&bad).is_none() {
            break;
        }
        y += 1;
    }
    assert!(!ok(&bad, &alpha, &ad, &sig), "key not on curve");
    let mut s4 = sig.clone();
    s4[..32].copy_from_slice(&bad);
    assert!(!ok(&pk, &alpha, &ad, &s4), "O not on curve");
    let mut s4r = sig.clone();
    s4r[32..64].copy_from_slice(&bad);
    assert!(!ok(&pk, &alpha, &ad, &s4r), "R not on curve");
    // identity key / output
    let id = codec::encode(&edwards::ZERO);
    assert!(!ok(&id, &alpha, &ad, &sig), "identity key");
    let mut s5 = sig.clone();
    s5[..32].copy_from_slice(&id);
    assert!(!ok(&pk, &alpha, &ad, &s5), "identity O");
    // a wrong proof
    let mut s6 = sig.clone();
    s6[64] ^= 1;
    assert!(!ok(&pk, &alpha, &ad, &s6), "s flipped");
    let g = codec::encode(&edwards::G);
    let mut s7 = sig.clone();
    s7[32..64].copy_from_slice(&g);
    assert!(!ok(&pk, &alpha, &ad, &s7), "R replaced");
    assert!(!ok(&pk, &alpha, b"x", &sig), "other msg");
    assert!(!ok(&pk, b"x", &ad, &sig), "other ctx");
}

/// Elligator 2's exceptional denominator (1 + Z·u² = 0, replaced by 1 as in RFC 9380 §6.6.1 and
/// jam-lean's `elligator2`) is unreachable: −1/Z is not a square in 𝔽_q, so no u makes it zero.
#[test]
fn elligator2_zero_denominator_unreachable() {
    use jam_crypto_field::fr;
    let m1z = fr::neg(&fr::inv(&h2c::ELL2_Z));
    assert!(!fr::is_square(&m1z));
    assert!(fr::sqrt(&m1z).is_none());
}

/// 𝒴 of octets that do not decode is the hash of the octets themselves, and short input works.
#[test]
fn output_fallback() {
    let _ = thin::output::<TestSha>(&[1, 2, 3]);
    let _ = thin::output::<TestSha>(&[0xff; 96]);
}

/// Adds q to the y of a 32-octet point encoding, keeping the sign bit; `None` if y + q ≥ 2^255.
fn add_q(enc: &[u8]) -> Option<Vec<u8>> {
    let q = jam_crypto_field::fr::FR.p;
    let mut out = enc.to_vec();
    let sign = out[31] & 0x80;
    out[31] &= 0x7f;
    let mut c = 0u16;
    for i in 0..32 {
        let t = out[i] as u16 + ((q[i / 8] >> (8 * (i % 8))) as u8) as u16 + c;
        out[i] = t as u8;
        c = t >> 8;
    }
    if c != 0 || out[31] & 0x80 != 0 {
        return None;
    }
    out[31] |= sign;
    Some(out)
}

/// A non-canonical encoding (y + q in place of y) of the key, O or R of a valid vector is
/// rejected: without the y < q check it would decode to the same point and verify.
#[test]
fn thin_rejects_non_canonical() {
    let mut found = 0;
    for f in &lines("bandersnatch_thin.txt") {
        let (pk, alpha, ad, sig) = (unhex(&f[2]), unhex(&f[3]), unhex(&f[4]), sig_of(f));
        if let Some(k) = add_q(&pk) {
            assert!(!thin::verify::<TestSha>(&k, &alpha, &ad, &sig), "{} key", f[0]);
            found += 1;
        }
        for off in [0, 32] {
            if let Some(p) = add_q(&sig[off..off + 32]) {
                let mut s = sig.clone();
                s[off..off + 32].copy_from_slice(&p);
                assert!(!thin::verify::<TestSha>(&pk, &alpha, &ad, &s), "{} point at {}", f[0], off);
                found += 1;
            }
        }
    }
    assert!(found >= 1, "no case: {found}");
}
