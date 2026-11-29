//! Ed25519 under ZIP 215: jam-lean's vector file (`JamCryptoTest/vectors/ed25519.txt`, the zip215
//! column), and negative tests that each exercise one rejection path alone.

#[path = "../../jam-bandersnatch/tests/common/mod.rs"]
mod common;

use common::{lines, unhex, TestSha};
use jam_ed25519::{decode, scalar, verify};


fn ok(key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    verify::<TestSha>(key, msg, sig)
}

/// RFC 8032 §7.1, TEST 2 (one-octet message).
fn rfc_test2() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    for l in lines("ed25519.txt") {
        if l[0] == "rfc8032-2" {
            return (unhex(&l[4]), unhex(&l[5]), unhex(&l[6]));
        }
    }
    panic!("rfc8032-2 missing");
}

#[test]
fn vectors_zip215() {
    let mut n = 0;
    for l in lines("ed25519.txt") {
        let want = l[1] == "1";
        let got = ok(&unhex(&l[4]), &unhex(&l[5]), &unhex(&l[6]));
        assert_eq!(got, want, "{}", l[0]);
        n += 1;
    }
    assert_eq!(n, 332);
}

#[test]
fn valid_baseline() {
    let (k, m, s) = rfc_test2();
    assert!(ok(&k, &m, &s));
}

#[test]
fn rejects_key_length() {
    let (k, m, s) = rfc_test2();
    assert!(!ok(&k[..31], &m, &s));
    let mut k33 = k.clone();
    k33.push(0);
    assert!(!ok(&k33, &m, &s));
}

#[test]
fn rejects_sig_length() {
    let (k, m, s) = rfc_test2();
    assert!(!ok(&k, &m, &s[..63]));
    let mut s65 = s.clone();
    s65.push(0);
    assert!(!ok(&k, &m, &s65));
}

/// $S + L$: the cofactored equation still holds ($[S + L]B = [S]B$), so only $S < L$ rejects it.
#[test]
fn rejects_unreduced_s_alone() {
    let (k, m, s) = rfc_test2();
    let l = unhex("edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010");
    let mut s2 = s.clone();
    let mut c = 0u16;
    for i in 0..32 {
        let t = s2[32 + i] as u16 + l[i] as u16 + c;
        s2[32 + i] = t as u8;
        c = t >> 8;
    }
    assert_eq!(c, 0);
    assert!(!ok(&k, &m, &s2));
    // S = L exactly, and S = 2^256 - 1.
    let mut s3 = s.clone();
    s3[32..].copy_from_slice(&l);
    assert!(!ok(&k, &m, &s3));
    let mut s4 = s.clone();
    for i in 32..64 {
        s4[i] = 255;
    }
    assert!(!ok(&k, &m, &s4));
    assert!(!scalar::is_reduced(&scalar::from_le_at(&l, 0)));
}

/// $y = 2$: $(y^2 - 1)/(d y^2 + 1)$ is not a square, so no point has it.
fn no_point() -> Vec<u8> {
    let mut b = vec![0u8; 32];
    b[0] = 2;
    b
}

#[test]
fn rejects_undecodable_key() {
    let (_, m, s) = rfc_test2();
    assert!(decode::decode_at(&no_point(), 0).is_none());
    assert!(!ok(&no_point(), &m, &s));
}

#[test]
fn rejects_undecodable_r() {
    let (k, m, s) = rfc_test2();
    let mut s2 = s.clone();
    s2[..32].copy_from_slice(&no_point());
    assert!(!ok(&k, &m, &s2));
}

#[test]
fn rejects_equation() {
    let (k, m, s) = rfc_test2();
    let mut m2 = m.clone();
    m2[0] ^= 1;
    assert!(!ok(&k, &m2, &s));
    assert!(!ok(&k, &[], &s));
}

/// ZIP 215 accepts $y \ge p$: $y = p + 1$ decodes like $y = 1$ (the neutral element), and
/// $y = 1$ with sign 1 ($x = 0$) is accepted too.
#[test]
fn zip215_noncanonical_decodes() {
    let mut yp1 = vec![0xffu8; 32];
    yp1[0] = 0xee; // p + 1 = 2^255 - 18
    yp1[31] = 0x7f;
    assert!(decode::decode_at(&yp1, 0).is_some());
    let mut one_neg = vec![0u8; 32];
    one_neg[0] = 1;
    one_neg[31] = 0x80;
    assert!(decode::decode_at(&one_neg, 0).is_some());
}

#[test]
fn reduce_digest_mod_l() {
    let mut h = [0u8; 64];
    for i in 0..64 {
        h[i] = i as u8;
    }
    let want = unhex("7a3c6282f02d37a05023b60d5428e6cc5961d4c31221937adae0b574e4d07205");
    assert_eq!(scalar::reduce_digest(&h), scalar::from_le_at(&want, 0));
    let want = unhex("000f9c44e31106a447938568a71b0ed065bef517d273ecce3d9a307c1b419903");
    assert_eq!(scalar::reduce_digest(&[255u8; 64]), scalar::from_le_at(&want, 0));
}
