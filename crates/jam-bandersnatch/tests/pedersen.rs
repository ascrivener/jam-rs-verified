//! The Pedersen VRF against the Draft 35 vectors, and each rejection path on its own.

mod common;
use common::{lines, unhex, TestSha};
use jam_bandersnatch::{codec, h2c, pedersen};

fn proof_of(f: &[String]) -> Vec<u8> {
    let mut p = unhex(&f[9]);
    for k in 10..14 {
        p.extend(unhex(&f[k]));
    }
    p
}

fn check(f: &[String], ad: &[u8], proof: &[u8]) -> bool {
    let i = h2c::hash_to_curve::<TestSha>(&unhex(&f[3])).expect("input point");
    let o = codec::decode_at(&unhex(&f[6]), 0).expect("output point");
    match pedersen::proof_decode(proof) {
        None => false,
        Some((pk, r, ok, s, sb)) => pedersen::verify::<TestSha>(&i, &o, ad, &pk, &r, &ok, &s, &sb),
    }
}

#[test]
fn vectors_verify() {
    let vs = lines("bandersnatch_pedersen.txt");
    assert_eq!(vs.len(), 7);
    for f in &vs {
        // the input point is the vector's h
        let i = h2c::hash_to_curve::<TestSha>(&unhex(&f[3])).unwrap();
        assert_eq!(codec::encode(&i).to_vec(), unhex(&f[5]), "{}", f[0]);
        assert!(check(f, &unhex(&f[4]), &proof_of(f)), "{}", f[0]);
    }
}

#[test]
fn rejections() {
    let vs = lines("bandersnatch_pedersen.txt");
    let f = &vs[1];
    let ad = unhex(&f[4]);
    let p = proof_of(f);
    // another additional data
    let mut ad2 = ad.clone();
    ad2.push(0);
    assert!(!check(f, &ad2, &p));
    // proof length
    assert!(pedersen::proof_decode(&p[..159]).is_none());
    // s changed: the first equation fails
    let mut q = p.clone();
    q[96] ^= 1;
    assert!(!check(f, &ad, &q));
    // s_b changed: only the second equation fails
    let mut q = p.clone();
    q[128] ^= 1;
    assert!(!check(f, &ad, &q));
    // s not below r: decoding fails
    let mut q = p.clone();
    for b in &mut q[96..128] {
        *b = 0xff;
    }
    assert!(pedersen::proof_decode(&q).is_none());
    // s_b not below r: decoding fails
    let mut q = p.clone();
    for b in &mut q[128..160] {
        *b = 0xff;
    }
    assert!(pedersen::proof_decode(&q).is_none());
    // each point off the curve, alone: decoding fails
    let mut bad = [0u8; 32];
    let mut y = 2u8;
    loop {
        bad[0] = y;
        if codec::decode_on_curve(&bad).is_none() {
            break;
        }
        y += 1;
    }
    for (part, off) in [("pk_com", 0usize), ("R", 32), ("Ok", 64)] {
        let mut q = p.clone();
        q[off..off + 32].copy_from_slice(&bad);
        assert!(pedersen::proof_decode(&q).is_none(), "{part} off the curve");
    }
}
