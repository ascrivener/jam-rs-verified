//! The Bandersnatch Pedersen VRF (the VRF spec's Draft 35 §4, GP v0.8.1), as jam-lean's
//! `JamCrypto.Bandersnatch.Pedersen` under `Reading.vectors`: decoding of the 160-octet proof
//! $\bar{Y} \frown R \frown O_k \frown s \frown s_b$ and verification for an input point $I$, an
//! output point $O$ and additional data. Ring VRF verification (`jam-ring`) builds on it.

use crate::bytes::{push_all, push_u64_le};
use crate::codec;
use crate::edwards::{self, Point};
use crate::transcript::{self, squeeze};
use crate::Sha512;
use jam_crypto_field::fr;

/// The `PedersenVrf` domain tag.
pub const TAG_PEDERSEN_VRF: u8 = 0x02;

/// The blinding base $B$ under `Reading.vectors`: the coordinates Draft 35 §4 prints (jam-lean
/// `Pedersen.blindingBaseVectors`).
pub fn blinding_base() -> Point {
    edwards::of_affine(
        &fr::from_int(&[0x2b51e66c7ada4d41, 0xd87e6033db7c1536, 0x426ef4ced5849877, 0x339787fcff873aa9]),
        &fr::from_int(&[0x0e79c759820a2deb, 0x700c679739ab0950, 0x305fec14ed65088c, 0x0c46712cb6f24d5f]),
    )
}

/// The parts of a 160-octet proof: $\bar{Y}$, $R$, $O_k$ (in the prime subgroup), $s$, $s_b$
/// (below $r$) (jam-lean `Pedersen.Proof.decode`).
pub fn proof_decode(bs: &[u8]) -> Option<(Point, Point, Point, [u64; 4], [u64; 4])> {
    if bs.len() != 160 {
        return None;
    }
    let pk = match codec::decode_at(bs, 0) {
        Some(p) => p,
        None => return None,
    };
    let r = match codec::decode_at(bs, 32) {
        Some(p) => p,
        None => return None,
    };
    let ok = match codec::decode_at(bs, 64) {
        Some(p) => p,
        None => return None,
    };
    let s = match codec::decode_scalar_at(bs, 96) {
        Some(s) => s,
        None => return None,
    };
    let sb = match codec::decode_scalar_at(bs, 128) {
        Some(s) => s,
        None => return None,
    };
    Some((pk, r, ok, s, sb))
}

/// The absorbed octets of $\text{vrf\_transcript}(\text{PedersenVrf}, [(I, O)], \mathit{ad})$
/// followed by $\bar{Y}$, then the challenge input (jam-lean `Pedersen.proofChallenge`).
fn proof_challenge<H: Sha512>(i: &Point, o: &Point, ad: &[u8], pk: &Point, r: &Point, ok: &Point) -> [u64; 4] {
    let mut t: Vec<u8> = Vec::new();
    t.push(TAG_PEDERSEN_VRF);
    push_u64_le(&mut t, 1);
    push_all(&mut t, &codec::encode(i));
    push_all(&mut t, &codec::encode(o));
    push_u64_le(&mut t, ad.len() as u64);
    push_all(&mut t, ad);
    push_all(&mut t, &codec::encode(pk));
    t.push(transcript::TAG_CHALLENGE);
    push_all(&mut t, &codec::encode(r));
    push_all(&mut t, &codec::encode(ok));
    let h = squeeze::<H>(&t, 16);
    codec::decode_scalar16_at(&h, 0)
}

/// Pedersen verification (Draft 35 §4.2) of the decoded proof for $(I, O, \mathit{ad})$ (jam-lean
/// `Pedersen.verify I O ad p .vectors`).
#[allow(clippy::too_many_arguments)]
pub fn verify<H: Sha512>(
    i: &Point,
    o: &Point,
    ad: &[u8],
    pk: &Point,
    r: &Point,
    ok: &Point,
    s: &[u64; 4],
    sb: &[u64; 4],
) -> bool {
    if edwards::is_zero(pk) || edwards::is_zero(i) || edwards::is_zero(o) {
        return false;
    }
    let c = proof_challenge::<H>(i, o, ad, pk, r, ok);
    let l0 = edwards::add(ok, &edwards::smul(&c, o));
    let r0 = edwards::smul(s, i);
    let l1 = edwards::add(r, &edwards::smul(&c, pk));
    let r1 = edwards::add(&edwards::smul(s, &edwards::G), &edwards::smul(sb, &blinding_base()));
    edwards::valid(&l0) && edwards::valid(&r0) && edwards::valid(&l1) && edwards::valid(&r1)
        && edwards::eq(&l0, &r0) && edwards::eq(&l1, &r1)
}
