//! The Bandersnatch Thin VRF of GP v0.8.1 Appendix G (the VRF spec's Draft 35 §3), as jam-lean's
//! `JamCrypto.Bandersnatch.Thin` under `Reading.vectors`: verification of the 96-octet signature
//! $O \frown R \frown s$ and its output $\mathcal{Y}$.

use crate::bytes::{push_all, push_u64_le};
use crate::codec;
use crate::edwards::{self, Point};
use crate::h2c;
use crate::transcript::{self, squeeze};
use crate::Sha512;

/// The absorbed octets of $\text{vrf\_transcript}(\text{ThinVrf}, [(G, Y), (I, O)], \mathit{ad})$.
fn vrf_transcript(y: &Point, i: &Point, o: &Point, ad: &[u8]) -> Vec<u8> {
    let mut t: Vec<u8> = Vec::new();
    t.push(transcript::TAG_THIN_VRF);
    push_u64_le(&mut t, 2);
    push_all(&mut t, &codec::encode(&edwards::G));
    push_all(&mut t, &codec::encode(y));
    push_all(&mut t, &codec::encode(i));
    push_all(&mut t, &codec::encode(o));
    push_u64_le(&mut t, ad.len() as u64);
    push_all(&mut t, ad);
    t
}

/// The delinearization scalar $z$: the first 16 octets squeezed after absorbing `Delinearize`.
fn delinearize<H: Sha512>(t: &[u8]) -> [u64; 4] {
    let mut tz: Vec<u8> = Vec::new();
    push_all(&mut tz, t);
    tz.push(transcript::TAG_DELINEARIZE);
    let h = squeeze::<H>(&tz, 16);
    codec::decode_scalar16_at(&h, 0)
}

/// $\text{challenge}([R], T)$.
fn challenge<H: Sha512>(r: &Point, t: &[u8]) -> [u64; 4] {
    let mut tc: Vec<u8> = Vec::new();
    push_all(&mut tc, t);
    tc.push(transcript::TAG_CHALLENGE);
    push_all(&mut tc, &codec::encode(r));
    let h = squeeze::<H>(&tc, 16);
    codec::decode_scalar16_at(&h, 0)
}

/// The output point $O$, $R$ and $s$ of a 96-octet signature (jam-lean `Thin.thinDecode`).
pub fn thin_decode(sig: &[u8]) -> Option<(Point, Point, [u64; 4])> {
    if sig.len() != 96 {
        return None;
    }
    let o = match codec::decode_at(sig, 0) {
        Some(o) => o,
        None => return None,
    };
    let r = match codec::decode_at(sig, 32) {
        Some(r) => r,
        None => return None,
    };
    let s = match codec::decode_scalar_at(sig, 64) {
        Some(s) => s,
        None => return None,
    };
    Some((o, r, s))
}

/// The proof equation $s \cdot I_m = R + c \cdot O_m$ for the decoded parts.
fn check<H: Sha512>(y: &Point, i: &Point, o: &Point, r: &Point, s: &[u64; 4], msg: &[u8]) -> bool {
    let t = vrf_transcript(y, i, o, msg);
    let z = delinearize::<H>(&t);
    let im = edwards::add(&edwards::G, &edwards::smul(&z, i));
    let om = edwards::add(y, &edwards::smul(&z, o));
    let c = challenge::<H>(r, &t);
    let lhs = edwards::smul(s, &im);
    let rhs = edwards::add(r, &edwards::smul(&c, &om));
    // The `valid` guards mirror jam-lean's `thinEq`. They cannot fail here: every operand is in the
    // prime-order subgroup, where the unified addition is complete (d is a non-square), so no
    // exceptional (Z = 0) sum arises. Kept for equality with jam-lean.
    edwards::valid(&lhs) && edwards::valid(&rhs) && edwards::eq(&lhs, &rhs)
}

/// $\mathit{sig} \in \bar{\mathbb{V}}_{\mathit{key}}^{\mathit{msg}}\langle \mathit{ctx} \rangle$
/// (GP v0.8.1): `sig` is a valid Thin VRF signature under `key` for VRF input data `ctx` and
/// additional data `msg` (jam-lean `Thin.verify key ctx msg sig .vectors`).
pub fn verify<H: Sha512>(key: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if key.len() != 32 {
        return false;
    }
    let y = match codec::decode_at(key, 0) {
        Some(y) => y,
        None => return false,
    };
    let (o, r, s) = match thin_decode(sig) {
        Some(d) => d,
        None => return false,
    };
    let i = match h2c::hash_to_curve::<H>(ctx) {
        Some(i) => i,
        None => return false,
    };
    if edwards::is_zero(&y) || edwards::is_zero(&i) || edwards::is_zero(&o) {
        return false;
    }
    check::<H>(&y, &i, &o, &r, &s, msg)
}

/// The output hash of a point encoding: the first 32 octets squeezed after absorbing
/// `PointToHash` and the encoding.
fn output_of_octets<H: Sha512>(enc: &[u8]) -> [u8; 32] {
    let mut t: Vec<u8> = Vec::new();
    t.push(transcript::TAG_POINT_TO_HASH);
    push_all(&mut t, enc);
    let h = squeeze::<H>(&t, 32);
    let mut out = [0u8; 32];
    let mut j = 0;
    while j < 32 {
        out[j] = h[j];
        j += 1;
    }
    out
}

/// $\mathcal{Y}(\mathit{sig})$ (GP v0.8.1): the output hash of the signature's output point (its
/// first 32 octets); for octets that do not decode to a curve point, the hash of those octets as
/// given (jam-lean `Thin.vrfOutput`).
pub fn output<H: Sha512>(sig: &[u8]) -> [u8; 32] {
    let n = if sig.len() < 32 { sig.len() } else { 32 };
    let mut head: Vec<u8> = Vec::new();
    let mut j = 0;
    while j < n {
        head.push(sig[j]);
        j += 1;
    }
    match codec::decode_on_curve(&head) {
        Some(o) => output_of_octets::<H>(&codec::encode(&o)),
        None => output_of_octets::<H>(&head),
    }
}
