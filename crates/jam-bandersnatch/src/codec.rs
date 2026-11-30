//! Bandersnatch point and scalar encodings (jam-lean `Bandersnatch.encode`, `decodeOnCurve`,
//! `inSubgroup`, `decode`): $y$ little-endian ($< q$), with the top bit of the last octet set iff
//! $x > (q - 1)/2$.

use crate::edwards::{self, Point};
use jam_crypto_field::fr;
use jam_crypto_field::limbs;
use jam_crypto_field::mont;

/// The prime subgroup order $r$ (jam-lean `Bandersnatch.r`).
pub const ORDER: [u64; 4] = [0x74fd06b52876e7e1, 0xff8f870074190471, 0x0cce760202687600, 0x1cfb69d4ca675f52];
/// $r - 1$.
pub const ORDER_MINUS_1: [u64; 4] = [0x74fd06b52876e7e0, 0xff8f870074190471, 0x0cce760202687600, 0x1cfb69d4ca675f52];

/// The 32-octet encoding of a valid point.
pub fn encode(p: &Point) -> [u8; 32] {
    let (x, y) = edwards::to_affine(p);
    let mut out = fr::to_le(&y);
    if fr::gt_half(&x) {
        out[31] = out[31] | 128;
    }
    out
}

/// The point a 32-octet encoding (octets `off .. off + 32` of `bs`) stands for, on the curve but not
/// necessarily in the subgroup. Requires `off + 32 <= bs.len()`.
pub fn decode_on_curve_at(bs: &[u8], off: usize) -> Option<Point> {
    let mut yb = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        yb[i] = bs[off + i];
        i += 1;
    }
    let negative = yb[31] >= 128;
    yb[31] = yb[31] % 128;
    let y = match fr::from_le_checked(&yb, 0) {
        Some(y) => y,
        None => return None,
    };
    let y2 = fr::sq(&y);
    let den = fr::sub(&edwards::A, &fr::mul(&edwards::D, &y2));
    if fr::is_zero(&den) {
        return None;
    }
    let x = match fr::sqrt(&fr::mul(&fr::sub(&fr::one(), &y2), &fr::inv(&den))) {
        Some(x) => x,
        None => return None,
    };
    let nx = fr::neg(&x);
    let x_small = !limbs::lt_n(&fr::to_int(&nx), &fr::to_int(&x));
    let (small, large) = if x_small { (x, nx) } else { (nx, x) };
    Some(edwards::of_affine(if negative { &large } else { &small }, &y))
}

/// `decodeOnCurve`: a slice of exactly 32 octets, decoded on the curve.
pub fn decode_on_curve(bs: &[u8]) -> Option<Point> {
    if bs.len() != 32 {
        return None;
    }
    decode_on_curve_at(bs, 0)
}

/// $P$ lies in the prime-order subgroup: $[r - 1]P = -P$.
pub fn in_subgroup(p: &Point) -> bool {
    edwards::eq(&edwards::smul(&ORDER_MINUS_1, p), &edwards::neg(p))
}

/// string_to_point at `bs[off .. off + 32]`: the subgroup point it stands for.
/// Requires `off + 32 <= bs.len()`.
pub fn decode_at(bs: &[u8], off: usize) -> Option<Point> {
    match decode_on_curve_at(bs, off) {
        Some(p) => {
            if in_subgroup(&p) {
                Some(p)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The 32-octet little-endian integer at `bs[off ..]`, if it is below $r$ (dec_scalar).
/// Requires `off + 32 <= bs.len()`.
pub fn decode_scalar_at(bs: &[u8], off: usize) -> Option<[u64; 4]> {
    let s: [u64; 4] = mont::limbs_from_le(bs, off);
    if limbs::lt_n(&s, &ORDER) {
        Some(s)
    } else {
        None
    }
}

/// The 16-octet little-endian integer at `bs[off ..]` (dec_scalar_mod of a 16-octet string: it is
/// below $2^{128} < r$). Requires `off + 16 <= bs.len()`.
pub fn decode_scalar16_at(bs: &[u8], off: usize) -> [u64; 4] {
    let lo: [u64; 2] = mont::limbs_from_le(bs, off);
    [lo[0], lo[1], 0, 0]
}
