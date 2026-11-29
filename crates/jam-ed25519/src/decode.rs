//! Point decoding (RFC 8032 §5.1.3) under ZIP 215, as jam-lean's `Ed25519.decode zip215`: the
//! 255-bit $y$ is reduced modulo $p$ (no rejection of $y \ge p$), $x$ is recovered from
//! $x^2 = (y^2 - 1)/(d y^2 + 1)$, and the sign bit selects $x$ or $-x$ (no rejection of sign 1
//! on $x = 0$).

use crate::edwards::{self, Point};
use crate::field;
use jam_crypto_field::limbs;
use jam_crypto_field::mont;

/// The point that octets `off .. off + 32` of `bs` encode, or `None` if $x^2$ has no root.
/// Requires `off + 32 <= bs.len()`.
pub fn decode_at(bs: &[u8], off: usize) -> Option<Point> {
    let n: [u64; 4] = mont::limbs_from_le(bs, off);
    let sign = n[3] >> 63;
    let mut yy = n;
    yy[3] = n[3] % 9223372036854775808;
    let yi = if limbs::lt_n(&yy, &field::FE.p) {
        yy
    } else {
        let (r, _) = limbs::sub_n(&yy, &field::FE.p);
        r
    };
    let y = field::from_int(&yi);
    let y2 = field::sq(&y);
    let u = field::sub(&y2, &field::ONE);
    let v = field::add(&field::mul(&edwards::D, &y2), &field::ONE);
    let w = field::mul(&u, &field::inv(&v));
    let x0 = field::pow(&w, &field::P_PLUS_3_DIV_8);
    let x0sq = field::sq(&x0);
    let x = if field::eq(&x0sq, &w) {
        x0
    } else if field::eq(&x0sq, &field::neg(&w)) {
        field::mul(&x0, &field::SQRT_M1)
    } else {
        return None;
    };
    let odd = if field::is_odd(&x) { 1 } else { 0 };
    let x = if odd != sign { field::neg(&x) } else { x };
    Some(edwards::of_affine(&x, &y))
}
