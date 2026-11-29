//! The optimal ate pairing of BLS12-381 as jam-lean's `JamCrypto.Pairing`: G2 (the twist
//! $y^2 = x^3 + 4\xi$ over $\mathbb{F}_{q^2}$), the Miller loop's lines, the Frobenius, the final
//! exponentiation and the product check $\prod_i e(P_i, Q_i) = 1$, operation for operation.

use crate::fq12::{self, Fq12};
use crate::fq2::{self, Fq2};
use crate::fq6::{self, Fq6};
use crate::g1::Aff;
use jam_crypto_field::fq;
use jam_crypto_field::limbs;

/// $|x|$ for the BLS parameter $x = -\texttt{0xd201000000010000}$.
pub const BLS_X: [u64; 1] = [0xd201000000010000];

/// $(q - 1)/6$ (limbs): $\gamma = \xi^{(q-1)/6}$.
pub const GAMMA_EXP: [u64; 6] = [0x49aa7ffffffff1c7, 0x051caaaa72e35555, 0xe688231ad3c82906, 0xe613e1eb7deb831f, 0x0c849bf3b5e1f223, 0x045582fc5eeaa66f];

/// A G2 point (affine, on the twist); `inf` is the identity.
#[derive(Clone, Copy)]
pub struct G2 {
    pub x: Fq2,
    pub y: Fq2,
    pub inf: bool,
}

/// $w$ ($w^2 = v$).
pub fn w() -> Fq12 {
    Fq12 { d0: fq6::zero(), d1: fq6::one() }
}

/// The big-endian integer of the 48 octets at `off`, the three flag bits of the first cleared if
/// `mask`.
fn num(bs: &[u8], off: usize, mask: bool) -> [u64; 6] {
    let mut buf = [0u8; 48];
    let mut i = 0;
    while i < 48 {
        buf[i] = bs[off + i];
        i += 1;
    }
    if mask {
        buf[0] &= 0x1f;
    }
    jam_crypto_field::mont::limbs_from_be(&buf, 0)
}

/// The uncompressed 192-octet zcash encoding of a G2 point (x.c1, x.c0, y.c1, y.c0), checked to be
/// on the twist (jam-lean `Pairing.G2.decode`).
pub fn g2_decode(bs: &[u8]) -> Option<G2> {
    if bs.len() != 192 {
        return None;
    }
    let b0 = bs[0];
    if b0 & 0x80 != 0 {
        return None;
    }
    let x1 = num(bs, 0, true);
    let x0 = num(bs, 48, false);
    let y1 = num(bs, 96, false);
    let y0 = num(bs, 144, false);
    if b0 & 0x40 != 0 {
        if limbs::is_zero_n(&x0) && limbs::is_zero_n(&x1) && limbs::is_zero_n(&y0) && limbs::is_zero_n(&y1) {
            return Some(G2 { x: fq2::zero(), y: fq2::zero(), inf: true });
        }
        return None;
    }
    if !fq::is_canonical(&x0) || !fq::is_canonical(&x1) || !fq::is_canonical(&y0) || !fq::is_canonical(&y1) {
        return None;
    }
    let x = Fq2 { a: fq::from_int(&x0), b: fq::from_int(&x1) };
    let y = Fq2 { a: fq::from_int(&y0), b: fq::from_int(&y1) };
    let b2 = fq2::mul_xi(&Fq2 { a: fq::from_u64(4), b: fq::zero() });
    if fq2::eq(&fq2::sq(&y), &fq2::add(&fq2::mul(&fq2::sq(&x), &x), &b2)) {
        Some(G2 { x, y, inf: false })
    } else {
        None
    }
}

/// The line coefficients $(A, B)$ for slope `lam` through $(x_t, y_t)$, untwisted.
fn coeffs(lam: &Fq2, xt: &Fq2, yt: &Fq2, w_inv: &Fq12, w_inv3: &Fq12) -> (Fq12, Fq12) {
    (
        fq12::mul(&fq12::of_fq2(&fq2::neg(lam)), w_inv),
        fq12::mul(&fq12::of_fq2(&fq2::sub(&fq2::mul(lam, xt), yt)), w_inv3),
    )
}

/// The line coefficients of each Miller step for $Q$ (jam-lean `Pairing.lines`): for each bit of
/// $|x|$ below the top one, a doubling, then an addition when the bit is set.
pub fn lines(q: &G2) -> Vec<(Fq12, Fq12)> {
    let w_inv = fq12::inv(&w());
    let w_inv3 = fq12::mul(&w_inv, &fq12::mul(&w_inv, &w_inv));
    let three = fq::from_u64(3);
    let mut out: Vec<(Fq12, Fq12)> = Vec::new();
    let mut tx = q.x;
    let mut ty = q.y;
    let n = limbs::log2_n(&BLS_X);
    let mut i = 0;
    while i < n {
        let lam = fq2::mul(&fq2::scale(&fq2::sq(&tx), &three), &fq2::inv(&fq2::add(&ty, &ty)));
        out.push(coeffs(&lam, &tx, &ty, &w_inv, &w_inv3));
        let x3 = fq2::sub(&fq2::sq(&lam), &fq2::add(&tx, &tx));
        let y3 = fq2::sub(&fq2::mul(&lam, &fq2::sub(&tx, &x3)), &ty);
        tx = x3;
        ty = y3;
        if limbs::bit_n(&BLS_X, n - 1 - i) == 1 {
            let lam = fq2::mul(&fq2::sub(&q.y, &ty), &fq2::inv(&fq2::sub(&q.x, &tx)));
            out.push(coeffs(&lam, &tx, &ty, &w_inv, &w_inv3));
            let x3 = fq2::sub(&fq2::sub(&fq2::sq(&lam), &tx), &q.x);
            let y3 = fq2::sub(&fq2::mul(&lam, &fq2::sub(&tx, &x3)), &ty);
            tx = x3;
            ty = y3;
        }
        i += 1;
    }
    out
}

/// The line $y_P + A x_P + B$ at $P$.
fn eval_line(l: &(Fq12, Fq12), p: &Aff) -> Fq12 {
    let m = fq12::add(&l.1, &fq12::scale(&l.0, &p.x));
    let c0 = fq2::add(&m.d0.c0, &Fq2 { a: p.y, b: fq::zero() });
    Fq12 { d0: Fq6 { c0, c1: m.d0.c1, c2: m.d0.c2 }, d1: m.d1 }
}

/// The Miller loop $f_{|x|,Q}(P)$, conjugated for the negative $x$ (jam-lean `Pairing.miller`).
pub fn miller(p: &Aff, q: &G2) -> Fq12 {
    if p.inf || q.inf {
        return fq12::one();
    }
    let ls = lines(q);
    let mut f = fq12::one();
    let mut k = 0;
    let n = limbs::log2_n(&BLS_X);
    let mut i = 0;
    while i < n {
        f = fq12::mul(&fq12::sq(&f), &eval_line(&ls[k], p));
        k += 1;
        if limbs::bit_n(&BLS_X, n - 1 - i) == 1 {
            f = fq12::mul(&f, &eval_line(&ls[k], p));
            k += 1;
        }
        i += 1;
    }
    fq12::conj(&f)
}

/// $\gamma^0, \dots, \gamma^5$, $\gamma = \xi^{(q-1)/6}$ (jam-lean `frobGammas`).
pub fn frob_gammas() -> [Fq2; 6] {
    let gamma = fq2::pow(&Fq2 { a: fq::one(), b: fq::one() }, &GAMMA_EXP);
    let mut g = [fq2::one(); 6];
    let mut i = 1;
    while i < 6 {
        g[i] = fq2::mul(&g[i - 1], &gamma);
        i += 1;
    }
    g
}

/// The Frobenius $f \mapsto f^q$ (jam-lean `Pairing.frob`).
pub fn frob(f: &Fq12) -> Fq12 {
    let g = frob_gammas();
    Fq12 {
        d0: Fq6 {
            c0: fq2::mul(&fq2::conj(&f.d0.c0), &g[0]),
            c1: fq2::mul(&fq2::conj(&f.d0.c1), &g[2]),
            c2: fq2::mul(&fq2::conj(&f.d0.c2), &g[4]),
        },
        d1: Fq6 {
            c0: fq2::mul(&fq2::conj(&f.d1.c0), &g[1]),
            c1: fq2::mul(&fq2::conj(&f.d1.c1), &g[3]),
            c2: fq2::mul(&fq2::conj(&f.d1.c2), &g[5]),
        },
    }
}

/// $f^x$ for the negative BLS parameter, $f$ in the cyclotomic subgroup (jam-lean `powX`).
pub fn pow_x(f: &Fq12) -> Fq12 {
    fq12::conj(&fq12::pow(f, &BLS_X))
}

/// $(f^{(q^{12} - 1)/r})^3$ (jam-lean `Pairing.finalExp`).
pub fn final_exp(f: &Fq12) -> Fq12 {
    let f1 = fq12::mul(&fq12::conj(f), &fq12::inv(f));
    let f2 = fq12::mul(&frob(&frob(&f1)), &f1);
    let t0 = fq12::mul(&pow_x(&f2), &fq12::conj(&f2));
    let t1 = fq12::mul(&pow_x(&t0), &fq12::conj(&t0));
    let t2 = fq12::mul(&pow_x(&t1), &frob(&t1));
    let t3 = fq12::mul(&fq12::mul(&pow_x(&pow_x(&t2)), &frob(&frob(&t2))), &fq12::conj(&t2));
    fq12::mul(&t3, &fq12::mul(&fq12::sq(&f2), &f2))
}

/// $\prod_i e(P_i, Q_i) = 1$ (jam-lean `Pairing.pairingCheck`).
pub fn pairing_check(pairs: &[(Aff, G2)]) -> bool {
    let mut acc = fq12::one();
    let mut i = 0;
    while i < pairs.len() {
        acc = fq12::mul(&acc, &miller(&pairs[i].0, &pairs[i].1));
        i += 1;
    }
    fq12::eq(&final_exp(&acc), &fq12::one())
}
