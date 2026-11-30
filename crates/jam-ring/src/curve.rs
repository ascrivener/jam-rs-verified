//! Bandersnatch as the ring needs it (jam-lean `JamCrypto.Ring.Curve`): the twisted Edwards curve
//! $a x^2 + y^2 = 1 + d x^2 y^2$ over $\mathbb{F}_r$, $a = -5$, in extended coordinates
//! $(X : Y : T : Z)$, with jam-lean's formulas operation for operation.

use crate::field;
use jam_crypto_field::fr::{self, Fr};
use jam_crypto_field::{limbs, mont};

/// An affine point.
#[derive(Clone, Copy)]
pub struct Aff {
    pub x: Fr,
    pub y: Fr,
}

/// A point in extended coordinates.
#[derive(Clone, Copy)]
pub struct Ext {
    pub x: Fr,
    pub y: Fr,
    pub t: Fr,
    pub z: Fr,
}

/// $a = r - 5$ (limbs).
pub const A_INT: [u64; 4] = [0xfffffffefffffffc, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48];
/// $d$ (limbs).
pub const D_INT: [u64; 4] = [0xb369f2f5188d58e7, 0xcb66677177e54f92, 0xc66e3bf86be3b6d8, 0x6389c12633c267cb];
/// The order $N$ of the prime-order subgroup (limbs).
pub const N_INT: [u64; 4] = [0x74fd06b52876e7e1, 0xff8f870074190471, 0x0cce760202687600, 0x1cfb69d4ca675f52];

pub fn a() -> Fr {
    fr::from_int(&A_INT)
}

pub fn d() -> Fr {
    fr::from_int(&D_INT)
}

/// The identity $(0 : 1 : 0 : 1)$.
pub fn ext_zero() -> Ext {
    Ext { x: fr::zero(), y: fr::one(), t: fr::zero(), z: fr::one() }
}

pub fn to_ext(p: &Aff) -> Ext {
    Ext { x: p.x, y: p.y, t: fr::mul(&p.x, &p.y), z: fr::one() }
}

pub fn on_curve(p: &Aff) -> bool {
    let x2 = fr::sq(&p.x);
    let y2 = fr::sq(&p.y);
    let lhs = fr::add(&fr::mul(&a(), &x2), &y2);
    let rhs = fr::add(&fr::one(), &fr::mul(&d(), &fr::mul(&x2, &y2)));
    fr::eq(&lhs, &rhs)
}

/// Addition (add-2008-hwcd), jam-lean `Curve.addE`.
pub fn add_e(p: &Ext, q: &Ext) -> Ext {
    let a1 = fr::mul(&p.x, &q.x);
    let b = fr::mul(&p.y, &q.y);
    let c = fr::mul(&d(), &fr::mul(&p.t, &q.t));
    let dd = fr::mul(&p.z, &q.z);
    let e = fr::sub(&fr::sub(&fr::mul(&fr::add(&p.x, &p.y), &fr::add(&q.x, &q.y)), &a1), &b);
    let f = fr::sub(&dd, &c);
    let g = fr::add(&dd, &c);
    let h = fr::sub(&b, &fr::mul(&a(), &a1));
    Ext { x: fr::mul(&e, &f), y: fr::mul(&g, &h), t: fr::mul(&e, &h), z: fr::mul(&f, &g) }
}

/// Doubling (dbl-2008-hwcd), jam-lean `Curve.dblE`.
pub fn dbl_e(p: &Ext) -> Ext {
    let a1 = fr::sq(&p.x);
    let b = fr::sq(&p.y);
    let c = fr::add(&fr::sq(&p.z), &fr::sq(&p.z));
    let dd = fr::mul(&a(), &a1);
    let e = fr::sub(&fr::sub(&fr::sq(&fr::add(&p.x, &p.y)), &a1), &b);
    let g = fr::add(&dd, &b);
    let f = fr::sub(&g, &c);
    let h = fr::sub(&dd, &b);
    Ext { x: fr::mul(&e, &f), y: fr::mul(&g, &h), t: fr::mul(&e, &h), z: fr::mul(&f, &g) }
}

/// jam-lean `Ext.isZero`: $X = 0$, $Y = Z$, $Z \ne 0$.
pub fn is_zero_e(p: &Ext) -> bool {
    fr::is_zero(&p.x) && fr::eq(&p.y, &p.z) && !fr::is_zero(&p.z)
}

/// jam-lean `Ext.toAff`.
pub fn to_aff(p: &Ext) -> Aff {
    let zi = fr::inv_euclid(&p.z);
    Aff { x: fr::mul(&p.x, &zi), y: fr::mul(&p.y, &zi) }
}

/// Affine conversion with one inversion (jam-lean `Curve.normalize`).
pub fn normalize(ps: &[Ext]) -> Vec<Aff> {
    let n = ps.len();
    let mut zs: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < n {
        zs.push(ps[i].z);
        i += 1;
    }
    let inv = field::batch_inv(&zs);
    let mut out: Vec<Aff> = Vec::new();
    let mut j = 0;
    while j < n {
        out.push(Aff { x: fr::mul(&ps[j].x, &inv[j]), y: fr::mul(&ps[j].y, &inv[j]) });
        j += 1;
    }
    out
}

/// The 4-bit digit at position `j` of the integer `k` (limbs).
pub fn digit(k: &[u64; 4], j: usize) -> u64 {
    (k[j / 16] >> (4 * (j % 16))) % 16
}

/// Scalar multiplication with a fixed 4-bit window (jam-lean `Curve.smulW`).
pub fn smul_w(p: &Ext, k: &[u64; 4]) -> Ext {
    let mut tbl: Vec<Ext> = Vec::new();
    tbl.push(ext_zero());
    tbl.push(*p);
    let mut i = 0;
    while i < 14 {
        let last = tbl[tbl.len() - 1];
        tbl.push(add_e(&last, p));
        i += 1;
    }
    let nd = (limbs::log2_n(k) + 4) / 4;
    let mut acc = ext_zero();
    let mut j = 0;
    while j < nd {
        acc = dbl_e(&dbl_e(&dbl_e(&dbl_e(&acc))));
        let dg = digit(k, nd - 1 - j);
        if dg != 0 {
            acc = add_e(&acc, &tbl[dg as usize]);
        }
        j += 1;
    }
    acc
}

/// In the prime-order subgroup: $[N]P$ is the identity (jam-lean `Curve.inSubgroup`).
pub fn in_subgroup(p: &Aff) -> bool {
    is_zero_e(&smul_w(&to_ext(p), &N_INT))
}

/// The point with this $y$ and sign flag, if any; no subgroup check (jam-lean
/// `Curve.decodeUnchecked`).
pub fn decode_unchecked(bs: &[u8; 32]) -> Option<Aff> {
    let v: [u64; 4] = mont::limbs_from_le(bs, 0);
    let neg = v[3] >> 63 == 1;
    let mut yi = v;
    yi[3] = v[3] % (1u64 << 63);
    if !limbs::lt_n(&yi, &fr::modulus()) {
        return None;
    }
    let y = fr::from_int(&yi);
    let y2 = fr::sq(&y);
    let den = fr::sub(&a(), &fr::mul(&d(), &y2));
    if fr::is_zero(&den) {
        return None;
    }
    let x2 = fr::mul(&fr::sub(&fr::one(), &y2), &fr::inv_euclid(&den));
    match field::sqrt(&x2) {
        None => None,
        Some(x) => {
            let nx = fr::neg(&x);
            // x ≤ −x as integers
            let x_small = !limbs::lt_n(&fr::to_int(&nx), &fr::to_int(&x));
            let (lo, hi) = if x_small { (x, nx) } else { (nx, x) };
            Some(Aff { x: if neg { hi } else { lo }, y })
        }
    }
}

/// A key: decodes, on the curve, in the prime-order subgroup (jam-lean `Curve.decode`).
pub fn decode(bs: &[u8; 32]) -> Option<Aff> {
    match decode_unchecked(bs) {
        None => None,
        Some(p) => {
            if on_curve(&p) && in_subgroup(&p) {
                Some(p)
            } else {
                None
            }
        }
    }
}

/// The GP v0.8.1 ring constants under `Reading.vectors` (jam-lean `Consts.v081Vectors`).
pub fn blinding_base() -> Aff {
    Aff {
        x: fr::from_int(&[0x2b51e66c7ada4d41, 0xd87e6033db7c1536, 0x426ef4ced5849877, 0x339787fcff873aa9]),
        y: fr::from_int(&[0x0e79c759820a2deb, 0x700c679739ab0950, 0x305fec14ed65088c, 0x0c46712cb6f24d5f]),
    }
}

pub fn padding() -> Aff {
    Aff {
        x: fr::from_int(&[0x76abc7a7104e92db, 0x9f29cc37fa798b1d, 0xb7cd3cc53211c727, 0x3b80b7db07dcce0e]),
        y: fr::from_int(&[0x46d5fb768ea15cda, 0xf080fd265e791973, 0x3495d988c87fcfb9, 0x44427a1999f27f8b]),
    }
}

pub fn accumulator_base() -> Aff {
    Aff {
        x: fr::from_int(&[0x82ad9b33ba67b9be, 0x02eac33df27734a7, 0x38498451b83c73e8, 0x1f13c592c6a79fd2]),
        y: fr::from_int(&[0x81600fedcff6dbaa, 0xf648b231286cc46f, 0x7ec4256080d9e1fe, 0x16d26b6d8ce3a917]),
    }
}
