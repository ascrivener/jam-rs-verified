//! edwards25519, $-x^2 + y^2 = 1 + d x^2 y^2$ over 𝔽_p, in extended coordinates $(X : Y : Z : T)$,
//! exactly as jam-lean's `JamCrypto.Curve` (`Edwards.lean`) with `Ed25519.curve`: the unified
//! addition `add-2008-hwcd` (with jam-lean's `Z3 = 0 → invalid` case, which cannot occur on this
//! complete curve but is kept so the code matches the model step for step) and double-and-add
//! scalar multiplication.

use crate::field::{self, Fe};

/// A point $(X : Y : Z : T)$.
#[derive(Clone, Copy)]
pub struct Point {
    pub x: Fe,
    pub y: Fe,
    pub z: Fe,
    pub t: Fe,
}

/// $a = -1$ (jam-lean `curve.a = p - 1`).
pub const A: Fe = Fe { l: [0xffffffffffffffc7, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff] };
/// $d = -121665/121666$.
pub const D: Fe = Fe { l: [0x80ed8bfedf47e9fa, 0x10a18777afc62973, 0xe5939207bc188690, 0x2c822b5a729fc526] };

/// The neutral element $(0 : 1 : 1 : 0)$.
pub const ZERO: Point = Point { x: field::ZERO, y: field::ONE, z: field::ONE, t: field::ZERO };
/// The result of an exceptional addition, $(0 : 0 : 0 : 0)$.
pub const INVALID: Point = Point { x: field::ZERO, y: field::ZERO, z: field::ZERO, t: field::ZERO };

/// The base point $B$ (RFC 8032 §5.1), as jam-lean's `curve.ofAffine Bx By`.
pub const B: Point = Point {
    x: Fe { l: [0xe2cabc553f9da287, 0x9ca598562396e489, 0x9879936bade4b5b7, 0x759e23707e6077d0] },
    y: Fe { l: [0x333333333333334a, 0x3333333333333333, 0x3333333333333333, 0x3333333333333333] },
    z: field::ONE,
    t: Fe { l: [0x4f0896aa994ae86c, 0xe3b7ad11b612506e, 0x46c7a922f183c492, 0x5e181c59feb3930d] },
};

/// The affine point $(x, y)$: $(x : y : 1 : x y)$.
pub fn of_affine(x: &Fe, y: &Fe) -> Point {
    Point { x: *x, y: *y, z: field::ONE, t: field::mul(x, y) }
}

/// Not the result of an exceptional addition: $Z \ne 0$.
pub fn valid(p: &Point) -> bool {
    !field::is_zero(&p.z)
}

/// $P + Q$ (`add-2008-hwcd`); `INVALID` when $Z_3 = 0$.
pub fn add(p: &Point, q: &Point) -> Point {
    let a = field::mul(&p.x, &q.x);
    let b = field::mul(&p.y, &q.y);
    let c = field::mul(&D, &field::mul(&p.t, &q.t));
    let d = field::mul(&p.z, &q.z);
    let e = field::sub(&field::mul(&field::add(&p.x, &p.y), &field::add(&q.x, &q.y)), &field::add(&a, &b));
    let f = field::sub(&d, &c);
    let g = field::add(&d, &c);
    let h = field::sub(&b, &field::mul(&A, &a));
    let z3 = field::mul(&f, &g);
    if field::is_zero(&z3) {
        INVALID
    } else {
        Point { x: field::mul(&e, &f), y: field::mul(&g, &h), z: z3, t: field::mul(&e, &h) }
    }
}

/// $-P$.
pub fn neg(p: &Point) -> Point {
    Point { x: field::neg(&p.x), y: p.y, z: p.z, t: field::neg(&p.t) }
}

/// $P - Q$.
pub fn sub(p: &Point, q: &Point) -> Point {
    add(p, &neg(q))
}

/// $[k]P$ for the integer $k < 2^{256}$ (limbs), by double-and-add from the most significant bit,
/// as jam-lean's `Curve.smul`. Runs over all 256 bits: bits above the top set bit leave the
/// accumulator at `ZERO` (`ZERO + ZERO = ZERO`).
pub fn smul(k: &[u64; 4], p: &Point) -> Point {
    let mut acc = ZERO;
    let mut i = 0;
    while i < 4 {
        let w = k[3 - i];
        let mut j = 0;
        while j < 64 {
            acc = add(&acc, &acc);
            if (w >> (63 - j)) % 2 == 1 {
                acc = add(&acc, p);
            }
            j += 1;
        }
        i += 1;
    }
    acc
}

/// $P = Q$ for valid points: $X_1 Z_2 = X_2 Z_1$ and $Y_1 Z_2 = Y_2 Z_1$; false if either is invalid.
pub fn eq(p: &Point, q: &Point) -> bool {
    valid(p)
        && valid(q)
        && field::eq(&field::mul(&p.x, &q.z), &field::mul(&q.x, &p.z))
        && field::eq(&field::mul(&p.y, &q.z), &field::mul(&q.y, &p.z))
}

/// $P$ is the neutral element.
pub fn is_zero(p: &Point) -> bool {
    eq(p, &ZERO)
}
