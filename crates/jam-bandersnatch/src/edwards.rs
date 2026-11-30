//! Bandersnatch in twisted Edwards form $a x^2 + y^2 = 1 + d x^2 y^2$ over 𝔽_r, $a = -5$, in
//! extended coordinates $(X : Y : Z : T)$, exactly as jam-lean's `JamCrypto.Curve` (`Edwards.lean`)
//! with `Bandersnatch.curve`: the unified addition `add-2008-hwcd`, whose exceptional case (an
//! output $Z = 0$) yields the all-zero `INVALID` point, and double-and-add scalar multiplication.

use jam_crypto_field::fr::{self, Fr};

/// A point $(X : Y : Z : T)$.
#[derive(Clone, Copy)]
pub struct Point {
    pub x: Fr,
    pub y: Fr,
    pub z: Fr,
    pub t: Fr,
}

/// $a = -5$.
pub const A: Fr = Fr { l: [0xfffffff40000000c, 0xece3b023ffec4ff3, 0x66b620607396203f, 0x6f23d7e5f361df62] };
/// $d$.
pub const D: Fr = Fr { l: [0xa8dced1b47a2c730, 0x381c065aad3cccc7, 0x53ff52e1188351f8, 0x362e8d63990fe940] };

/// The neutral element $(0 : 1 : 1 : 0)$.
pub const ZERO: Point = Point { x: Fr { l: [0, 0, 0, 0] }, y: Fr { l: [0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f] }, z: Fr { l: [0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f] }, t: Fr { l: [0, 0, 0, 0] } };
/// The result of an exceptional addition, $(0 : 0 : 0 : 0)$.
pub const INVALID: Point = Point { x: Fr { l: [0, 0, 0, 0] }, y: Fr { l: [0, 0, 0, 0] }, z: Fr { l: [0, 0, 0, 0] }, t: Fr { l: [0, 0, 0, 0] } };

/// The prime-subgroup generator $G$ (jam-lean `Bandersnatch.G`), as `of_affine`.
pub const G: Point = Point {
    x: Fr { l: [0xec2627e1e7ab47f5, 0x3e63de484f01aa9c, 0xfe0f5c3b53946dc4, 0x2d71920baeb2cfcd] },
    y: Fr { l: [0x4e30593e1895bd34, 0x156d738f32afbe4b, 0x45ef0b1ccdeb75f4, 0x6a7cca0037d2e71f] },
    z: Fr { l: [0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f] },
    t: Fr { l: [0x5a92e8f697adb6b9, 0xf1388d4606b14609, 0x101c783640a64516, 0x1e9ae7073cc7a9fc] },
};

/// The affine point $(x, y)$: $(x : y : 1 : x y)$.
pub fn of_affine(x: &Fr, y: &Fr) -> Point {
    Point { x: *x, y: *y, z: fr::one(), t: fr::mul(x, y) }
}

/// Not the result of an exceptional addition: $Z \ne 0$.
pub fn valid(p: &Point) -> bool {
    !fr::is_zero(&p.z)
}

/// $P + Q$ (`add-2008-hwcd`); `INVALID` when $Z_3 = 0$.
pub fn add(p: &Point, q: &Point) -> Point {
    let a = fr::mul(&p.x, &q.x);
    let b = fr::mul(&p.y, &q.y);
    let c = fr::mul(&D, &fr::mul(&p.t, &q.t));
    let d = fr::mul(&p.z, &q.z);
    let e = fr::sub(&fr::mul(&fr::add(&p.x, &p.y), &fr::add(&q.x, &q.y)), &fr::add(&a, &b));
    let f = fr::sub(&d, &c);
    let g = fr::add(&d, &c);
    let h = fr::sub(&b, &fr::mul(&A, &a));
    let z3 = fr::mul(&f, &g);
    if fr::is_zero(&z3) {
        INVALID
    } else {
        Point { x: fr::mul(&e, &f), y: fr::mul(&g, &h), z: z3, t: fr::mul(&e, &h) }
    }
}

/// $-P$.
pub fn neg(p: &Point) -> Point {
    Point { x: fr::neg(&p.x), y: p.y, z: p.z, t: fr::neg(&p.t) }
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
        && fr::eq(&fr::mul(&p.x, &q.z), &fr::mul(&q.x, &p.z))
        && fr::eq(&fr::mul(&p.y, &q.z), &fr::mul(&q.y, &p.z))
}

/// $P$ is the neutral element.
pub fn is_zero(p: &Point) -> bool {
    eq(p, &ZERO)
}

/// The affine coordinates $(X/Z, Y/Z)$ (Fermat inversion; $Z = 0$ gives $(0, 0)$, as jam-lean).
pub fn to_affine(p: &Point) -> (Fr, Fr) {
    let zi = fr::inv(&p.z);
    (fr::mul(&p.x, &zi), fr::mul(&p.y, &zi))
}
