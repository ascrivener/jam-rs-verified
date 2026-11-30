//! G1 of BLS12-381: $y^2 = x^3 + 4$ over $\mathbb{F}_q$, affine and Jacobian points, with jam-lean's
//! formulas (`JamCrypto.G1`) operation for operation.

use jam_crypto_field::fq::{self, Fq};
use jam_crypto_field::limbs;

/// An affine point; `inf` is the identity (then $x = y = 0$).
#[derive(Clone, Copy)]
pub struct Aff {
    pub x: Fq,
    pub y: Fq,
    pub inf: bool,
}

/// A Jacobian point $(X : Y : Z)$ for $(X/Z^2, Y/Z^3)$; $Z = 0$ is the identity.
#[derive(Clone, Copy)]
pub struct Jac {
    pub x: Fq,
    pub y: Fq,
    pub z: Fq,
}

/// The identity $(1 : 1 : 0)$.
pub fn jac_zero() -> Jac {
    Jac { x: fq::one(), y: fq::one(), z: fq::zero() }
}

pub fn aff_to_jac(p: &Aff) -> Jac {
    if p.inf {
        jac_zero()
    } else {
        Jac { x: p.x, y: p.y, z: fq::one() }
    }
}

/// $y^2 = x^3 + 4$ (or the identity).
pub fn on_curve(p: &Aff) -> bool {
    p.inf || fq::eq(&fq::sq(&p.y), &fq::add(&fq::mul(&fq::sq(&p.x), &p.x), &fq::from_u64(4)))
}

/// Doubling (dbl-2009-l, $a = 0$).
pub fn dbl(p: &Jac) -> Jac {
    if fq::is_zero(&p.z) || fq::is_zero(&p.y) {
        return jac_zero();
    }
    let a = fq::sq(&p.x);
    let b = fq::sq(&p.y);
    let c = fq::sq(&b);
    let t = fq::add(&p.x, &b);
    let d0 = fq::sub(&fq::sub(&fq::sq(&t), &a), &c);
    let d = fq::add(&d0, &d0);
    let e = fq::add(&fq::add(&a, &a), &a);
    let f = fq::sq(&e);
    let x3 = fq::sub(&f, &fq::add(&d, &d));
    let c2 = fq::add(&c, &c);
    let c4 = fq::add(&c2, &c2);
    let c8 = fq::add(&c4, &c4);
    let y3 = fq::sub(&fq::mul(&e, &fq::sub(&d, &x3)), &c8);
    let z3 = fq::mul(&fq::add(&p.y, &p.y), &p.z);
    Jac { x: x3, y: y3, z: z3 }
}

/// Mixed addition $p + q$, $q$ affine (madd-2007-bl).
pub fn add_mixed(p: &Jac, q: &Aff) -> Jac {
    if q.inf {
        return *p;
    }
    if fq::is_zero(&p.z) {
        return aff_to_jac(q);
    }
    let z1z1 = fq::sq(&p.z);
    let u2 = fq::mul(&q.x, &z1z1);
    let s2 = fq::mul(&fq::mul(&q.y, &p.z), &z1z1);
    let h = fq::sub(&u2, &p.x);
    let r0 = fq::sub(&s2, &p.y);
    let r = fq::add(&r0, &r0);
    if fq::is_zero(&h) {
        if fq::is_zero(&r) {
            return dbl(p);
        }
        return jac_zero();
    }
    let hh = fq::sq(&h);
    let hh2 = fq::add(&hh, &hh);
    let i = fq::add(&hh2, &hh2);
    let j = fq::mul(&h, &i);
    let v = fq::mul(&p.x, &i);
    let x3 = fq::sub(&fq::sub(&fq::sq(&r), &j), &fq::add(&v, &v));
    let yj = fq::mul(&p.y, &j);
    let y3 = fq::sub(&fq::mul(&r, &fq::sub(&v, &x3)), &fq::add(&yj, &yj));
    let z3 = fq::sub(&fq::sub(&fq::sq(&fq::add(&p.z, &h)), &z1z1), &hh);
    Jac { x: x3, y: y3, z: z3 }
}

/// Addition of Jacobian points (add-2007-bl).
pub fn add_j(p: &Jac, q: &Jac) -> Jac {
    if fq::is_zero(&p.z) {
        return *q;
    }
    if fq::is_zero(&q.z) {
        return *p;
    }
    let z1z1 = fq::sq(&p.z);
    let z2z2 = fq::sq(&q.z);
    let u1 = fq::mul(&p.x, &z2z2);
    let u2 = fq::mul(&q.x, &z1z1);
    let s1 = fq::mul(&fq::mul(&p.y, &q.z), &z2z2);
    let s2 = fq::mul(&fq::mul(&q.y, &p.z), &z1z1);
    let h = fq::sub(&u2, &u1);
    let r0 = fq::sub(&s2, &s1);
    let r = fq::add(&r0, &r0);
    if fq::is_zero(&h) {
        if fq::is_zero(&r) {
            return dbl(p);
        }
        return jac_zero();
    }
    let i = fq::sq(&fq::add(&h, &h));
    let j = fq::mul(&h, &i);
    let v = fq::mul(&u1, &i);
    let x3 = fq::sub(&fq::sub(&fq::sq(&r), &j), &fq::add(&v, &v));
    let sj = fq::mul(&s1, &j);
    let y3 = fq::sub(&fq::mul(&r, &fq::sub(&v, &x3)), &fq::add(&sj, &sj));
    let z3 = fq::mul(&fq::sub(&fq::sub(&fq::sq(&fq::add(&p.z, &q.z)), &z1z1), &z2z2), &h);
    Jac { x: x3, y: y3, z: z3 }
}

pub fn neg_j(p: &Jac) -> Jac {
    Jac { x: p.x, y: fq::neg(&p.y), z: p.z }
}

/// $(X/Z^2, Y/Z^3)$, or the identity for $Z = 0$.
pub fn to_aff(p: &Jac) -> Aff {
    if fq::is_zero(&p.z) {
        return Aff { x: fq::zero(), y: fq::zero(), inf: true };
    }
    let zi = fq::inv_euclid(&p.z);
    let zi2 = fq::sq(&zi);
    Aff { x: fq::mul(&p.x, &zi2), y: fq::mul(&p.y, &fq::mul(&zi2, &zi)), inf: false }
}

/// $[k]p$ by double-and-add from the top bit, as jam-lean's `G1.smul`.
pub fn smul<const K: usize>(p: &Jac, k: &[u64; K]) -> Jac {
    let n = limbs::log2_n(k) + 1;
    let mut acc = jac_zero();
    let mut i = 0;
    while i < n {
        acc = dbl(&acc);
        if limbs::bit_n(k, n - 1 - i) == 1 {
            acc = add_j(&acc, p);
        }
        i += 1;
    }
    acc
}

/// In the prime-order subgroup: $[r]p$ is the identity ($r$ = BLS12-381's scalar field order).
pub fn in_subgroup(p: &Aff) -> bool {
    p.inf || fq::is_zero(&smul(&aff_to_jac(p), &jam_crypto_field::fr::modulus()).z)
}

/// The identity as an affine point.
pub fn aff_inf() -> Aff {
    Aff { x: fq::zero(), y: fq::zero(), inf: true }
}

/// The 48 octets at `off` with the three flag bits of the first cleared, as limbs.
fn coord_masked(bs: &[u8], off: usize) -> [u64; 6] {
    let mut buf = [0u8; 48];
    let mut i = 0;
    while i < 48 {
        buf[i] = bs[off + i];
        i += 1;
    }
    buf[0] &= 0x1f;
    jam_crypto_field::mont::limbs_from_be(&buf, 0)
}

/// The uncompressed 96-octet zcash encoding at `off` (jam-lean `G1.decodeUncompressed`): on the
/// curve, no subgroup check.
pub fn decode_uncompressed(bs: &[u8], off: usize) -> Option<Aff> {
    if bs.len() < 96 || off > bs.len() - 96 {
        return None;
    }
    let b0 = bs[off];
    if b0 & 0x80 != 0 {
        return None;
    }
    let x = coord_masked(bs, off);
    let y: [u64; 6] = jam_crypto_field::mont::limbs_from_be(bs, off + 48);
    if b0 & 0x40 != 0 {
        if limbs::is_zero_n(&x) && limbs::is_zero_n(&y) {
            return Some(aff_inf());
        }
        return None;
    }
    if !fq::is_canonical(&x) || !fq::is_canonical(&y) {
        return None;
    }
    let p = Aff { x: fq::from_int(&x), y: fq::from_int(&y), inf: false };
    if on_curve(&p) {
        Some(p)
    } else {
        None
    }
}

/// The uncompressed 96-octet zcash encoding (jam-lean `G1.encodeUncompressed`).
pub fn encode_uncompressed(p: &Aff) -> [u8; 96] {
    let mut out = [0u8; 96];
    if p.inf {
        out[0] = 0x40;
        return out;
    }
    let xb = fq::to_be(&p.x);
    let yb = fq::to_be(&p.y);
    let mut i = 0;
    while i < 48 {
        out[i] = xb[i];
        out[48 + i] = yb[i];
        i += 1;
    }
    out
}

/// The compressed 48-octet zcash encoding (jam-lean `G1.compress`).
pub fn compress(p: &Aff) -> [u8; 48] {
    if p.inf {
        let mut out = [0u8; 48];
        out[0] = 0xc0;
        return out;
    }
    let mut out = fq::to_be(&p.x);
    let flags: u8 = if fq::gt_half(&p.y) { 0xa0 } else { 0x80 };
    out[0] |= flags;
    out
}

/// The compressed encoding, decoded and checked to be in G1 (jam-lean `G1.decompress`).
pub fn decompress(bs: &[u8]) -> Option<Aff> {
    if bs.len() != 48 {
        return None;
    }
    let b0 = bs[0];
    if b0 & 0x80 == 0 {
        return None;
    }
    let inf = b0 & 0x40 != 0;
    let big = b0 & 0x20 != 0;
    let x = coord_masked(bs, 0);
    if inf {
        if big || !limbs::is_zero_n(&x) {
            return None;
        }
        return Some(aff_inf());
    }
    if !fq::is_canonical(&x) {
        return None;
    }
    let xe = fq::from_int(&x);
    let y2 = fq::add(&fq::mul(&fq::sq(&xe), &xe), &fq::from_u64(4));
    let y0 = fq::sqrt_candidate(&y2);
    if !fq::eq(&fq::sq(&y0), &y2) {
        return None;
    }
    let y = if fq::gt_half(&y0) == big { y0 } else { fq::neg(&y0) };
    let p = Aff { x: xe, y, inf: false };
    if in_subgroup(&p) {
        Some(p)
    } else {
        None
    }
}

/// Bits of the scalars in `msm`: scalars are below $2^{255}$ (elements of $\mathbb{F}_r$).
pub const SCALAR_BITS: usize = 255;

/// The window width minimising $\lceil b/c \rceil \cdot (n + 2^{c+1})$ additions over
/// $c \in [2, 17)$ (jam-lean `G1.window`; 1 if none beats $b \cdot (n + 4)$).
pub fn window(n: usize) -> usize {
    let mut best = 1;
    let mut best_cost = SCALAR_BITS * (n + 4);
    let mut c = 2;
    while c < 17 {
        let cost = ((SCALAR_BITS + c - 1) / c) * (n + (1usize << (c + 1)));
        if cost < best_cost {
            best = c;
            best_cost = cost;
        }
        c += 1;
    }
    best
}

/// The `c`-bit window of the scalar `k` (limbs) starting at bit `lo`: $(k \gg lo) \mathbin{\&} (2^c - 1)$.
fn window_digit(k: &[u64; 4], lo: usize, c: usize) -> usize {
    let mut d = 0usize;
    let mut b = 0;
    while b < c {
        if lo + b < 256 && limbs::bit_n(k, lo + b) == 1 {
            d += 1usize << b;
        }
        b += 1;
    }
    d
}

/// $\sum_i k_i P_i$ by Pippenger's bucket method, as jam-lean's `G1.msm`: windows of `window(n)` bits
/// from the top, buckets per digit, running sums. Extra points or scalars are ignored.
pub fn msm(points: &[Aff], scalars: &[[u64; 4]]) -> Jac {
    let n = if points.len() < scalars.len() { points.len() } else { scalars.len() };
    let c = window(n);
    let nw = (SCALAR_BITS + c - 1) / c;
    let nb = 1usize << c;
    let mut acc = jac_zero();
    let mut wi = 0;
    while wi < nw {
        let w = nw - 1 - wi;
        let mut s = 0;
        while s < c {
            acc = dbl(&acc);
            s += 1;
        }
        let mut buckets: Vec<Jac> = Vec::new();
        let mut t = 0;
        while t < nb {
            buckets.push(jac_zero());
            t += 1;
        }
        let mut i = 0;
        while i < n {
            let d = window_digit(&scalars[i], w * c, c);
            if d != 0 {
                buckets[d] = add_mixed(&buckets[d], &points[i]);
            }
            i += 1;
        }
        let mut running = jac_zero();
        let mut sum = jac_zero();
        let mut k = 0;
        while k < nb - 1 {
            let d = nb - 1 - k;
            running = add_j(&running, &buckets[d]);
            sum = add_j(&sum, &running);
            k += 1;
        }
        acc = add_j(&acc, &sum);
        wi += 1;
    }
    acc
}
