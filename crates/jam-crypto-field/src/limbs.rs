//! Multi-precision arithmetic on `N` little-endian 64-bit limbs, and Montgomery arithmetic modulo
//! an odd `p < 2^(64N)`. Generic over `N`; instantiated at 4 (𝔽_r) and 6 (𝔽_q).
//!
//! The value of `a: [u64; N]` is $\sum_i a_i \cdot 2^{64 i}$ (`Bridge.limbsVal` in Lean).
//! Products are formed in `u128`: $(2^{64}-1)^2 + 2 (2^{64}-1) = 2^{128} - 1$, so no step overflows.

/// $a + b + c$ as (low limb, carry).
pub fn adc(a: u64, b: u64, c: u64) -> (u64, u64) {
    let t = (a as u128) + (b as u128) + (c as u128);
    (t as u64, (t >> 64) as u64)
}

/// $\mathit{acc} + a \cdot b + c$ as (low limb, high limb).
pub fn mac(acc: u64, a: u64, b: u64, c: u64) -> (u64, u64) {
    let t = (acc as u128) + (a as u128) * (b as u128) + (c as u128);
    (t as u64, (t >> 64) as u64)
}

/// $a - b - w$ for a borrow $w \le 1$, as (low limb, borrow out ∈ {0, 1}).
pub fn sbb(a: u64, b: u64, w: u64) -> (u64, u64) {
    let bw = (b as u128) + (w as u128);
    let aa = a as u128;
    if aa >= bw {
        ((aa - bw) as u64, 0)
    } else {
        ((aa + 18446744073709551616 - bw) as u64, 1)
    }
}

/// $a + b$: the low $N$ limbs and the carry out.
pub fn add_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut r = [0u64; N];
    let mut c = 0u64;
    let mut i = 0;
    while i < N {
        let (lo, hi) = adc(a[i], b[i], c);
        r[i] = lo;
        c = hi;
        i += 1;
    }
    (r, c)
}

/// $a - b$: the low $N$ limbs ($a - b \bmod 2^{64N}$) and the borrow out (1 iff $a < b$).
pub fn sub_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut r = [0u64; N];
    let mut w = 0u64;
    let mut i = 0;
    while i < N {
        let (lo, bo) = sbb(a[i], b[i], w);
        r[i] = lo;
        w = bo;
        i += 1;
    }
    (r, w)
}

/// $a < b$.
pub fn lt_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let (_, w) = sub_n(a, b);
    w == 1
}

/// $a = b$.
pub fn eq_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let mut i = 0;
    while i < N {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// $(a + b) \bmod p$ for $a, b < p$.
pub fn add_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let (s, c) = add_n(a, b);
    let (d, w) = sub_n(&s, p);
    if c == 1 || w == 0 {
        d
    } else {
        s
    }
}

/// $(a - b) \bmod p$ for $a, b < p$.
pub fn sub_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let (d, w) = sub_n(a, b);
    if w == 1 {
        let (s, _) = add_n(&d, p);
        s
    } else {
        d
    }
}

/// One row of the Montgomery product: $t + a_i \cdot b$, where $t$ is the limbs `t` plus `tn` at
/// weight $2^{64N}$. Returns the low $N$ limbs and the two limbs above them.
fn mul_row<const N: usize>(t: [u64; N], tn: u64, ai: u64, b: &[u64; N]) -> ([u64; N], u64, u64) {
    let mut t = t;
    let mut c = 0u64;
    let mut j = 0;
    while j < N {
        let (lo, hi) = mac(t[j], ai, b[j], c);
        t[j] = lo;
        c = hi;
        j += 1;
    }
    let (tn0, tn1) = adc(tn, c, 0);
    (t, tn0, tn1)
}

/// Limbs $1..N$ of a reduction row: $t_j + m \cdot p_j + c$ goes to limb $j - 1$. Returns the
/// shifted limbs and the carry out.
fn red_loop<const N: usize>(t: [u64; N], m: u64, p: &[u64; N], c0: u64) -> ([u64; N], u64) {
    let mut t = t;
    let mut c = c0;
    let mut j = 1;
    while j < N {
        let (lo, hi) = mac(t[j], m, p[j], c);
        t[j - 1] = lo;
        c = hi;
        j += 1;
    }
    (t, c)
}

/// One reduction row: $(t + m \cdot p) / 2^{64}$ with $m = t_0 \cdot (-p^{-1}) \bmod 2^{64}$, where
/// $t$ is the limbs `t`, plus `tn` at weight $2^{64N}$ and `tn1` at $2^{64(N+1)}$. Returns the low
/// $N$ limbs and the limb above them (at most 1).
fn red_row<const N: usize>(t: [u64; N], tn: u64, tn1: u64, p: &[u64; N], ninv: u64) -> ([u64; N], u64) {
    let m = t[0].wrapping_mul(ninv);
    let (_, c0) = mac(t[0], m, p[0], 0);
    let (t1, c) = red_loop(t, m, p, c0);
    let mut t2 = t1;
    let (lo, hi) = adc(tn, c, 0);
    t2[N - 1] = lo;
    (t2, tn1 + hi)
}

/// The Montgomery product $a \cdot b \cdot 2^{-64N} \bmod p$ for $a, b < p$, $p$ odd,
/// `ninv` $= -p^{-1} \bmod 2^{64}$ (CIOS).
pub fn mont_mul<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N], ninv: u64) -> [u64; N] {
    let mut t = [0u64; N];
    let mut tn = 0u64;
    let mut i = 0;
    while i < N {
        let (t1, tn0, tn1) = mul_row(t, tn, a[i], b);
        let (t2, tn2) = red_row(t1, tn0, tn1, p, ninv);
        t = t2;
        tn = tn2;
        i += 1;
    }
    let (d, w) = sub_n(&t, p);
    if tn == 1 || w == 0 {
        d
    } else {
        t
    }
}
