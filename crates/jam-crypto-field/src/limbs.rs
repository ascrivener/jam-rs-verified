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

/// Bit `i` of $a$ (for $i < 64N$).
pub fn bit_n<const N: usize>(a: &[u64; N], i: usize) -> u64 {
    (a[i / 64] >> (i % 64)) & 1
}

/// $2a + c$ for a bit $c$: the low $N$ limbs and the bit shifted out.
pub fn shl1_n<const N: usize>(a: &[u64; N], c: u64) -> ([u64; N], u64) {
    let mut r = [0u64; N];
    let mut cin = c;
    let mut i = 0;
    while i < N {
        // the shifted limb is even, so adding the incoming bit cannot overflow
        r[i] = (a[i] << 1) + cin;
        cin = a[i] >> 63;
        i += 1;
    }
    (r, cin)
}

/// $\lfloor \log_2 a \rfloor$, the index of the top set bit; 0 for $a = 0$ (as Lean's `Nat.log2`).
pub fn log2_n<const N: usize>(a: &[u64; N]) -> usize {
    let mut i = 64 * N;
    while i > 0 {
        i -= 1;
        if bit_n(a, i) == 1 {
            return i;
        }
    }
    0
}

/// $a = 0$.
pub fn is_zero_n<const N: usize>(a: &[u64; N]) -> bool {
    let mut i = 0;
    while i < N {
        if a[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// $(\lfloor a / b \rfloor, a \bmod b)$ by shift-and-subtract long division, one bit at a time
/// from the top: the remainder takes the next bit of $a$, and the quotient the next quotient bit.
/// Requires $b \neq 0$ and $2b \le 2^{64N}$ (so the shifted remainder never overflows).
pub fn divmod_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], [u64; N]) {
    let mut q = [0u64; N];
    let mut r = [0u64; N];
    let mut i = 64 * N;
    while i > 0 {
        i -= 1;
        let (r2, _) = shl1_n(&r, bit_n(a, i));
        if lt_n(&r2, b) {
            r = r2;
            q = shl1_n(&q, 0).0;
        } else {
            r = sub_n(&r2, b).0;
            q = shl1_n(&q, 1).0;
        }
    }
    (q, r)
}
