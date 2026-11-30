//! The radix-2 NTT and interpolation over $\mathbb{F}_r$ (jam-lean `Ring.ntt`, `Ring.interpolate`,
//! `Ring.omega`, `Ring.bitrev`), loop for loop.

use crate::field;
use jam_crypto_field::fr::{self, Fr};
use jam_crypto_field::limbs;

/// $\lfloor \log_2 n \rfloor$ (0 for 0), as Lean's `Nat.log2`.
pub fn log2(n: usize) -> usize {
    let mut r = 0;
    let mut v = n;
    while v >= 2 {
        v /= 2;
        r += 1;
    }
    r
}

/// Reverses the low `bits` bits of `i`.
pub fn bitrev(bits: usize, i: usize) -> usize {
    let mut r = 0;
    let mut v = i;
    let mut k = 0;
    while k < bits {
        r = 2 * r + v % 2;
        v /= 2;
        k += 1;
    }
    r
}

/// $x^e$ for a machine-word exponent.
pub fn pow_u64(a: &Fr, e: u64) -> Fr {
    fr::pow(a, &[e, 0, 0, 0])
}

/// The element $n$.
pub fn of_usize(n: usize) -> Fr {
    fr::from_u64(n as u64)
}

/// The in-place radix-2 NTT of a power-of-two-sized vector with root `w`.
pub fn ntt(a: &[Fr], w: &Fr) -> Vec<Fr> {
    let n = a.len();
    let bits = log2(n);
    let mut v: Vec<Fr> = Vec::new();
    let mut i0 = 0;
    while i0 < n {
        v.push(a[i0]);
        i0 += 1;
    }
    let mut i = 0;
    while i < n {
        let j = bitrev(bits, i);
        if i < j && j < n {
            let tmp = v[i];
            v[i] = v[j];
            v[j] = tmp;
        }
        i += 1;
    }
    let mut len: usize = 2;
    let mut stage = 0;
    while stage < bits {
        let wl = pow_u64(w, (n / len) as u64);
        let half = len / 2;
        let mut tw: Vec<Fr> = Vec::new();
        let mut t = fr::one();
        let mut q = 0;
        while q < half {
            tw.push(t);
            t = fr::mul(&t, &wl);
            q += 1;
        }
        let mut s = 0;
        while s < n / len {
            let base = s * len;
            let mut k = 0;
            while k < half {
                let u = v[base + k];
                let x = fr::mul(&v[base + k + half], &tw[k]);
                v[base + k] = fr::add(&u, &x);
                v[base + k + half] = fr::sub(&u, &x);
                k += 1;
            }
            s += 1;
        }
        len *= 2;
        stage += 1;
    }
    v
}

/// A primitive $N$-th root of unity, $7^{(r-1)/N}$ (jam-lean `Ring.omega`).
pub fn omega(dom: usize) -> Fr {
    let rm1 = limbs::sub_n(&fr::modulus(), &[1, 0, 0, 0]).0;
    let (q, _) = limbs::divmod_n(&rm1, &[dom as u64, 0, 0, 0]);
    fr::pow(&field::generator(), &q)
}

/// The coefficients of the polynomial of degree $< N$ taking value `evals[i]` at $\omega^i$.
pub fn interpolate(evals: &[Fr]) -> Vec<Fr> {
    let n = evals.len();
    let ninv = fr::inv_euclid(&of_usize(n));
    let c = ntt(evals, &fr::inv_euclid(&omega(n)));
    let mut out: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(fr::mul(&c[i], &ninv));
        i += 1;
    }
    out
}
