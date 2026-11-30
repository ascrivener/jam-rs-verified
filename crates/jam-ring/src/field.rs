//! $\mathbb{F}_r$ helpers of the ring code (jam-lean `JamCrypto.Fr`), on top of
//! `jam_crypto_field::fr`.

use jam_crypto_field::fr::{self, Fr};

/// $T = (r - 1) / 2^{32}$ (limbs).
pub const T: [u64; 4] = [0xfffe5bfeffffffff, 0x09a1d80553bda402, 0x299d7d483339d808, 0x0000000073eda753];

/// $(T - 1) / 2$ (limbs).
pub const T_M1_HALF: [u64; 4] = [0x7fff2dff7fffffff, 0x04d0ec02a9ded201, 0x94cebea4199cec04, 0x0000000039f6d3a9];

/// The 2-adicity $S = 32$ of $r - 1$.
pub const S: usize = 32;

/// The multiplicative generator 7 (jam-lean `Fr.generator`).
pub fn generator() -> Fr {
    fr::from_u64(7)
}

/// $7^T$, a primitive $2^{32}$-th root of unity (jam-lean `Fr.rootOfUnity`).
pub fn root_of_unity() -> Fr {
    fr::pow(&generator(), &T)
}

/// A square root, if any: jam-lean's `Fr.sqrt?` (Tonelli–Shanks) step for step.
pub fn sqrt(a: &Fr) -> Option<Fr> {
    if fr::is_zero(a) {
        return Some(fr::zero());
    }
    let one = fr::one();
    let w = fr::pow(a, &T_M1_HALF);
    let mut x = fr::mul(a, &w);
    let mut t = fr::mul(&x, &w);
    let mut m: usize = S;
    let mut c = root_of_unity();
    let mut it = 0;
    while it < S + 1 {
        if !fr::eq(&t, &one) {
            let mut i: usize = 0;
            let mut tt = t;
            let mut k = 0;
            while k < m {
                if !fr::eq(&tt, &one) {
                    tt = fr::sq(&tt);
                    i += 1;
                }
                k += 1;
            }
            if i < m {
                let mut b = c;
                let mut j = 0;
                while j < m - i - 1 {
                    b = fr::sq(&b);
                    j += 1;
                }
                m = i;
                c = fr::sq(&b);
                t = fr::mul(&t, &c);
                x = fr::mul(&x, &b);
            }
        }
        it += 1;
    }
    if fr::eq(&fr::sq(&x), a) {
        Some(x)
    } else {
        None
    }
}

/// Batch inversion (Montgomery's trick); zero entries map to zero (jam-lean `Fr.batchInv`).
pub fn batch_inv(xs: &[Fr]) -> Vec<Fr> {
    let n = xs.len();
    let mut pre: Vec<Fr> = Vec::new();
    let mut acc = fr::one();
    let mut i = 0;
    while i < n {
        pre.push(acc);
        if !fr::is_zero(&xs[i]) {
            acc = fr::mul(&acc, &xs[i]);
        }
        i += 1;
    }
    let mut inv = fr::inv_euclid(&acc);
    let mut out: Vec<Fr> = Vec::new();
    let mut j = 0;
    while j < n {
        out.push(fr::zero());
        j += 1;
    }
    let mut k = 0;
    while k < n {
        let i = n - 1 - k;
        if !fr::is_zero(&xs[i]) {
            out[i] = fr::mul(&inv, &pre[i]);
            inv = fr::mul(&inv, &xs[i]);
        }
        k += 1;
    }
    out
}
