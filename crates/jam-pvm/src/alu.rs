//! Register arithmetic of GP v0.8.1 §A.5: one function per row of the mutation tables, giving the
//! written register value from the operand register values. Mirrors jam-lean's `PVM.Exec.*Alu`
//! (`threeRegAlu`, `twoRegImmAlu`, `twoRegAlu`), whose formulas are over $\mathbb{N}$ and $\mathbb{Z}$; the
//! Rust works on `u64` (and `i64`/`u128`/`i128` where the paper's formula is signed or wide).
//!
//! The 64-bit rows of §A.5.13 (three registers). Each refines `PVM.Exec.threeRegAlu op a b d` for
//! its `op`; `a`, `b` are $\varphi_A$, $\varphi_B$ and `d` is $\varphi_D$ (used only by `cmov_*`).

/// $\mathcal{Z}_8$: the signed reading of a register.
fn s64(a: u64) -> i64 {
    a as i64
}

/// `add_64`: $(\varphi_A + \varphi_B) \bmod 2^{64}$.
pub fn add_64(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

/// `sub_64`: $(\varphi_A + 2^{64} - \varphi_B) \bmod 2^{64}$.
pub fn sub_64(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b)
}

/// `mul_64`: $(\varphi_A \cdot \varphi_B) \bmod 2^{64}$.
pub fn mul_64(a: u64, b: u64) -> u64 {
    a.wrapping_mul(b)
}

/// `div_u_64`: $2^{64} - 1$ if $\varphi_B = 0$, else $\lfloor \varphi_A \div \varphi_B \rfloor$.
pub fn div_u_64(a: u64, b: u64) -> u64 {
    if b == 0 {
        u64::MAX
    } else {
        a / b
    }
}

/// `div_s_64`: $2^{64} - 1$ if $\varphi_B = 0$; $\varphi_A$ on overflow ($\mathcal{Z}(\varphi_A) = -2^{63}$,
/// $\mathcal{Z}(\varphi_B) = -1$); else $\mathcal{Z}^{-1}(\text{rtz}(\mathcal{Z}(\varphi_A) \div \mathcal{Z}(\varphi_B)))$.
pub fn div_s_64(a: u64, b: u64) -> u64 {
    if b == 0 {
        u64::MAX
    } else if a == 1u64 << 63 && b == u64::MAX {
        a
    } else {
        (s64(a) / s64(b)) as u64
    }
}

/// `rem_u_64`: $\varphi_A$ if $\varphi_B = 0$, else $\varphi_A \bmod \varphi_B$.
pub fn rem_u_64(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        a % b
    }
}

/// `rem_s_64`: 0 on overflow, else $\mathcal{Z}^{-1}(\text{smod}(\mathcal{Z}(\varphi_A), \mathcal{Z}(\varphi_B)))$ (with
/// $\text{smod}(a, 0) = a$).
pub fn rem_s_64(a: u64, b: u64) -> u64 {
    if a == 1u64 << 63 && b == u64::MAX {
        0
    } else if b == 0 {
        a
    } else {
        (s64(a) % s64(b)) as u64
    }
}

/// `shlo_l_64`: $(\varphi_A \cdot 2^{\varphi_B \bmod 64}) \bmod 2^{64}$.
pub fn shlo_l_64(a: u64, b: u64) -> u64 {
    a << (b % 64)
}

/// `shlo_r_64`: $\lfloor \varphi_A \div 2^{\varphi_B \bmod 64} \rfloor$.
pub fn shlo_r_64(a: u64, b: u64) -> u64 {
    a >> (b % 64)
}

/// `shar_r_64`: $\mathcal{Z}^{-1}(\lfloor \mathcal{Z}(\varphi_A) \div 2^{\varphi_B \bmod 64} \rfloor)$.
pub fn shar_r_64(a: u64, b: u64) -> u64 {
    (s64(a) >> (b % 64)) as u64
}

/// `and`.
pub fn and(a: u64, b: u64) -> u64 {
    a & b
}

/// `xor`.
pub fn xor(a: u64, b: u64) -> u64 {
    a ^ b
}

/// `or`.
pub fn or(a: u64, b: u64) -> u64 {
    a | b
}

/// `and_inv`: $\varphi_A \wedge \neg \varphi_B$ bitwise.
pub fn and_inv(a: u64, b: u64) -> u64 {
    a & !b
}

/// `or_inv`: $\varphi_A \vee \neg \varphi_B$ bitwise.
pub fn or_inv(a: u64, b: u64) -> u64 {
    a | !b
}

/// `xnor`: $\neg(\varphi_A \oplus \varphi_B)$ bitwise.
pub fn xnor(a: u64, b: u64) -> u64 {
    !(a ^ b)
}

/// `mul_upper_s_s`: $\mathcal{Z}^{-1}(\lfloor \mathcal{Z}(\varphi_A) \cdot \mathcal{Z}(\varphi_B) \div 2^{64} \rfloor)$.
pub fn mul_upper_s_s(a: u64, b: u64) -> u64 {
    ((s64(a) as i128 * s64(b) as i128) >> 64) as u64
}

/// `mul_upper_u_u`: $\lfloor \varphi_A \cdot \varphi_B \div 2^{64} \rfloor$.
pub fn mul_upper_u_u(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) >> 64) as u64
}

/// `mul_upper_s_u`: $\mathcal{Z}^{-1}(\lfloor \mathcal{Z}(\varphi_A) \cdot \varphi_B \div 2^{64} \rfloor)$.
pub fn mul_upper_s_u(a: u64, b: u64) -> u64 {
    ((s64(a) as i128 * b as i128) >> 64) as u64
}

/// `set_lt_u`: $\varphi_A < \varphi_B$.
pub fn set_lt_u(a: u64, b: u64) -> u64 {
    if a < b {
        1
    } else {
        0
    }
}

/// `set_lt_s`: $\mathcal{Z}(\varphi_A) < \mathcal{Z}(\varphi_B)$.
pub fn set_lt_s(a: u64, b: u64) -> u64 {
    if s64(a) < s64(b) {
        1
    } else {
        0
    }
}

/// `cmov_iz`: $\varphi_A$ if $\varphi_B = 0$, else $\varphi_D$.
pub fn cmov_iz(a: u64, b: u64, d: u64) -> u64 {
    if b == 0 {
        a
    } else {
        d
    }
}

/// `cmov_nz`: $\varphi_A$ if $\varphi_B \ne 0$, else $\varphi_D$.
pub fn cmov_nz(a: u64, b: u64, d: u64) -> u64 {
    if b != 0 {
        a
    } else {
        d
    }
}

/// `rot_l_64`: $\varphi_A$ rotated left by $\varphi_B \bmod 64$.
pub fn rot_l_64(a: u64, b: u64) -> u64 {
    a.rotate_left((b % 64) as u32)
}

/// `rot_r_64`: $\varphi_A$ rotated right by $\varphi_B \bmod 64$.
pub fn rot_r_64(a: u64, b: u64) -> u64 {
    a.rotate_right((b % 64) as u32)
}

/// `max`: the signed maximum.
pub fn max(a: u64, b: u64) -> u64 {
    if s64(a) < s64(b) {
        b
    } else {
        a
    }
}

/// `max_u`: the unsigned maximum.
pub fn max_u(a: u64, b: u64) -> u64 {
    if a < b {
        b
    } else {
        a
    }
}

/// `min`: the signed minimum.
pub fn min(a: u64, b: u64) -> u64 {
    if s64(a) < s64(b) {
        a
    } else {
        b
    }
}

/// `min_u`: the unsigned minimum.
pub fn min_u(a: u64, b: u64) -> u64 {
    if a < b {
        a
    } else {
        b
    }
}
