//! Register arithmetic of GP v0.8.1 §A.5: one function per row of the mutation tables, giving the
//! written register value from the operand register values. Mirrors jam-lean's `PVM.Exec.*Alu`
//! (`threeRegAlu`, `twoRegImmAlu`, `twoRegAlu`), whose formulas are over $\mathbb{N}$ and $\mathbb{Z}$; the
//! Rust works on `u64` (and `i64`/`u128`/`i128` where the paper's formula is signed or wide).
//!
//! The 64-bit rows of §A.5.13 (three registers). Each refines `PVM.Exec.threeRegAlu op a b d` for
//! its `op`; `a`, `b` are $\varphi_A$, $\varphi_B$ and `d` is $\varphi_D$ (used only by `cmov_*`).

use crate::instr::{ThreeRegOp, TwoRegImmOp};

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

// The 32-bit rows of §A.5.13. Each operates on the low 32 bits of its operands and sign-extends
// the 32-bit result with $\mathcal{X}_4$ (`crate::operands::sext(4, _)`), except where the paper writes
// $\mathcal{Z}_8^{-1}$ of a signed 32-bit value.

/// $\mathcal{Z}_4(x \bmod 2^{32})$: the signed reading of the low 32 bits.
fn s32(a: u64) -> i32 {
    a as u32 as i32
}

/// $\mathcal{Z}_8^{-1}$ of a signed 32-bit value.
fn u64_of_i32(x: i32) -> u64 {
    x as i64 as u64
}

/// `add_32`: $\mathcal{X}_4((\varphi_A + \varphi_B) \bmod 2^{32})$.
pub fn add_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, (a as u32).wrapping_add(b as u32) as u64)
}

/// `sub_32`: $\mathcal{X}_4((\varphi_A + 2^{32} - (\varphi_B \bmod 2^{32})) \bmod 2^{32})$.
pub fn sub_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, (a as u32).wrapping_sub(b as u32) as u64)
}

/// `mul_32`: $\mathcal{X}_4((\varphi_A \cdot \varphi_B) \bmod 2^{32})$.
pub fn mul_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, (a as u32).wrapping_mul(b as u32) as u64)
}

/// `div_u_32`: $2^{64} - 1$ if $\varphi_B \bmod 2^{32} = 0$, else
/// $\mathcal{X}_4(\lfloor (\varphi_A \bmod 2^{32}) \div (\varphi_B \bmod 2^{32}) \rfloor)$.
pub fn div_u_32(a: u64, b: u64) -> u64 {
    let (x, y) = (a as u32, b as u32);
    if y == 0 {
        u64::MAX
    } else {
        crate::operands::sext(4, (x / y) as u64)
    }
}

/// `div_s_32`: with $a' = \mathcal{Z}_4(\varphi_A \bmod 2^{32})$, $b' = \mathcal{Z}_4(\varphi_B \bmod 2^{32})$: $2^{64} - 1$
/// if $b' = 0$; $\mathcal{Z}_8^{-1}(a')$ on overflow; else $\mathcal{Z}_8^{-1}(\text{rtz}(a' \div b'))$.
pub fn div_s_32(a: u64, b: u64) -> u64 {
    let (x, y) = (s32(a), s32(b));
    if y == 0 {
        u64::MAX
    } else if x == i32::MIN && y == -1 {
        u64_of_i32(x)
    } else {
        u64_of_i32(x / y)
    }
}

/// `rem_u_32`: $\mathcal{X}_4(\varphi_A \bmod 2^{32})$ if $\varphi_B \bmod 2^{32} = 0$, else
/// $\mathcal{X}_4((\varphi_A \bmod 2^{32}) \bmod (\varphi_B \bmod 2^{32}))$.
pub fn rem_u_32(a: u64, b: u64) -> u64 {
    let (x, y) = (a as u32, b as u32);
    if y == 0 {
        crate::operands::sext(4, x as u64)
    } else {
        crate::operands::sext(4, (x % y) as u64)
    }
}

/// `rem_s_32`: 0 on overflow, else $\mathcal{Z}_8^{-1}(\text{smod}(a', b'))$.
pub fn rem_s_32(a: u64, b: u64) -> u64 {
    let (x, y) = (s32(a), s32(b));
    if x == i32::MIN && y == -1 {
        0
    } else if y == 0 {
        u64_of_i32(x)
    } else {
        u64_of_i32(x % y)
    }
}

/// `shlo_l_32`: $\mathcal{X}_4((\varphi_A \cdot 2^{\varphi_B \bmod 32}) \bmod 2^{32})$.
pub fn shlo_l_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, ((a as u32) << (b % 32)) as u64)
}

/// `shlo_r_32`: $\mathcal{X}_4(\lfloor (\varphi_A \bmod 2^{32}) \div 2^{\varphi_B \bmod 32} \rfloor)$.
pub fn shlo_r_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, ((a as u32) >> (b % 32)) as u64)
}

/// `shar_r_32`: $\mathcal{Z}_8^{-1}(\lfloor a' \div 2^{\varphi_B \bmod 32} \rfloor)$.
pub fn shar_r_32(a: u64, b: u64) -> u64 {
    u64_of_i32(s32(a) >> (b % 32))
}

/// `rot_l_32`: $\mathcal{X}_4$ of the low 32 bits of $\varphi_A$ rotated left by $\varphi_B \bmod 32$.
pub fn rot_l_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, (a as u32).rotate_left((b % 32) as u32) as u64)
}

/// `rot_r_32`: $\mathcal{X}_4$ of the low 32 bits of $\varphi_A$ rotated right by $\varphi_B \bmod 32$.
pub fn rot_r_32(a: u64, b: u64) -> u64 {
    crate::operands::sext(4, (a as u32).rotate_right((b % 32) as u32) as u64)
}

/// §A.5.13: $\varphi'_D$ for a three-register operation, from $\varphi_A$, $\varphi_B$ and $\varphi_D$.
///
/// Refines `PVM.Exec.threeRegAlu op a b d`.
pub fn three_reg_alu(op: ThreeRegOp, a: u64, b: u64, d: u64) -> u64 {
    match op {
        ThreeRegOp::Add32 => add_32(a, b),
        ThreeRegOp::Sub32 => sub_32(a, b),
        ThreeRegOp::Mul32 => mul_32(a, b),
        ThreeRegOp::DivU32 => div_u_32(a, b),
        ThreeRegOp::DivS32 => div_s_32(a, b),
        ThreeRegOp::RemU32 => rem_u_32(a, b),
        ThreeRegOp::RemS32 => rem_s_32(a, b),
        ThreeRegOp::ShloL32 => shlo_l_32(a, b),
        ThreeRegOp::ShloR32 => shlo_r_32(a, b),
        ThreeRegOp::SharR32 => shar_r_32(a, b),
        ThreeRegOp::Add64 => add_64(a, b),
        ThreeRegOp::Sub64 => sub_64(a, b),
        ThreeRegOp::Mul64 => mul_64(a, b),
        ThreeRegOp::DivU64 => div_u_64(a, b),
        ThreeRegOp::DivS64 => div_s_64(a, b),
        ThreeRegOp::RemU64 => rem_u_64(a, b),
        ThreeRegOp::RemS64 => rem_s_64(a, b),
        ThreeRegOp::ShloL64 => shlo_l_64(a, b),
        ThreeRegOp::ShloR64 => shlo_r_64(a, b),
        ThreeRegOp::SharR64 => shar_r_64(a, b),
        ThreeRegOp::And => and(a, b),
        ThreeRegOp::Xor => xor(a, b),
        ThreeRegOp::Or => or(a, b),
        ThreeRegOp::MulUpperSS => mul_upper_s_s(a, b),
        ThreeRegOp::MulUpperUU => mul_upper_u_u(a, b),
        ThreeRegOp::MulUpperSU => mul_upper_s_u(a, b),
        ThreeRegOp::SetLtU => set_lt_u(a, b),
        ThreeRegOp::SetLtS => set_lt_s(a, b),
        ThreeRegOp::CmovIz => cmov_iz(a, b, d),
        ThreeRegOp::CmovNz => cmov_nz(a, b, d),
        ThreeRegOp::RotL64 => rot_l_64(a, b),
        ThreeRegOp::RotL32 => rot_l_32(a, b),
        ThreeRegOp::RotR64 => rot_r_64(a, b),
        ThreeRegOp::RotR32 => rot_r_32(a, b),
        ThreeRegOp::AndInv => and_inv(a, b),
        ThreeRegOp::OrInv => or_inv(a, b),
        ThreeRegOp::Xnor => xnor(a, b),
        ThreeRegOp::Max => max(a, b),
        ThreeRegOp::MaxU => max_u(a, b),
        ThreeRegOp::Min => min(a, b),
        ThreeRegOp::MinU => min_u(a, b),
    }
}

// §A.5.10, two registers and one immediate: φ'_A from φ_A (cmov only), φ_B and ν_X. Each row is a
// three-register row with the operands the paper names, so its proof reuses that row's theorem.

/// `add_imm_32`: $\mathcal{X}_4((\varphi_B + \nu_X) \bmod 2^{32})$.
#[allow(unused_variables)]
pub fn add_imm_32(a: u64, b: u64, x: u64) -> u64 {
    add_32(b, x)
}

/// `and_imm`: $\varphi_B \wedge \nu_X$ bitwise.
#[allow(unused_variables)]
pub fn and_imm(a: u64, b: u64, x: u64) -> u64 {
    and(b, x)
}

/// `xor_imm`: $\varphi_B \oplus \nu_X$ bitwise.
#[allow(unused_variables)]
pub fn xor_imm(a: u64, b: u64, x: u64) -> u64 {
    xor(b, x)
}

/// `or_imm`: $\varphi_B \vee \nu_X$ bitwise.
#[allow(unused_variables)]
pub fn or_imm(a: u64, b: u64, x: u64) -> u64 {
    or(b, x)
}

/// `mul_imm_32`: $\mathcal{X}_4((\varphi_B \cdot \nu_X) \bmod 2^{32})$.
#[allow(unused_variables)]
pub fn mul_imm_32(a: u64, b: u64, x: u64) -> u64 {
    mul_32(b, x)
}

/// `set_lt_u_imm`: $\varphi_B < \nu_X$.
#[allow(unused_variables)]
pub fn set_lt_u_imm(a: u64, b: u64, x: u64) -> u64 {
    set_lt_u(b, x)
}

/// `set_lt_s_imm`: $\mathcal{Z}(\varphi_B) < \mathcal{Z}(\nu_X)$.
#[allow(unused_variables)]
pub fn set_lt_s_imm(a: u64, b: u64, x: u64) -> u64 {
    set_lt_s(b, x)
}

/// `shlo_l_imm_32`: $\mathcal{X}_4((\varphi_B \cdot 2^{\nu_X \bmod 32}) \bmod 2^{32})$.
#[allow(unused_variables)]
pub fn shlo_l_imm_32(a: u64, b: u64, x: u64) -> u64 {
    shlo_l_32(b, x)
}

/// `shlo_r_imm_32`: $\mathcal{X}_4(\lfloor (\varphi_B \bmod 2^{32}) \div 2^{\nu_X \bmod 32} \rfloor)$.
#[allow(unused_variables)]
pub fn shlo_r_imm_32(a: u64, b: u64, x: u64) -> u64 {
    shlo_r_32(b, x)
}

/// `shar_r_imm_32`: $\mathcal{Z}_8^{-1}(\lfloor \mathcal{Z}_4(\varphi_B \bmod 2^{32}) \div 2^{\nu_X \bmod 32} \rfloor)$.
#[allow(unused_variables)]
pub fn shar_r_imm_32(a: u64, b: u64, x: u64) -> u64 {
    shar_r_32(b, x)
}

/// `neg_add_imm_32`: $\mathcal{X}_4((\nu_X + 2^{32} - \varphi_B) \bmod 2^{32})$.
#[allow(unused_variables)]
pub fn neg_add_imm_32(a: u64, b: u64, x: u64) -> u64 {
    sub_32(x, b)
}

/// `set_gt_u_imm`: $\varphi_B > \nu_X$.
#[allow(unused_variables)]
pub fn set_gt_u_imm(a: u64, b: u64, x: u64) -> u64 {
    set_lt_u(x, b)
}

/// `set_gt_s_imm`: $\mathcal{Z}(\varphi_B) > \mathcal{Z}(\nu_X)$.
#[allow(unused_variables)]
pub fn set_gt_s_imm(a: u64, b: u64, x: u64) -> u64 {
    set_lt_s(x, b)
}

/// `shlo_l_imm_alt_32`: $\mathcal{X}_4((\nu_X \cdot 2^{\varphi_B \bmod 32}) \bmod 2^{32})$.
#[allow(unused_variables)]
pub fn shlo_l_imm_alt_32(a: u64, b: u64, x: u64) -> u64 {
    shlo_l_32(x, b)
}

/// `shlo_r_imm_alt_32`: $\mathcal{X}_4(\lfloor (\nu_X \bmod 2^{32}) \div 2^{\varphi_B \bmod 32} \rfloor)$.
#[allow(unused_variables)]
pub fn shlo_r_imm_alt_32(a: u64, b: u64, x: u64) -> u64 {
    shlo_r_32(x, b)
}

/// `shar_r_imm_alt_32`: $\mathcal{Z}_8^{-1}(\lfloor \mathcal{Z}_4(\nu_X \bmod 2^{32}) \div 2^{\varphi_B \bmod 32} \rfloor)$.
#[allow(unused_variables)]
pub fn shar_r_imm_alt_32(a: u64, b: u64, x: u64) -> u64 {
    shar_r_32(x, b)
}

/// `cmov_iz_imm`: $\nu_X$ if $\varphi_B = 0$, else $\varphi_A$.
#[allow(unused_variables)]
pub fn cmov_iz_imm(a: u64, b: u64, x: u64) -> u64 {
    cmov_iz(x, b, a)
}

/// `cmov_nz_imm`: $\nu_X$ if $\varphi_B \ne 0$, else $\varphi_A$.
#[allow(unused_variables)]
pub fn cmov_nz_imm(a: u64, b: u64, x: u64) -> u64 {
    cmov_nz(x, b, a)
}

/// `add_imm_64`: $(\varphi_B + \nu_X) \bmod 2^{64}$.
#[allow(unused_variables)]
pub fn add_imm_64(a: u64, b: u64, x: u64) -> u64 {
    add_64(b, x)
}

/// `mul_imm_64`: $(\varphi_B \cdot \nu_X) \bmod 2^{64}$.
#[allow(unused_variables)]
pub fn mul_imm_64(a: u64, b: u64, x: u64) -> u64 {
    mul_64(b, x)
}

/// `shlo_l_imm_64`: $\mathcal{X}_8((\varphi_B \cdot 2^{\nu_X \bmod 64}) \bmod 2^{64})$.
#[allow(unused_variables)]
pub fn shlo_l_imm_64(a: u64, b: u64, x: u64) -> u64 {
    shlo_l_64(b, x)
}

/// `shlo_r_imm_64`: $\mathcal{X}_8(\lfloor \varphi_B \div 2^{\nu_X \bmod 64} \rfloor)$.
#[allow(unused_variables)]
pub fn shlo_r_imm_64(a: u64, b: u64, x: u64) -> u64 {
    shlo_r_64(b, x)
}

/// `shar_r_imm_64`: $\mathcal{Z}_8^{-1}(\lfloor \mathcal{Z}_8(\varphi_B) \div 2^{\nu_X \bmod 64} \rfloor)$.
#[allow(unused_variables)]
pub fn shar_r_imm_64(a: u64, b: u64, x: u64) -> u64 {
    shar_r_64(b, x)
}

/// `neg_add_imm_64`: $(\nu_X + 2^{64} - \varphi_B) \bmod 2^{64}$.
#[allow(unused_variables)]
pub fn neg_add_imm_64(a: u64, b: u64, x: u64) -> u64 {
    sub_64(x, b)
}

/// `shlo_l_imm_alt_64`: $(\nu_X \cdot 2^{\varphi_B \bmod 64}) \bmod 2^{64}$.
#[allow(unused_variables)]
pub fn shlo_l_imm_alt_64(a: u64, b: u64, x: u64) -> u64 {
    shlo_l_64(x, b)
}

/// `shlo_r_imm_alt_64`: $\lfloor \nu_X \div 2^{\varphi_B \bmod 64} \rfloor$.
#[allow(unused_variables)]
pub fn shlo_r_imm_alt_64(a: u64, b: u64, x: u64) -> u64 {
    shlo_r_64(x, b)
}

/// `shar_r_imm_alt_64`: $\mathcal{Z}_8^{-1}(\lfloor \mathcal{Z}_8(\nu_X) \div 2^{\varphi_B \bmod 64} \rfloor)$.
#[allow(unused_variables)]
pub fn shar_r_imm_alt_64(a: u64, b: u64, x: u64) -> u64 {
    shar_r_64(x, b)
}

/// `rot_r_64_imm`: $\varphi_B$ rotated right by $\nu_X \bmod 64$.
#[allow(unused_variables)]
pub fn rot_r_64_imm(a: u64, b: u64, x: u64) -> u64 {
    rot_r_64(b, x)
}

/// `rot_r_64_imm_alt`: $\nu_X$ rotated right by $\varphi_B \bmod 64$.
#[allow(unused_variables)]
pub fn rot_r_64_imm_alt(a: u64, b: u64, x: u64) -> u64 {
    rot_r_64(x, b)
}

/// `rot_r_32_imm`: $\mathcal{X}_4$ of the low 32 bits of $\varphi_B$ rotated right by $\nu_X \bmod 32$.
#[allow(unused_variables)]
pub fn rot_r_32_imm(a: u64, b: u64, x: u64) -> u64 {
    rot_r_32(b, x)
}

/// `rot_r_32_imm_alt`: $\mathcal{X}_4$ of the low 32 bits of $\nu_X$ rotated right by $\varphi_B \bmod 32$.
#[allow(unused_variables)]
pub fn rot_r_32_imm_alt(a: u64, b: u64, x: u64) -> u64 {
    rot_r_32(x, b)
}

/// §A.5.10: $\varphi'_A$ for a two-register-and-immediate ALU operation, or `None` for the loads and
/// stores (which `memory` handles).
///
/// Refines `PVM.Exec.twoRegImmAlu op a b x`.
pub fn two_reg_imm_alu(op: TwoRegImmOp, a: u64, b: u64, x: u64) -> Option<u64> {
    match op {
        TwoRegImmOp::AddImm32 => Some(add_imm_32(a, b, x)),
        TwoRegImmOp::AndImm => Some(and_imm(a, b, x)),
        TwoRegImmOp::XorImm => Some(xor_imm(a, b, x)),
        TwoRegImmOp::OrImm => Some(or_imm(a, b, x)),
        TwoRegImmOp::MulImm32 => Some(mul_imm_32(a, b, x)),
        TwoRegImmOp::SetLtUImm => Some(set_lt_u_imm(a, b, x)),
        TwoRegImmOp::SetLtSImm => Some(set_lt_s_imm(a, b, x)),
        TwoRegImmOp::ShloLImm32 => Some(shlo_l_imm_32(a, b, x)),
        TwoRegImmOp::ShloRImm32 => Some(shlo_r_imm_32(a, b, x)),
        TwoRegImmOp::SharRImm32 => Some(shar_r_imm_32(a, b, x)),
        TwoRegImmOp::NegAddImm32 => Some(neg_add_imm_32(a, b, x)),
        TwoRegImmOp::SetGtUImm => Some(set_gt_u_imm(a, b, x)),
        TwoRegImmOp::SetGtSImm => Some(set_gt_s_imm(a, b, x)),
        TwoRegImmOp::ShloLImmAlt32 => Some(shlo_l_imm_alt_32(a, b, x)),
        TwoRegImmOp::ShloRImmAlt32 => Some(shlo_r_imm_alt_32(a, b, x)),
        TwoRegImmOp::SharRImmAlt32 => Some(shar_r_imm_alt_32(a, b, x)),
        TwoRegImmOp::CmovIzImm => Some(cmov_iz_imm(a, b, x)),
        TwoRegImmOp::CmovNzImm => Some(cmov_nz_imm(a, b, x)),
        TwoRegImmOp::AddImm64 => Some(add_imm_64(a, b, x)),
        TwoRegImmOp::MulImm64 => Some(mul_imm_64(a, b, x)),
        TwoRegImmOp::ShloLImm64 => Some(shlo_l_imm_64(a, b, x)),
        TwoRegImmOp::ShloRImm64 => Some(shlo_r_imm_64(a, b, x)),
        TwoRegImmOp::SharRImm64 => Some(shar_r_imm_64(a, b, x)),
        TwoRegImmOp::NegAddImm64 => Some(neg_add_imm_64(a, b, x)),
        TwoRegImmOp::ShloLImmAlt64 => Some(shlo_l_imm_alt_64(a, b, x)),
        TwoRegImmOp::ShloRImmAlt64 => Some(shlo_r_imm_alt_64(a, b, x)),
        TwoRegImmOp::SharRImmAlt64 => Some(shar_r_imm_alt_64(a, b, x)),
        TwoRegImmOp::RotR64Imm => Some(rot_r_64_imm(a, b, x)),
        TwoRegImmOp::RotR64ImmAlt => Some(rot_r_64_imm_alt(a, b, x)),
        TwoRegImmOp::RotR32Imm => Some(rot_r_32_imm(a, b, x)),
        TwoRegImmOp::RotR32ImmAlt => Some(rot_r_32_imm_alt(a, b, x)),
        TwoRegImmOp::StoreIndU8
        | TwoRegImmOp::StoreIndU16
        | TwoRegImmOp::StoreIndU32
        | TwoRegImmOp::StoreIndU64
        | TwoRegImmOp::LoadIndU8
        | TwoRegImmOp::LoadIndI8
        | TwoRegImmOp::LoadIndU16
        | TwoRegImmOp::LoadIndI16
        | TwoRegImmOp::LoadIndU32
        | TwoRegImmOp::LoadIndI32
        | TwoRegImmOp::LoadIndU64 => None,
    }
}
