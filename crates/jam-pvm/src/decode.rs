//! Instruction decoding (GP v0.8.1 §A.5): from the instruction data, the opcode bitmask and an
//! opcode index to an `Instr`, mirroring jam-lean's `PVM.Program.decode`. Proved in
//! `lean/Refines/JamPvm/Decode.lean`.

// Explicit matches instead of `Option::map` with closures, which Aeneas translates less directly.
#![allow(clippy::manual_map)]

use crate::instr::*;
use crate::operands::{imm_at, read_le, skip, zeta};

/// $\max(0, a - b)$ on naturals. Written out rather than `saturating_sub`, to stay in the
/// arithmetic Aeneas models directly.
#[allow(clippy::manual_saturating_arithmetic, clippy::implicit_saturating_sub)]
pub(crate) fn sub_sat(a: usize, b: usize) -> usize {
    if a >= b {
        a - b
    } else {
        0
    }
}

/// $\min(4, x)$, the cap on immediate lengths.
pub(crate) fn min4(x: usize) -> usize {
    if x < 4 {
        x
    } else {
        4
    }
}

/// $\imath + \mathcal{Z}_n(\mathcal{E}_n^{-1}(\zeta_{\imath+\text{off} \dots+n}))$, an offset relative to the
/// instruction at `i`, for `n ≤ 4`.
///
/// Refines `PVM.Program.offsetAt P i (i + off) n`.
pub fn offset_at(code: &[u8], i: usize, off: usize, n: usize) -> i128 {
    let a = read_le(code, i, off, n);
    let base = i as i128;
    if n == 0 {
        return base;
    }
    let half: u64 = 1u64 << (8 * n - 1); // 2^(8n-1)
    if a < half {
        base + a as i128
    } else {
        base + a as i128 - 2 * half as i128
    }
}

/// Decode the instruction at opcode index `i` (GP §A.5), with $\ell = \text{skip}(i)$. Returns `None`
/// when $\zeta_i \notin U$.
///
/// Refines `PVM.Program.decode P i`.
pub fn decode(code: &[u8], mask: &[bool], i: usize) -> Option<Instr> {
    let op = zeta(code, i, 0);
    let l = skip(mask, i);
    let b1 = zeta(code, i, 1);
    let lo = reg_idx(b1 % 16);
    let hi = reg_idx(b1 / 16);
    match format_of(op) {
        None => None,
        Some(ArgFormat::NoArgs) => match no_args_op_of(op) {
            Some(o) => Some(Instr::NoArgs(o)),
            None => None,
        },
        Some(ArgFormat::OneImm) => match one_imm_op_of(op) {
            Some(o) => Some(Instr::OneImm(o, imm_at(code, i, 1, min4(l)))),
            None => None,
        },
        Some(ArgFormat::RegExtImm) => match reg_ext_imm_op_of(op) {
            Some(o) => Some(Instr::RegExtImm(o, lo, read_le(code, i, 2, 8))),
            None => None,
        },
        Some(ArgFormat::TwoImm) => match two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((b1 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::TwoImm(
                    o,
                    imm_at(code, i, 2, lx),
                    imm_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::OneOffset) => match one_offset_op_of(op) {
            Some(o) => Some(Instr::OneOffset(o, offset_at(code, i, 1, min4(l)))),
            None => None,
        },
        Some(ArgFormat::RegImm) => match reg_imm_op_of(op) {
            Some(o) => Some(Instr::RegImm(
                o,
                lo,
                imm_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::RegTwoImm) => match reg_two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((b1 / 16 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::RegTwoImm(
                    o,
                    lo,
                    imm_at(code, i, 2, lx),
                    imm_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::RegImmOffset) => match reg_imm_offset_op_of(op) {
            Some(o) => {
                let lx = min4((b1 / 16 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::RegImmOffset(
                    o,
                    lo,
                    imm_at(code, i, 2, lx),
                    offset_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::TwoReg) => match two_reg_op_of(op) {
            Some(o) => Some(Instr::TwoReg(o, lo, hi)),
            None => None,
        },
        Some(ArgFormat::TwoRegImm) => match two_reg_imm_op_of(op) {
            Some(o) => Some(Instr::TwoRegImm(
                o,
                lo,
                hi,
                imm_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::TwoRegOffset) => match two_reg_offset_op_of(op) {
            Some(o) => Some(Instr::TwoRegOffset(
                o,
                lo,
                hi,
                offset_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::TwoRegTwoImm) => match two_reg_two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((zeta(code, i, 2) % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 2));
                Some(Instr::TwoRegTwoImm(
                    o,
                    lo,
                    hi,
                    imm_at(code, i, 3, lx),
                    imm_at(code, i, 3 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::ThreeReg) => match three_reg_op_of(op) {
            Some(o) => Some(Instr::ThreeReg(o, lo, hi, reg_idx(zeta(code, i, 2) % 16))),
            None => None,
        },
    }
}
