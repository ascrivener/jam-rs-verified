//! The Polkadot Virtual Machine of the Gray Paper v0.8.1, Appendix A, written in the subset of Rust
//! that Aeneas translates. Each function is proved equal to its jam-lean definition (`PVM.*`) in
//! `lean/Refines/JamPvm.lean`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no standard-library calls beyond
//! slice indexing and checked integer arithmetic.
//!
//! Indices into the instruction data are `usize`. Every read takes a base index `i` and a small
//! offset `off` and never computes `i + off` unless it is in bounds, so no read can overflow:
//! indices past the end read as $\zeta$'s zero padding (or the bitmask's one padding).

/// $\mathcal{X}_n$ (GP eq. `signedextension`): sign-extends the `n`-octet value `x mod 2^{8n}` to 64
/// bits, $x + \lfloor x / 2^{8n-1} \rfloor \cdot (2^{64} - 2^{8n})$. For `n = 0` the result is 0; for `n ≥ 8`
/// it is `x`.
///
/// Refines `PVM.Num.sext n x`.
pub fn sext(n: usize, x: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    if n >= 8 {
        return x;
    }
    let w: u64 = 1u64 << (8 * n); // 2^(8n), 1 ≤ n ≤ 7
    let m = x % w;
    if m < w / 2 {
        m
    } else {
        m + (u64::MAX - w + 1)
    }
}

/// $\zeta_{i + \text{off}}$ (GP eq. `instructions`): octet `i + off` of the instruction data, or 0
/// past its end.
///
/// Refines `PVM.Program.zeta P (i + off)`.
pub fn zeta(code: &[u8], i: usize, off: usize) -> u8 {
    if i < code.len() && off < code.len() - i {
        code[i + off]
    } else {
        0
    }
}

/// $(\mathbf{k} \frown [1, 1, \dots])_{i + \text{off}}$ (GP eq. `skip`): bit `i + off` of the opcode bitmask,
/// or 1 past its end.
///
/// Refines `PVM.Program.maskExt P (i + off)`.
pub fn mask_ext(mask: &[bool], i: usize, off: usize) -> bool {
    if i < mask.len() && off < mask.len() - i {
        mask[i + off]
    } else {
        true
    }
}

/// $\text{skip}(i) = \min(24, j \in \mathbb{N} : (\mathbf{k} \frown [1, 1, \dots])_{i+1+j} = 1)$ (GP eq. `skip`).
///
/// Refines `PVM.Program.skip P i`.
pub fn skip(mask: &[bool], i: usize) -> usize {
    let mut j = 0;
    while j < 24 {
        if mask_ext(mask, i, j + 1) {
            return j;
        }
        j += 1;
    }
    24
}

/// $\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n})$ (GP (C)): the `n` octets of $\zeta$ from index `i + off`, read
/// little-endian. Requires `n ≤ 8` (every operand is at most 8 octets).
///
/// Refines `PVM.Program.zetaLE P (i + off) n`.
pub fn read_le(code: &[u8], i: usize, off: usize, n: usize) -> u64 {
    let mut acc: u64 = 0;
    let mut k = n;
    while k > 0 {
        k -= 1;
        acc = acc * 256 + zeta(code, i, off + k) as u64;
    }
    acc
}

/// $\mathcal{X}_n(\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n}))$: a sign-extended immediate of `n ≤ 8` octets.
///
/// Refines `PVM.Program.immAt P (i + off) n`.
pub fn imm_at(code: &[u8], i: usize, off: usize, n: usize) -> u64 {
    sext(n, read_le(code, i, off, n))
}

pub mod alu;
pub mod instr;

#[cfg(test)]
mod tests;
