//! Control flow (GP v0.8.1 §A.3–A.4): instruction and basic-block starts $\varpi$, the block of an
//! index $\mathfrak{L}$, and the jumps `sjump`, `branch` and `djump`, mirroring jam-lean's
//! `PVM.Program.{next, isInstrStart, followsTerminator, isBlockStart, blockStartOf, sjump, branch,
//! djump}`. Proved in `lean/Refines/JamPvm/Control.lean`.
//!
//! Hypotheses of the theorems: `|c| + 25 ≤ usize::MAX` (so `m + 1 + skip(m)` never wraps for
//! `m < |c|`) and, for `next` and `branch`, `i + 25 ≤ usize::MAX`. Both are discharged at $\Psi$
//! (deblob's $|c| \le \mathsf{Z}_C = 2^{25}$ and a valid instruction index `i < |c|`).

use crate::exec::Status;
use crate::instr::format_of;
use crate::operands::skip;
use crate::program::Program;
use crate::terminator::is_terminator;

/// $\imath + 1 + \text{skip}(\imath)$, the index of the instruction after the one at `i`.
///
/// Refines `PVM.Program.next`.
pub fn next(prog: Program, i: usize) -> usize {
    i + 1 + skip(prog.mask, i)
}

/// $\mathbf{k}_n$, with indices outside $\mathbf{k}$ reading as 0.
fn mask_at(prog: Program, n: usize) -> bool {
    if n < prog.mask.len() {
        prog.mask[n]
    } else {
        false
    }
}

/// `n` is the index of a valid instruction: $n < |\mathbf{c}| \wedge \mathbf{k}_n = 1 \wedge \mathbf{c}_n \in U$.
///
/// Refines `PVM.Program.isInstrStart`.
pub fn is_instr_start(prog: Program, n: usize) -> bool {
    if n < prog.code.len() && mask_at(prog, n) {
        format_of(prog.code[n]).is_some()
    } else {
        false
    }
}

/// `n` immediately follows a block terminator: some $m \in [n - 25, n - 1]$, $m < |\mathbf{c}|$, with
/// $\mathbf{k}_m = 1$, $\mathbf{c}_m \in T$ and $m + 1 + \text{skip}(m) = n$.
///
/// Refines `PVM.Program.followsTerminator`.
pub fn follows_terminator(prog: Program, n: usize) -> bool {
    let mut d: usize = 0;
    while d < 25 {
        if d < n {
            let m = n - 1 - d;
            if m < prog.code.len()
                && mask_at(prog, m)
                && is_terminator(prog.code[m])
                && next(prog, m) == n
            {
                return true;
            }
        }
        d += 1;
    }
    false
}

/// `n ∈ ϖ`, a basic-block start: $(n = 0 \vee n$ follows a terminator$) \wedge n$ starts an instruction.
///
/// Refines `PVM.Program.isBlockStart`.
pub fn is_block_start(prog: Program, n: usize) -> bool {
    (n == 0 || follows_terminator(prog, n)) && is_instr_start(prog, n)
}

/// `b ∈ ϖ` for an integer jump target; negative targets (and targets beyond `usize`) never are.
///
/// Refines `PVM.Program.isBlockStartInt`.
pub fn is_block_start_int(prog: Program, b: i128) -> bool {
    if b < 0 || b > usize::MAX as i128 {
        false
    } else {
        is_block_start(prog, b as usize)
    }
}

/// $\mathfrak{L}(\imath)$: the greatest block start `≤ i`, or 0 if there is none.
///
/// The search starts at `min(i, |c|)`: a block start is an instruction start, so it lies below
/// $|\mathbf{c}|$, and the walk is $O(|\mathbf{c}|)$ however large `i` is (it was $O(\imath)$; found by
/// the difftest with `i` near `usize::MAX`).
///
/// Refines `PVM.Program.blockStartOf`.
pub fn block_start_of(prog: Program, i: usize) -> usize {
    let mut n = if i < prog.code.len() { i } else { prog.code.len() };
    while n > 0 {
        if is_block_start(prog, n) {
            return n;
        }
        n -= 1;
    }
    0
}

/// $\text{sjump}(b)$: (☇, $\imath$) if $b \notin \varpi$, otherwise ($\blacktriangleright$, $b$).
///
/// Refines `PVM.Program.sjump`.
pub fn sjump(prog: Program, i: usize, b: i128) -> (Status, usize) {
    if is_block_start_int(prog, b) {
        (Status::Cont, b as usize)
    } else {
        (Status::Panic, i)
    }
}

/// $\text{branch}(b, C)$: (☇, $\imath$) if $b \notin \varpi$ or the next instruction is not a block start;
/// ($\blacktriangleright$, next) if $\neg C$; otherwise ($\blacktriangleright$, $b$).
///
/// Refines `PVM.Program.branch`.
pub fn branch(prog: Program, i: usize, b: i128, c: bool) -> (Status, usize) {
    let n = next(prog, i);
    if !is_block_start_int(prog, b) || !is_block_start(prog, n) {
        (Status::Panic, i)
    } else if !c {
        (Status::Cont, n)
    } else {
        (Status::Cont, b as usize)
    }
}

/// $\text{djump}(a)$ with $\mathsf{Z}_A = 2$: ($\blacksquare$, $\imath$) if $a = 2^{32} - 2^{16}$; (☇, $\imath$) if $a = 0$,
/// $a > 2|\mathbf{j}|$, $a$ odd, or $\mathbf{j}_{a/2 - 1} \notin \varpi$; otherwise ($\blacktriangleright$, $\mathbf{j}_{a/2-1}$).
///
/// Refines `PVM.Program.djump`.
pub fn djump(prog: Program, i: usize, a: u64) -> (Status, usize) {
    if a == (1u64 << 32) - (1u64 << 16) {
        return (Status::Halt, i);
    }
    if a == 0 || a % 2 != 0 || a / 2 > prog.jump_table.len() as u64 {
        return (Status::Panic, i);
    }
    let t = prog.jump_table[(a / 2 - 1) as usize] as usize;
    if is_block_start(prog, t) {
        (Status::Cont, t)
    } else {
        (Status::Panic, i)
    }
}
