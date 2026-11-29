//! The block-termination opcodes $T$ (GP v0.8.1 §A.3): `trap`, `fallthrough`, the jumps, and the
//! branches. Used by `control` (basic blocks) and `blob` ($\mathfrak{v}_{\text{blob}}$). Proved in
//! `lean/Refines/JamPvm/Terminator.lean`.

/// `op ∈ T`.
///
/// Refines `PVM.isTerminator`.
pub fn is_terminator(op: u8) -> bool {
    matches!(
        op,
        0 | 1 | 40 | 50 | 80..=90 | 170..=175 | 180
    )
}
