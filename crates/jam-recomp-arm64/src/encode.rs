//! PLACEHOLDER, owned by the encoder (piece 3), which replaces this file wholesale.
//!
//! The compiler relies only on these two names: the emitted-instruction type `Inst` and
//! `encode : &Inst -> u32` (the instruction word, emitted little-endian).

/// An ARM64 instruction the templates emit (placeholder: only `NOP`).
#[derive(Clone, Copy)]
pub enum Inst {
    /// `NOP`.
    Nop,
}

/// The 32-bit encoding of `x`.
pub fn encode(x: &Inst) -> u32 {
    match x {
        Inst::Nop => 0xd503_201f,
    }
}
