//! The program the interpreter runs (GP v0.8.1 §A.1): instruction data $\mathbf{c}$, opcode bitmask $\mathbf{k}$
//! and dynamic jump table $\mathbf{j}$, mirroring jam-lean's `PVM.Program`; and the register file.
//! Shared by every module of the crate.

/// A program, borrowed: $(\mathbf{c}, \mathbf{k}, \mathbf{j})$. Jump-table entries are decoded from at most 4
/// octets (GP eq. `deblob`, $z \le 4$), so `u32` holds them exactly.
///
/// Mirrors `PVM.Program` (`Bridge.Pvm.programOf`).
#[derive(Clone, Copy)]
pub struct Program<'a> {
    /// $\mathbf{c}$, the instruction data.
    pub code: &'a [u8],
    /// $\mathbf{k}$, the opcode bitmask.
    pub mask: &'a [bool],
    /// $\mathbf{j}$, the dynamic jump table.
    pub jump_table: &'a [u32],
}

/// An owned program, as `blob::deblob` produces it.
pub struct ProgramBuf {
    /// $\mathbf{c}$.
    pub code: Vec<u8>,
    /// $\mathbf{k}$.
    pub mask: Vec<bool>,
    /// $\mathbf{j}$.
    pub jump_table: Vec<u32>,
}

impl ProgramBuf {
    /// The program, borrowed.
    pub fn as_program(&self) -> Program<'_> {
        Program {
            code: &self.code,
            mask: &self.mask,
            jump_table: &self.jump_table,
        }
    }
}

/// The 13 registers $\varphi \in [\![ \mathbb{N}_R ]\!]_{13}$ (GP §A.1). Index with `instr::Reg::index`, which is
/// proved `< 13`.
///
/// Mirrors `PVM.Regs` (`Bridge.Pvm.regsOf`).
pub type Regs = [u64; 13];
