//! The compiler's output and the context the template emitters receive.
//!
//! **Offsets.** Every address here is a byte offset from the start of the code. The runtime places
//! the code at a base of its choosing (`place`, piece 4) and adds that base; emitted code uses only
//! PC-relative branches, so the bytes do not depend on the base.

/// Where the shared stubs are, as offsets. The stubs are at the start of the code.
#[derive(Clone, Copy)]
pub struct StubOffsets {
    /// The panic stub: ☇ with ı = 0, ϱ̃ = ⊥ and the current registers.
    pub panic: u64,
    /// The common exit: writes the context block and returns to the caller.
    pub exit: u64,
    /// The memory slow path (exact fault and panic addresses).
    pub mem_slow: u64,
    /// The entry stub (the runtime calls the module here).
    pub call: u64,
}

/// What an emitter receives for one sequence (docs/recompiler-core.md §2.6, `Ctx`).
#[derive(Clone, Copy)]
pub struct EmitCtx {
    /// Offset of this sequence's first instruction.
    pub at: u64,
    /// Where ▸ continues: the entry of ı + 1 + skip(ı) (no-charge after a non-terminator,
    /// charging after a terminator), or `stubs.panic` if that index is not a valid start.
    pub cont: u64,
    /// For a static jump or branch: the charging entry of the target if jam-lean's
    /// `sjump`/`branch` continue there, else `stubs.panic`. Unused otherwise.
    pub target: u64,
    /// The PVM index ı (exits report it).
    pub i: u32,
    /// ζ_ı ∈ T.
    pub term: bool,
    /// Short branch forms are allowed: the whole code is at most `NEAR_LIMIT` bytes.
    pub near: bool,
    /// The stubs.
    pub stubs: StubOffsets,
    /// |𝐣|, the number of djump table entries (the table's base is a fixed register at run time).
    pub djump_len: u64,
}

/// The compiled module. `entry_l[i]` / `entry_c[i]` are the no-charge and charging entries of
/// index `i < |c|` (the panic stub where deblob fails at `i`); indices `≥ entry_l.len()` are the
/// panic stub too. `djump[k]` is the charging entry of 𝐣_k if it is a block start, else the panic
/// stub.
pub struct Module {
    /// The code bytes.
    pub code: Vec<u8>,
    /// No-charge entries.
    pub entry_l: Vec<u64>,
    /// Charging entries.
    pub entry_c: Vec<u64>,
    /// The dynamic jump table (offsets; the runtime relocates them).
    pub djump: Vec<u64>,
    /// The stubs.
    pub stubs: StubOffsets,
}
