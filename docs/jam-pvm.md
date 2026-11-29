# jam-pvm: the PVM (GP v0.8.1 Appendix A)

**Modules.** One Rust module per area; each has its own Lean files, so areas don't share files.

| Rust (`crates/jam-pvm/src/`) | Lean (`lean/{Spec,Bridge,Refines}/JamPvm/`) | Contents | Owner |
|---|---|---|---|
| `operands.rs` | `Operands.lean` | $\mathcal{X}_n$, $\zeta$, the bitmask, skip, LE immediates | PVM lead |
| `instr.rs` | `Bridge/…/Instr.lean` (+ tables in `Spec/…/Decode.lean`) | `Instr`, opcode enums, `Reg`, opcode tables | PVM lead |
| `decode.rs` | `Decode.lean` | `decode`, `offset_at` | PVM lead |
| `alu.rs` | `Alu.lean` | register arithmetic (§A.5.9, .10, .13) | PVM lead |
| `program.rs` | `Program.lean` | the `Program` struct ($\mathbf{c}$, $\mathbf{k}$, $\mathbf{j}$) | PVM lead (shared interface) |
| `terminator.rs` | `Terminator.lean` | $T$, the block-termination opcodes (shared by `control` and `blob`) | PVM lead |
| `control.rs` | `Control.lean` | $\varpi$, `sjump`, `branch`, `djump` | PVM lead |
| `exec.rs` | `Exec.lean` | one instruction's regular execution; later $\Psi_1$, $\Psi$ | PVM lead |
| `memory.rs` | `Memory.lean` | $\mu$, loads and stores | memory/blob child |
| `gas.rs` | `Gas.lean` | instruction and block costs | gas child |
| `blob.rs` | `Blob.lean` | deblob, program setup | memory/blob child |

Theorem names keep their namespaces (`Refines.JamPvm.*`, `Refines.JamPvmAlu.*`).

**Shared interface types** (`program.rs`, `exec.rs`), each with a lossless bridge:

| Rust | jam-lean | Bridge (injectivity theorem) |
|---|---|---|
| `program::Program { code: &[u8], mask: &[bool], jump_table: &[u32] }` | `PVM.Program` | `Bridge.Pvm.programOf` (`Refines.JamPvm.programOf_injective`) |
| `program::ProgramBuf` (owned; `as_program`) | — | `Refines.JamPvm.as_program_spec` |
| `program::Regs = [u64; 13]` | `PVM.Regs` | `Bridge.Pvm.regsOf` (`Refines.JamPvm.regsOf_injective`) |
| `exec::Status` | `PVM.Status` | `Bridge.Pvm.statusOf` (`Refines.JamPvm.statusOf_injective`) |

Memory (`memory.rs`) mirrors jam-lean's `PVM.Memory` representation exactly, explicit zero entries
included, so its bridge is injective and its theorems state exact equality. Gas (`gas.rs`) provides
the block cost that $\Psi_1$'s gas stage charges.


| Rust (`crates/jam-pvm`) | jam-lean | Theorem (`lean/Refines/JamPvm/`) |
|---|---|---|
| `jam_pvm::sext` | `PVM.Num.sext` ($\mathcal{X}_n$) | `Refines.JamPvm.sext_spec` |
| `jam_pvm::zeta` | `PVM.Program.zeta` ($\zeta$) | `Refines.JamPvm.zeta_spec` |
| `jam_pvm::mask_ext` | `PVM.Program.maskExt` | `Refines.JamPvm.mask_ext_spec` |
| `jam_pvm::skip` | `PVM.Program.skip` | `Refines.JamPvm.skip_spec` |
| `jam_pvm::read_le` | `PVM.Program.zetaLE` | `Refines.JamPvm.read_le_spec` |
| `jam_pvm::imm_at` | `PVM.Program.immAt` | `Refines.JamPvm.imm_at_spec` |
| `jam_pvm::instr::format_of`, `*_op_of` | `PVM.formatOf?`, `PVM.*Op.ofOpcode?` (opcode tables) | `Refines.JamPvm.format_of_spec`, `*_op_of_spec` |
| `jam_pvm::instr::offset_at` | `PVM.Program.offsetAt` | `Refines.JamPvm.offset_at_spec` |
| `jam_pvm::instr::decode` | `PVM.Program.decode` (all 13 formats) | `Refines.JamPvm.decode_spec` |
| `jam_pvm::instr::reg_idx`, `Reg::index` | `PVM.regIdx` ($\min(12, x)$) | `Refines.JamPvm.reg_idx_spec`, `reg_index_spec`, `reg_idx_index` |
| `jam_pvm::alu::<op>` (29 functions) | `PVM.Exec.threeRegAlu op`, the 64-bit rows of §A.5.13 | `Refines.JamPvmAlu.<op>_spec` (e.g. `add_64_spec`, `div_s_64_spec`, `mul_upper_s_s_spec`) |
| `jam_pvm::alu::<op>` (12 functions) | `PVM.Exec.threeRegAlu op`, the 32-bit rows of §A.5.13 | `Refines.JamPvmAlu.<op>_spec` (e.g. `add_32_spec`, `div_s_32_spec`, `rot_r_32_spec`) |
| `jam_pvm::alu::three_reg_alu` | `PVM.Exec.threeRegAlu` (all 41 rows) | `Refines.JamPvmAlu.three_reg_alu_spec` |
| `jam_pvm::alu::<op>` (31 functions, `a b x`) | `PVM.Exec.twoRegImmAlu op`, the ALU rows of §A.5.10 | `Refines.JamPvmAlu.<op>_spec` (e.g. `add_imm_32_spec`, `neg_add_imm_64_spec`, `cmov_iz_imm_spec`) |
| `jam_pvm::alu::two_reg_imm_alu` | `PVM.Exec.twoRegImmAlu` (all 42 rows; `None` exactly on the 11 loads and stores) | `Refines.JamPvmAlu.two_reg_imm_alu_spec` |
| `jam_pvm::alu::<op>` (11 functions) | `PVM.Exec.twoRegAlu op`, the rows of §A.5.9 | `Refines.JamPvmAlu.<op>_spec` (e.g. `count_set_bits_64_spec`, `leading_zero_bits_32_spec`, `reverse_bytes_spec`) |
| `jam_pvm::alu::two_reg_alu` | `PVM.Exec.twoRegAlu` (all 11 rows) | `Refines.JamPvmAlu.two_reg_alu_spec` |
| decoded immediates | reach `exec` as their Rust values | `Refines.JamPvm.imm_toNat` |
| `jam_pvm::terminator::is_terminator` | `PVM.isTerminator` ($T$) | `Refines.JamPvm.is_terminator_spec` |
| bridges | lossless | `Refines.JamPvm.reg_injective`, `instr_toLean_injective`, `argFormat_toLean_injective`, `byteArray_injective` |

The PVM theorems (GP Appendix A) say the function returns without panicking and computes
jam-lean's value, for every input (`read_le`, `imm_at`, `offset_at`: operands of at most 8
octets). `decode` returns jam-lean's `Program.decode` at every index of every program, read through
`Bridge.Pvm.Instr.toLean` (`Refines.JamPvm.decode_spec`). That bridge is proved injective
(`Refines.JamPvm.instr_toLean_injective`), so the decoded Rust instruction is the unique one with
jam-lean's image: same opcode, the same registers (a Rust `Reg` has 13 variants, so every register
operand is in $\mathbb{N}_{13}$ by type; `Refines.JamPvm.reg_injective`), immediates equal mod $2^{64}$ and
offsets equal as integers.

**Hypotheses.**

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `P.code = Bridge.Pvm.byteArray code`, `P.mask = mask.val.toArray` (`hc`, `hk`) | every `Refines.JamPvm` theorem over program data | not hypotheses to discharge: they name the jam-lean `Program` whose $\mathbf{c}$ and $\mathbf{k}$ the Rust slices hold (`byteArray` is injective, `Refines.JamPvm.byteArray_injective`). The proved deblob, later, will produce `P` from a blob |
| `n ≤ 8`, `off + n ≤ usize::MAX` | `Refines.JamPvm.read_le_spec`, `imm_at_spec`, `offset_at_spec` | inside `Refines.JamPvm.decode_spec`, whose calls use `n ≤ 8` and offsets `≤ 11`; `decode_spec` itself has only `hc`, `hk` |

**ALU.** Each `Refines.JamPvmAlu.<op>_spec` has no hypotheses: for all `a b d : U64`, the function
returns `ok r` with `r.val = Exec.threeRegAlu op a.val b.val d.val`, exactly (not just mod $2^{64}$).
The Spec lemmas (`lean/Spec/JamPvm/Alu.lean`) read jam-lean's helpers as standard operations:
$\mathcal{Z}_8$ as `Int.bmod`, $\mathcal{Z}_8^{-1}$ as `Int.emod`, rtz as `Int.tdiv`, smod as `Int.tmod`, floor shifts as
arithmetic shifts, the bit-by-bit operations and rotations as `BitVec` operations.
