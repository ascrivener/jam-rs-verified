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
| `gas.rs` | `Gas.lean`, `GasSim.lean` | instruction and block costs | gas child |
| `gas_charge.rs` | `GasCharge.lean` | the gas stage of $\Psi_1$ | gas child |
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
| `jam_pvm::control::next` | `PVM.Program.next` ($\imath + 1 + \text{skip}(\imath)$) | `Refines.JamPvm.next_spec` |
| `jam_pvm::control::is_instr_start` | `PVM.Program.isInstrStart` | `Refines.JamPvm.is_instr_start_spec` |
| `jam_pvm::control::follows_terminator` | `PVM.Program.followsTerminator` | `Refines.JamPvm.follows_terminator_spec` |
| `jam_pvm::control::is_block_start`, `is_block_start_int` | `PVM.Program.isBlockStart`, `isBlockStartInt` ($\varpi$) | `Refines.JamPvm.is_block_start_spec`, `is_block_start_int_spec` |
| `jam_pvm::control::block_start_of` | `PVM.Program.blockStartOf` ($\mathfrak{L}$) | `Refines.JamPvm.block_start_of_spec` |
| `jam_pvm::control::sjump`, `branch`, `djump` | `PVM.Program.sjump`, `branch`, `djump` (status through `statusOf`, pc as `Nat`) | `Refines.JamPvm.sjump_spec`, `branch_spec`, `djump_spec` |
| bridges | lossless | `Refines.JamPvm.reg_injective`, `instr_toLean_injective`, `argFormat_toLean_injective`, `byteArray_injective` |
| `memory::Memory::empty` | `PVM.Memory.empty` | `Refines.JamPvm.empty_spec` |
| `Memory::read`, `write` | `PVM.Memory.read`, `write` (exact, explicit zeros included) | `Refines.JamPvm.read_spec`, `write_spec` |
| `Memory::readable`, `writable`, `set_page` | `PVM.Memory.readable`, `writable`; page map `insert` | `Refines.JamPvm.readable_spec`, `writable_spec`, `set_page_spec` |
| `Memory::read_n` | `PVM.Memory.readN` | `Refines.JamPvm.read_n_spec` |
| `Memory::load` (`n ≤ 8`), `store` (any `n`) | `PVM.Num.decodeLE (μ.readN a n)`, `μ.writeN a (PVM.Num.encodeLE n v)` | `Refines.JamPvm.load_spec`, `store_spec` |
| `Memory::memory_exception` | `PVM.memoryException` for one range of reads or writes | `Refines.JamPvm.memory_exception_spec` |
| memory bridges | `memoryOf` injective under `MemInv`; `access`, `byte`, `memCheckOf` injective | `Bridge.Pvm.memoryOf_injective_of_sorted`, `access_injective`, `byte_injective`, `memCheckOf_injective` |
| `blob::parse` | `PVM.Blob.parse?` (the encoding of eq. `deblob`, with the $\mathsf{Z}_J$, $\mathsf{Z}_C$, $z \le 4$ bounds and the bitmask padding) | `Refines.JamPvmBlob.parse_spec` |
| `blob::v_inst`, `v_blob` | `PVM.Program.vInst`, `vBlob` ($\mathfrak{v}_{\text{inst}}$, $\mathfrak{v}_{\text{blob}}$; total) | `Refines.JamPvmBlob.v_inst_spec`, `v_blob_spec` |
| `blob::deblob` | `PVM.deblob` | `Refines.JamPvmBlob.deblob_spec` |
| blob bridge | `programBufOf` injective; equal to `programOf` of the borrowed program | `Bridge.Pvm.programBufOf_injective`, `Refines.JamPvmBlob.programBufOf_eq` |
| `blob::parse_std` | `PVM.JamBlob.parseStd?` (the standard program blob of eq. `jamblobformat`, metadata skipped) | `Refines.JamPvmInit.parse_std_spec` |
| `blob::standard_init` | `PVM.standardInit` ($Y$, §A.7: PVM blob, registers, RAM; the RAM satisfies `MemInv`) | `Refines.JamPvmInit.standard_init_spec` |
| JAM blob bridge | `jamBlobOf` injective | `Bridge.Pvm.jamBlobOf_injective` |
| observation on $Y$ | the fit check of $Y$ (GP v0.8.1 §A.7, jam-lean's `validJamBlob?`) never rejects a blob that decodes | `Spec.Pvm.standardInit_fit_never_fails` |

The PVM theorems (GP Appendix A) say the function returns without panicking and computes
jam-lean's value, for every input (`read_le`, `imm_at`, `offset_at`: operands of at most 8
octets). `decode` returns jam-lean's `Program.decode` at every index of every program, read through
`Bridge.Pvm.Instr.toLean` (`Refines.JamPvm.decode_spec`). That bridge is proved injective
(`Refines.JamPvm.instr_toLean_injective`), so the decoded Rust instruction is the unique one with
jam-lean's image: same opcode, the same registers (a Rust `Reg` has 13 variants, so every register
operand is in $\mathbb{N}_{13}$ by type; `Refines.JamPvm.reg_injective`), immediates equal mod $2^{64}$ and
offsets equal as integers.

**Gas** (`gas.rs`; GP §A.9–§A.10, jam-lean's `PVM.Gas`). Theorems are in `Refines.JamPvm.Gas`.

| Rust (`jam_pvm::gas`) | jam-lean | Theorem |
|---|---|---|
| `cost_row` (139 rows, generated from jam-lean's table) | `PVM.costRow?` | `cost_row_spec` |
| `src`, `dst` (register sets as 13-bit masks) | `Instr.src`, `Instr.dst` | `src_spec`, `dst_spec` |
| `regs_ad`, `branch_target` | `Instr.regsAD?`, `Instr.branchTarget?` | `regs_ad_spec`, `branch_target_spec` |
| `zeta_int`, `branch_cost` ($\mathfrak{b}$) | `Program.zetaInt`, `Program.branchCost` | `zeta_int_spec`, `branch_cost_spec` |
| `eval_cost` (one table cell) | `Program.evalCost` | `eval_cost_spec` |
| `instr_cost` ($(\check{c}, \check{d}, \check{x})$ of the instruction at $\imath$) | `Program.instrCost?` | `instr_cost_spec` |
| `ready_to_start` ($\mathfrak{S}$), `start_step` ($\mathfrak{X}''$) | `Sim.readyToStart`, `Sim.startStep` | `ready_to_start_spec`, `start_step_spec` |
| `decode_move`, `decode_instr`, `decode_step` ($\mathfrak{X}'$) | `Sim.decodeMove`, `Sim.decodeInstr`, `Sim.decodeStep` | `decode_move_spec`, `decode_instr_spec`, `decode_step_spec` |
| `cycle_step` ($\mathfrak{X}'''$) | `Sim.cycleStep` | `cycle_step_spec` |
| `transition` | `Sim.transition` | `transition_spec` |
| `run` ($\mathfrak{X}$ with fuel) | `Sim.run` | `run_spec` |
| `block_cost_opt` ($\varrho^\Delta$, GP eq. (A.54)) | `Program.blockCost?` | `block_cost_opt_spec` |
| `block_cost` | `Program.blockCost` | `block_cost_spec` |
| `gas_charge::charge_gas` (the gas stage of $\Psi_1$, eq. (A.8)) | `Program.chargeGas` | `Refines.JamPvm.charge_gas_spec` |
| bridges | lossless | `costExpr_injective`, `costRow_injective`, `regSet_injective`, `units_injective`, `robState_injective`, `robEntry_injective`, `simState_injective`, `instrCost_injective`, `step_injective` (`Bridge.Pvm.Gas.*`) |

`cost_row_spec` and `instr_cost_spec` have no hypotheses: for every opcode, and every program and
index, the Rust returns without panicking and its value, read through the bridges, is jam-lean's.
The table check is `Spec.Pvm.Gas.costRow?_eq_costTable` (kernel `decide` over all 256 opcodes), the
only place jam-lean's table is unfolded. 

`block_cost_spec` and `block_cost_opt_spec` say `block_cost prog i` (resp. `block_cost_opt`)
returns without panicking and equals jam-lean's `Program.blockCost` (resp. `blockCost?`) at
every index `i`, under one hypothesis, `256 · (|c| + 2) ≤ usize::MAX` (`hlen`; it holds for every
program of at most $2^{23}$ octets on every platform, `Refines.JamPvm.Gas.hlen_of_small`, and at
$\Psi$ it follows from deblob's $|\mathbf{c}| \le Z_C = 2^{25}$ and the platform fact $2^{32} <$ `usize::MAX`,
`Refines.JamPvm.Gas.hlen_of_deblob`). The
Rust counters are `u64` and the buffer a `Vec`; `run_spec` keeps them from overflowing by carrying
jam-lean's simulation invariant `Sim.Inv` (preserved by `Sim.transition_spec`, cited through
`lean/Spec/JamPvm/GasSim.lean`): the available plus freed units stay within the initial units
(`Spec.Pvm.Gas.Inv.units_freed`), and each transition adds at most one cycle and one buffer entry
(`Spec.Pvm.Gas.transition_bounds`), within the fuel $256 \cdot (|\mathbf{c}| - \imath + 2)$.

**Hypotheses.**

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `P.code = Bridge.Pvm.byteArray code`, `P.mask = mask.val.toArray` (`hc`, `hk`) | every `Refines.JamPvm` theorem over program data | not hypotheses to discharge: they name the jam-lean `Program` whose $\mathbf{c}$ and $\mathbf{k}$ the Rust slices hold (`byteArray` is injective, `Refines.JamPvm.byteArray_injective`). The proved deblob, later, will produce `P` from a blob |
| `n ≤ 8`, `off + n ≤ usize::MAX` | `Refines.JamPvm.read_le_spec`, `imm_at_spec`, `offset_at_spec` | inside `Refines.JamPvm.decode_spec`, whose calls use `n ≤ 8` and offsets `≤ 11`; `decode_spec` itself has only `hc`, `hk` |
| `hc : prog.code.length + 25 ≤ usize::MAX` | `Refines.JamPvm.follows_terminator_spec`, `is_block_start_spec`, `is_block_start_int_spec`, `block_start_of_spec`, `sjump_spec`, `branch_spec`, `djump_spec` | **discharged at Ψ (deblob bound + h64)**: deblob gives $|\mathbf{c}| \le \mathsf{Z}_C$, and the platform fact `h64 : 2^32 < usize::MAX` covers it. Needed so `m + 1 + skip(m)` cannot overflow for `m < |c|` |
| `hi : i + 25 ≤ usize::MAX` | `Refines.JamPvm.next_spec`, `branch_spec` | **discharged at Ψ (deblob bound + h64)**: Ψ calls them at `i < |c|` |

**Control flow.** The `control` theorems state that the function returns `ok` and equals jam-lean's
function, under `hc` (and `hi`), for every program. `sjump_spec`, `branch_spec` and `djump_spec`
state the pair componentwise: `statusOf r.1 = (P.f …).1 ∧ r.2.val = (P.f …).2`. They do not prove
anything about Ψ₁ or Ψ (the step and run loop), which come later.

**ALU.** Each `Refines.JamPvmAlu.<op>_spec` has no hypotheses: for all `a b d : U64`, the function
returns `ok r` with `r.val = Exec.threeRegAlu op a.val b.val d.val`, exactly (not just mod $2^{64}$).
The Spec lemmas (`lean/Spec/JamPvm/Alu.lean`) read jam-lean's helpers as standard operations:
$\mathcal{Z}_8$ as `Int.bmod`, $\mathcal{Z}_8^{-1}$ as `Int.emod`, rtz as `Int.tdiv`, smod as `Int.tmod`, floor shifts as
arithmetic shifts, the bit-by-bit operations and rotations as `BitVec` operations.

**Memory** (`memory.rs`; Lean `{Spec,Bridge,Refines}/JamPvm/Memory.lean`).
- **Representation.** The Rust `Memory` mirrors jam-lean's `PVM.Memory` exactly: octets by address and access modes by page index, each held in a `SortedMap` (a vector with strictly ascending `u32` keys and a private field).
  - `Bridge.Pvm.memoryOf` reads both maps as jam-lean's `Std.ExtTreeMap`s through `ofList`. This is the bridge rule's ordered-map exception: it is injective under `MemInv`, i.e. both maps' keys are strictly ascending (`memoryOf_injective_of_sorted`).
  - `MemInv` is established by `empty_spec` and preserved by `write_spec`, `set_page_spec` and `store_spec`, which each conclude it.
  - As in jam-lean, `write` stores whatever it writes, explicit zeros included, so the theorems are exact equalities of `memoryOf`, not equalities up to `Memory.Equiv`.
- **`memory_exception`.** It takes one range, `start = A mod 2^64` and `n`, all read or all written. Every instruction in jam-lean's `exec` sets only reads or only writes, so one range covers every case.
  - jam-lean's raw index `A` (a register plus an immediate) can exceed `2^64`, and `memoryException` uses the least raw index that is inaccessible. The Rust therefore reports the first inaccessible offset, in order, not the least wrapped address.
  - It scans a page at a time and stops after `2^32` offsets, since addresses repeat from there.
  - `memory_exception_spec` holds for every such `A`.
- **Aeneas note.** Aeneas's model of `Vec::insert` requires `i < len`, which is stricter than Rust's `i <= len`. The model is conservative, so proofs stay sound, but an insert at the end would show up as a panic. `SortedMap::insert` uses `push` at the end.
- **Mutation testing.** `cargo mutants` on `memory.rs` leaves one survivor, which is equivalent: `k < 2^32` → `k <= 2^32` in `memory_exception`. The extra iteration re-checks offset `2^32`, which has the same address as offset 0, already checked.
- **Duplicated code.** `memory.rs` has its own `SortedMap` with `u32` keys and `Copy` values. It mirrors jam-collections' `SortedMap<K, V>`, whose operations are proved by `Refines.JamCollections.sortedMap_get_spec` and `sortedMap_insert_spec`. No proved crate calls another yet, because Charon and Aeneas extract one crate at a time; cross-crate extraction is scheduled as a separate infra task.
  - The copy is **not** textually identical to the original: it was written before jam-collections landed. Its `get` returns the value, not a reference, and there is no `Key` trait or `Entry` struct.
  - So it is proved on its own (`Refines.JamPvm.get_spec`, `insert_spec`), and a later switch will need transport lemmas, not `rfl`.

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `MemInv m` (both maps' keys strictly ascending) | every `Refines.JamPvm` memory theorem on an existing memory | **Discharged for every memory built through the API**: `empty_spec` establishes it; `write_spec`, `set_page_spec` and `store_spec` preserve it |
| `h64 : 2^32 < Usize.max` (usize is 64 bits) | `Refines.JamPvm.write_spec`, `set_page_spec`, `store_spec` | **64-bit target; not discharged in Lean** (Aeneas leaves the usize width open). With it, `length_le_of_sorted` (at most `2^32` distinct `u32` keys) gives Aeneas's `Vec::insert`/`push` size bound |
| `n ≤ 8` | `Refines.JamPvm.load_spec` | every load in GP §A.5 reads 1, 2, 4 or 8 octets |
| `start.val = A % 2^64` | `Refines.JamPvm.memory_exception_spec` | not a hypothesis to discharge: it names the raw index `A` whose range the Rust checks |

**Blob** (`blob.rs`; Lean `{Spec,Bridge,Refines}/JamPvm/Blob.lean`).
- `parse_spec` is an exact equality with jam-lean's `Blob.parse?`. Every bound and check of the encoding is inside it: $\mathsf{Z}_J$, $\mathsf{Z}_C$, $z \le 4$, the lengths, exactly $\lceil |\mathbf{c}|/8 \rceil$ mask octets, and zero padding bits.
- **The jump table is lossless.** Each entry is $\mathcal{E}_z^{-1}$ of $z \le 4$ octets, so it is below $2^{32}$ (`Spec.Pvm.jumpEntries_lt`). The `u32` cast in the Rust is therefore exact, which `parse_spec` relies on.
- **Total.** `v_blob` walks the instructions with a plain loop. `v_blob_spec` proves it returns `ok` and equals jam-lean's fuelled `vBlob`, using jam-lean's `vBlobAux_fuel`. Each step moves forward and stays within $|\mathbf{k}|$ (`Spec.Pvm.next_le_size`, `skip_of_ge`).
- **Duplicated code.** `encode_fixed`, `encode_nat`, `leading_ones`, `decode_le`, `eq_at`, `nat_value` and `decode_nat` are copies of jam-codec's. They are textually identical apart from comments; the generated Lean matches jam-codec's apart from namespace and line wrapping. Their proofs are `Refines.JamCodec`'s, copied unchanged into `Refines/JamPvm/Blob.lean` (namespace `Refines.JamPvmBlob`; original `Refines.JamCodec.decode_nat_spec`). They go away with cross-crate extraction.
- **Mutation testing.** `cargo mutants` on `blob.rs` leaves 4 survivors. All are equivalent: the `decode_nat` mutants (`eq_at` → `true`, its `<` → `==`/`>`, `||` → `&&`), documented in `docs/jam-codec.md`. The copies carry jam-codec's tests (`codec_copy_tests`).
- **Hypotheses.** Only `hc`/`hk`, which name the program whose $\mathbf{c}$ and $\mathbf{k}$ the slices hold, as for the other program-data theorems. `parse_spec` and `deblob_spec` have none.

**Standard initialisation $Y$** (`blob.rs`; Lean `Spec/JamPvm/Init.lean`, `Refines/JamPvm/Init.lean`).
- `parse_std_spec` is an exact equality with jam-lean's `JamBlob.parseStd?`, read through `jamBlobOf` (field by field, injective). It has no hypotheses.
- `standard_init_spec` is an exact equality with `PVM.standardInit`, read through `byteArray`, `regsOf` and `memoryOf`. The Rust builds the RAM as jam-lean does: four `set_pages` ranges, then three `write_bytes`, each by the proved `Memory::set_page`/`Memory::write`. The theorem also gives `MemInv` for the result, so the memory theorems apply to it. Its one hypothesis is the memory theorems' platform fact `h64` (64-bit target; not discharged in Lean).
- **Observation.** The fit check $5\mathsf{Z}_Z + Z(|\mathbf{o}|) + Z(|\mathbf{w}| + z\mathsf{Z}_P) + Z(s) + \mathsf{Z}_I \le 2^{32}$ of $Y$ (GP v0.8.1 §A.7; jam-lean's `validJamBlob?`) cannot fail for a blob that decodes: the header widths give $|\mathbf{o}|, |\mathbf{w}|, s < 2^{24}$ and $z < 2^{16}$ (`Spec.Pvm.standardInit_fit_never_fails`). The Rust keeps the check to mirror jam-lean, so its mutants are equivalent, and it has no negative test (`init_fit_check_unreachable` documents why).
- **Mutation testing.** `cargo mutants` on the Y functions (154 mutants) leaves 13 survivors, all equivalent:
  - `parse_jam_blob`: `base > |b|` → `>=` (base = |b| then fails the 11-octet check); `< 11` → `<= 11`, and the section checks `< |o|`, `< |w|` → `<=` (an exact fit there leaves no room for $\mathcal{E}_4(|\mathbf{p}|)$, so the 4-octet check rejects).
  - `parse_std`: the metadata check `|b| - pos < |m|` → `<=`, `+` or `/` (`parse_jam_blob` repeats the bound as `base > |b|`). Its `==` mutant is caught by `reject_huge_metadata_length`.
  - `standard_init`'s fit check: `>` → `==`/`>=` at $2^{32}$, and `*` → `+`/`/` in $5\mathsf{Z}_Z$ and $z \cdot \mathsf{Z}_P$ (each only lowers the sum). `Spec.Pvm.standardInit_fit_never_fails` proves the sum is below $2^{32}$, so none can change the result.
  The other survivors of the first run were test gaps, now covered: `parse_jam_blob_base_past_end`, `parse_std_longer_sections`, `reject_huge_metadata_length`, `init_rw_after_one_zone_of_ro` and `init_fit_check_extremes`.
- **Performance.** All writes and page settings go in ascending address order, so each `SortedMap::insert` takes the push-at-end path (a binary search plus a push): $O(n \log n)$ for $n$ octets.
