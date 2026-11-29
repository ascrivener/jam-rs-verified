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
| `exec_mem.rs` | `ExecMem.lean` | the 30 memory instructions with $\varepsilon^\mu$ | exec-mem child |
| `gas.rs` | `Gas.lean`, `GasSim.lean` | instruction and block costs | gas child |
| `gas_charge.rs` | `GasCharge.lean` | the gas stage of $\Psi_1$ | gas child |
| `psi_h.rs` | `{Spec,Bridge,Refines}/…/PsiH.lean` | the host-call invocation $\Psi_H$ | gas child |
| `blob.rs` | `Blob.lean` | deblob, program setup | memory/blob child |

Theorem names keep their namespaces (`Refines.JamPvm.*`, `Refines.JamPvmAlu.*`, `Refines.JamPvmExecMem.*`).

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
| `jam_pvm::psi_m::psi_m` | `PVM.psiM` (Ψ_M, GP §A.8): gas used, output, handler state | `Refines.JamPvm.psi_m_spec` (witnesses `psi_m_null`, `psi_m_panic`, `psi_m_counting`) |
| `jam_pvm::psi_m::range_readable` | `PVM.Memory.rangeReadable` | `Refines.JamPvm.range_readable_spec` |
| `jam_pvm::exec::psi` | `PVM.psi` (Ψ, GP §A.1): status, index, gas, flag, registers, memory | `Refines.JamPvm.psi_spec` |
| `jam_pvm::exec::run` | `PVM.psi` over a parsed program with 𝔳_blob | `Refines.JamPvm.run_spec` |
| `jam_pvm::exec::step` | `PVM.Program.step` (Ψ₁, GP eqs. (A.7)–(A.10)) | `Refines.JamPvm.step_spec` |
| (jam-lean only) | a Ψ₁ step ending in neither ▸, ∎ nor ☇ keeps φ, μ | `Spec.Pvm.step_exit_frame` |
| `jam_pvm::exec::psi` from `Memory::empty()` | `PVM.psi … PVM.Memory.empty` (non-vacuity of `psi_spec`: only `h64` remains) | `Refines.JamPvm.psi_empty` |
| `jam_pvm::exec::psi` from `standard_init`'s output | `PVM.standardInit` returns the bridged state, and `PVM.psi` from it (`psi_spec` with `MemInv` supplied by `standard_init_spec`: only `h64` remains) | `Refines.JamPvm.psi_standard_init` |
| (jam-lean only) | every memory row reads or writes something, in every state (the converse of `exec_nonmem_frame`) | `Spec.Pvm.exec_mem_touches` |
| `jam_pvm::exec::exec_reg` | `PVM.Program.exec` on every row with `isMemRow = false` (status via `statusOf`, pc, registers via `regsOf`, for every μ) | `Refines.JamPvm.exec_reg_spec` |
| `jam_pvm::exec::reg_imm_branch_cond`, `two_reg_branch_cond` | `PVM.Exec.regImmBranchCond`, `twoRegBranchCond` | `Refines.JamPvm.reg_imm_branch_cond_spec`, `two_reg_branch_cond_spec` |
| (jam-lean only) | non-memory rows leave μ unchanged, $\mathbf{r} = \mathbf{w} = []$ | `Spec.Pvm.exec_nonmem_frame`, `memoryException_nil` |
| `jam_pvm::control::sjump`, `branch`, `djump` | `PVM.Program.sjump`, `branch`, `djump` (status through `statusOf`, pc as `Nat`) | `Refines.JamPvm.sjump_spec`, `branch_spec`, `djump_spec` |
| bridges | lossless | `Refines.JamPvm.reg_injective`, `instr_toLean_injective`, `argFormat_toLean_injective`, `byteArray_injective` |
| `memory::Memory::empty` | `PVM.Memory.empty` | `Refines.JamPvm.empty_spec` |
| `Memory::read`, `write` | `PVM.Memory.read`, `write` (exact, explicit zeros included) | `Refines.JamPvm.read_spec`, `write_spec` |
| `Memory::readable`, `writable`, `set_page` | `PVM.Memory.readable`, `writable`; page map `insert` | `Refines.JamPvm.readable_spec`, `writable_spec`, `set_page_spec` |
| `Memory::read_n` | `PVM.Memory.readN` | `Refines.JamPvm.read_n_spec` |
| `Memory::load` (`n ≤ 8`), `store` (any `n`) | `PVM.Num.decodeLE (μ.readN a n)`, `μ.writeN a (PVM.Num.encodeLE n v)` | `Refines.JamPvm.load_spec`, `store_spec` |
| `Memory::memory_exception` | `PVM.memoryException` for one range of reads or writes | `Refines.JamPvm.memory_exception_spec` |
| memory bridges | `memoryOf` injective under `MemInv`; `access`, `byte`, `memCheckOf` injective | `Bridge.Pvm.memoryOf_injective_of_sorted`, `access_injective`, `byte_injective`, `memCheckOf_injective` |
| `pmem::PMem::empty` | `PVM.Memory.empty` | `Refines.JamPvmPMem.empty_spec` |
| `PMem::read`, `write` | `PVM.Memory.read`, `write` (exact, explicit zeros included) | `Refines.JamPvmPMem.read_spec`, `write_spec` |
| `PMem::readable`, `writable` | `PVM.Memory.readable`, `writable` | `Refines.JamPvmPMem.readable_spec`, `writable_spec` |
| `PMem::set_page` (an address; its page) | `μ.setPages (a / 4096) 1 acc` (insert, or erase for `Perm::None`) | `Refines.JamPvmPMem.set_page_spec` |
| `PMem::read_n` | `PVM.Memory.readN` | `Refines.JamPvmPMem.read_n_spec` |
| `PMem::load` (`n ≤ 8`), `store` (any `n`), in-page and octet-by-octet paths | `PVM.Num.decodeLE (μ.readN a n)`, `μ.writeN a (PVM.Num.encodeLE n v)` | `Refines.JamPvmPMem.load_spec`, `store_spec` |
| `PMem::memory_exception` | `PVM.memoryException` for one range of reads or writes | `Refines.JamPvmPMem.memory_exception_spec` |
| page-memory bridges | `pmemOf` injective under `PMemInv`; `permOf` injective | `Bridge.Pvm.pmemOf_injective_of_inv`, `permOf_injective` |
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

**Gas: mutation testing** (`cargo mutants`, run of 2026-11-29). The gas tests compare
`gas.rs` against jam-lean on two data files, both generated from the model by scripts, so a reader
can regenerate and diff them:
- the whole cost table (`scripts/gen-cost-table.lean`, `crates/jam-pvm/tests/data/cost_table.txt`);
- block and instruction costs of 400 pseudo-random and 27 hand-picked programs
  (`scripts/gen-gas-oracle.lean`, `crates/jam-pvm/tests/data/gas_oracle.txt`).

They kill 54 of the run's 67 surviving `gas.rs` mutants. The other 13 are equivalent, or
unreachable and covered only by the proofs:

| Mutant | Why it survives |
|---|---|
| `set1`, `set2`, `set3`: the first `0 \| a` → `0 ^ a` (3) | equivalent: `0 ^ a = 0 \| a` |
| `regs_ad`: delete the `TwoReg` arm | unreachable: $\mathfrak{P}_S$ cells occur only in three-register rows (jam-lean `costRow_overlapShift_format`) |
| `eval_cost`: the fallback target `-1` → `1` | unreachable: $\mathfrak{b}$ cells occur only for instructions with a static target (jam-lean `branchTarget?_of_branch`) |
| `dst`: delete the `LoadImmJump` arm | `load_imm_jump` is a terminator: no later instruction of the block reads the buffer's registers |
| `dep_done`: `k < len` → `k <= len` | unreachable: dependencies point to earlier entries (jam-lean `Sim.Inv.deps`) |
| `run`: `fuel - 1` → `fuel + 1`, `fuel / 1` (2) | the fuel never runs out from $\mathbf{x}^{\text{init}}$ (jam-lean `run_fuel_eq`), so more fuel changes nothing |
| `after_decode`: the start-slot guard → `true`, `> 0` → `>= 0` (2) | no program found where more than 5 entries are ready in one cycle (3,000 random blocks searched against jam-lean's model with the check removed); covered by `transition_spec` |
| `block_cost_opt`: `c < 1` → `c <= 1` | equivalent: both give 1 for c ≤ 1 |
| `block_cost_opt`: `c < 1` → `c == 1` | differs only when the simulation ends by cycle 3, which no block found does (the least seen is 4); covered by `block_cost_opt_spec` |

**Argument invocation $\Psi_M$** (`psi_m.rs`; GP v0.8.1 §A.8, jam-lean's `PVM.psiM`).

- **What it proves.** `Refines.JamPvm.psi_m_spec` concerns `psi_m(b, i, gas, a, host)`. It runs:
  - $Y$, standard program initialization (`blob::standard_init`, `Refines.JamPvmInit.standard_init_spec`);
  - $\Psi_H$ (`psi_h::psi_h`, `psi_h_spec`);
  - $R$, which extracts the result.

  The function returns without panicking, so it terminates. Its gas used, output (bridged by `Bridge.Pvm.invOutputOf`) and final handler state equal jam-lean's `psiM`.
- **Hypotheses.** Only these:
  - `h64`;
  - $\Psi_H$'s handler parameters `hf : f.GasNonIncreasing` and `hhost : HostRefines inst f`.

  `MemInv` comes from `standard_init_spec`. `hc`, `hi` and `hlen` are discharged inside `psi_spec`.
- **$R$ (GP v0.8.1 §A.8).**
  - $u = \varrho - \varrho'$.
  - On $\infty$ the output is $\infty$.
  - On $\blacksquare$ the output is $\mu'[\varphi'_7 \dots+\varphi'_8]$ if $\mathbb{N}_{\varphi'_7 \dots+\varphi'_8} \subseteq \mathbb{V}_{\mu'}$, and **the empty blob otherwise**. This is the paper's definition, not an error path: an unreadable output range halts with an empty result, not ☇.
  - On every other exit the output is ☇.
  - If $Y$ fails, the result is $(0, \text{☇})$.
- **Range check.** `range_readable` checks the range page by page (`range_readable_spec`, against `Memory.rangeReadable`).
- **Witnesses.** `psi_m_null`, `psi_m_panic` and `psi_m_counting` apply the theorem to `NullHost`, `PanicHost` and `CountingHost`.
- **What it does not prove.** Any concrete host function ($\Omega_\ast$); refine or accumulate semantics.
- **Tests.**
  - Cargo tests cover:
    - an invalid blob;
    - ∎ returning the arguments;
    - ∎ with an unreadable range, and ∎ with n = 0;
    - ∞;
    - ☇;
    - arguments longer than $\mathsf{Z}_I$;
    - a host call that changes the output length.
  - Difftest `psim` runs with `NullHost` on standard blobs around the Ψ test blobs: random metadata, data sections, heap and stack, sometimes corrupted.
- **Mutation testing** (`cargo mutants -f crates/jam-pvm/src/psi_m.rs`): 35 mutants, 31 caught, 2 unviable, 1 timeout (`k += 1` → `k *= 1` loops forever), 1 missed, which is equivalent: `a > 2^32` → `a >= 2^32` in `range_readable`. At `a = 2^32` the second clause `n > 2^32 - a = 0` already rejects every `n ≥ 1`, and `n = 0` returns earlier. The first run left 10 survivors in `range_readable`, all caught only by `range_readable_spec`; the `range_readable` tests now kill them.

**Host calls $\Psi_H$** (`psi_h.rs`; GP v0.8.1 §A.6, jam-lean's `PVM.psiHStar`, `PVM.psiH`).

- **What it proves.** `Refines.JamPvm.psi_h_star_spec` and `psi_h_spec` concern `psi_h_star` and `psi_h`. They parse the blob once and loop over the lead's `exec::run` on the parsed program (falling back to `exec::psi` when the blob does not parse or fails $\mathfrak{v}_{\text{blob}}$), call the handler on $\hbar \times h$, and re-enter at $\imath' + 1 + \text{skip}(\imath')$ on $\blacktriangleright$. They return without panicking, and their exit reason, index, gas, charged flag, registers, memory and handler state are jam-lean's.
- **For which handlers.** Every Rust handler (`psi_h::Host`, its state being jam-lean's context $X$) that refines a jam-lean handler `f`, stated as `Bridge.Pvm.HostRefines`, where `f` never adds gas (`f.GasNonIncreasing`).
- **What it does not prove.** It proves nothing about real host calls: the handler is a parameter, and the host functions $\Omega_\ast$ of refine and accumulate are not modelled here.
- **No fuel.** The Rust loop has no fuel. It terminates because `f` never adds gas: jam-lean's `psi_host_measure` and `runMeasure_mono_gas` give a measure that decreases at each continuing host call. A handler implementation that increased gas could loop forever. The handlers this project will use are themselves to be proved.
- **Parse once.** The blob is parsed and $\mathfrak{v}_{\text{blob}}$ checked once, up front. The loop then runs the parsed program with the lead's `exec::run` (`run_spec`), so a host call costs no re-parse. A blob that fails either check makes $\Psi$ panic with no host call (`Spec.Pvm.PsiH.psi_host_parse`), and `psi_h_star` returns `exec::psi`'s result.
- **Re-entry.** Re-entering uses `control::next` on the parsed program. It equals jam-lean's `blobNext` because the blob is constant (`blobNext_of_parse`). The index bound comes from `Spec.Pvm.PsiH.psi_host_pc_lt`: a host call exits at an index inside $\mathbf{c}$, since the `ecalli` decoded there. The bound $|\mathbf{c}| \le 2^{25}$ comes from deblob (`parse_code_le`), and `h64` supplies the rest.
- **Bridge.** `Bridge.Pvm.hostStatusOf` maps each constructor to jam-lean's, with `hostStatusOf_injective`.
- **Witnesses.** `NullHost` (always continues) and `PanicHost` refine `nullHostFn` and `panicHostFn` (`null_host_refines`, `panic_host_refines`). The corollaries `psi_h_null` and `psi_h_panic` apply the theorem to them.
- **A handler that changes everything** (`psi_h::CountingHost`, `lean/Refines/JamPvm/HostWitness.lean`). It charges 10 gas (0 below 10), sets φ₇ := h, writes octet 1 at address 0, and counts its calls in its context. It refines `countingHostFn` (`counting_host_refines`) and meets `GasNonIncreasing` (`countingHostFn_gasNonIncreasing`). `counting_host_refines` needs `h64`: the handler writes memory, and `write_spec` needs `h64`, so any memory-writing handler meets `HostRefines` only on a 64-bit target. The corollaries `psi_h_counting` and `psi_m_counting` apply Ψ_H and Ψ_M to it, with `h64` as the only remaining hypothesis (plus `MemInv` of the starting memory for Ψ_H).
- **Tests.** Cargo tests cover each of the following on its own:
  - continuing after a call (with the handler's register write and gas charge visible);
  - a handler's ☇;
  - a handler's $\infty$;
  - no host call;
  - a blob that does not parse;
  - a blob that fails $\mathfrak{v}_{\text{blob}}$.
- **Mutation testing** (session run, 2026-11-29). cargo-mutants' operators on `psi_h.rs` and `gas_charge.rs` were applied by hand and checked with `cargo test`, plus 17 extra hand mutants (24 in all). The 5 survivors were all test gaps that `psi_h_star_spec` already rules out, since it fixes the exit reason, index, gas and charged flag. Each now has a test that only it fails:
  - a handler's ☇ or ∞ returns the gas from before the call (`handler_stop_returns_handler_gas`);
  - re-entry at $\imath' + 1$ instead of `next` (`continue_reenters_after_the_immediate`);
  - the unparsable and invalid-blob fallbacks returning the entry index and charged flag instead of Ψ's $(☇, 0, \cdot, \bot)$ (`fallback_resets_index_and_charged`).

  `charge_gas` has no survivors. Its `>=` mutants (`<`, `>`, `==`), `-` mutants (`+`, `/`), the charged-flag mutants and `block_start_of(i)` → `i` all fail the gas oracle tests. Mutants that replace a whole function body are unviable, since `Status` and `HostStatus` have no `Default`.

**Hypotheses.**

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `P.code = Bridge.Pvm.byteArray code`, `P.mask = mask.val.toArray` (`hc`, `hk`) | every `Refines.JamPvm` theorem over program data | not hypotheses to discharge: they name the jam-lean `Program` whose $\mathbf{c}$ and $\mathbf{k}$ the Rust slices hold (`byteArray` is injective, `Refines.JamPvm.byteArray_injective`). In `psi_spec`, `P` is deblob's output (`Refines.JamPvmBlob.parse_spec`), so `psi_spec` has no such hypothesis |
| `n ≤ 8`, `off + n ≤ usize::MAX` | `Refines.JamPvm.read_le_spec`, `imm_at_spec`, `offset_at_spec` | inside `Refines.JamPvm.decode_spec`, whose calls use `n ≤ 8` and offsets `≤ 11`; `decode_spec` itself has only `hc`, `hk` |
| `hc : prog.code.length + 25 ≤ usize::MAX` | `Refines.JamPvm.follows_terminator_spec`, `is_block_start_spec`, `is_block_start_int_spec`, `block_start_of_spec`, `sjump_spec`, `branch_spec`, `djump_spec`, `exec_reg_spec`, `step_spec` | **discharged inside `Refines.JamPvm.psi_spec`**: `psi_bounds` derives it from deblob's $|\mathbf{c}| \le \mathsf{Z}_C$ and `h64 : 2^32 < usize::MAX`. Needed so `m + 1 + skip(m)` cannot overflow for `m < |c|` |
| `hi : i + 25 ≤ usize::MAX` | `Refines.JamPvm.next_spec`, `branch_spec`, `exec_reg_spec`, `step_spec` | **discharged inside `Refines.JamPvm.psi_spec`**: Ψ steps only where 𝔳_inst holds, so `i < |c|`, then `psi_bounds` |
| `hm : Spec.Pvm.isMemRow (Instr.toLean ins) = false` | `Refines.JamPvm.exec_reg_spec` | **discharged inside `Refines.JamPvm.step_spec`**: it runs `exec_reg` only when `exec_mem::is_mem_instr` is false (`Refines.JamPvmExecMem.exec_mem_rows`) |

**Control flow.** The `control` theorems state that the function returns `ok` and equals jam-lean's
function, under `hc` (and `hi`), for every program. `sjump_spec`, `branch_spec` and `djump_spec`
state the pair componentwise: `statusOf r.1 = (P.f …).1 ∧ r.2.val = (P.f …).2`. On their own they say
nothing about Ψ₁ or Ψ; those are `step_spec` and `psi_spec`, below, which use them.

**Execution.** `exec_reg_spec` (hypotheses `hc`, `hi`, and `hm`: the instruction is not one of
the 30 memory rows) states that `exec_reg` returns `ok` with jam-lean's status, next index and
registers, for every memory μ: these rows do not read memory. `Spec.Pvm.exec_nonmem_frame` adds that
jam-lean's result keeps μ and reads and writes nothing, so $\varepsilon^\mu = \blacktriangleright$
(`memoryException_nil`). On a memory row `exec_reg` returns (☇, ı, φ), which Ψ₁ never uses (it
dispatches those rows to `exec_mem`). Not proved here: gas, the charged flag, Ψ₁, Ψ.

**Ψ₁ and Ψ.** `Refines.JamPvm.step_spec` (Ψ₁, GP eqs. (A.7)–(A.10)) states that `exec::step` returns
`ok` and that its status, next index, gas, charged flag, registers and memory equal jam-lean's
`Program.step`, component by component, and that it preserves `MemInv`. Its hypotheses are `hc`, `hi`,
`hlen`, `h64` and `MemInv`.

`Refines.JamPvm.psi_spec` (Ψ, GP §A.1) states that for every blob `p`, index, gas, charged flag,
registers and memory, `exec::psi` returns `ok`, which means it terminates and does not panic. Every
component of its result equals jam-lean's `PVM.psi (byteArray p) …`, and `MemInv` is preserved. Its
only hypotheses are:
- `h64`: `usize` has 64 bits;
- `MemInv` of the input memory, which holds for every memory built through the API.

`hc`, `hi` and `hlen` are discharged inside the proof, using `psi_bounds` and the 𝔳_inst check made
before each step. `hm` is discharged inside `step_spec` by the dispatch on `exec_mem::is_mem_instr`.

The Rust parses the blob and checks 𝔳_blob once, then checks 𝔳_inst before each step (`run`, whose
theorem is `run_spec`). jam-lean re-runs deblob at every step; the theorem shows the two agree.
Termination is by well-founded recursion on jam-lean's measure `runMeasure`, via jam-lean's own
`step_measure_lt`. So the fallback of jam-lean's `psi`, used only if the step bound ran out, is never
involved.

**What `psi_spec` does not prove:**
- Ψ_H, the host-call loop: a host call is returned as ħ with its index, as Ψ specifies (Ψ_H is `psi_h_spec`, below).
- Ψ_M, the marshalling of arguments and results into memory.
- Any host-call semantics.
- Inputs outside the bridges' image. "Every index, gas, registers and memory" means every Rust value: the index is a `usize`, the gas a `u64`, and memory addresses and page indices are `u32`, read through `regsOf` and `memoryOf`. jam-lean's `Nat` indices beyond `usize`, and memories with addresses outside $\mathbb{N}_{2^{32}}$, are not covered.
- Allocation failure and running time. The Aeneas model of `Vec` never fails to allocate, so a real allocation failure is outside the theorem. Nothing bounds the time: memory writes insert into a sorted vector, $O(n)$ per insert.

Gas follows jam-lean's model of ϱ^Δ (`block_cost`). A 64-bit target is assumed (`h64`).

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
- **Duplicated code.** `memory.rs` has its own `SortedMap` with `u32` keys and `Copy` values. It mirrors jam-collections' `SortedMap<K, V>`, whose operations are proved by `Refines.JamCollections.sortedMap_get_spec` and `sortedMap_insert_spec`. Calling jam-collections' map directly is not possible yet: cross-crate extraction covers a dependency's trait-free functions (below), but its generic, `Key`-trait API would need one merged extraction of the workspace, deferred as a separate decision. The two maps also differ (`u32` keys, `Copy` values, a `lower_bound`/push API).
  - The copy is **not** textually identical to the original: it was written before jam-collections landed. Its `get` returns the value, not a reference, and there is no `Key` trait or `Entry` struct.
  - So it is proved on its own (`Refines.JamPvm.get_spec`, `insert_spec`), and a later switch will need transport lemmas, not `rfl`.

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `MemInv m` (both maps' keys strictly ascending) | every `Refines.JamPvm` memory theorem on an existing memory | **Discharged for every memory built through the API**: `empty_spec` establishes it; `write_spec`, `set_page_spec` and `store_spec` preserve it |
| `h64 : 2^32 < Usize.max` (usize is 64 bits) | `Refines.JamPvm.write_spec`, `set_page_spec`, `store_spec` | **64-bit target; not discharged in Lean** (Aeneas leaves the usize width open). With it, `length_le_of_sorted` (at most `2^32` distinct `u32` keys) gives Aeneas's `Vec::insert`/`push` size bound |
| `n ≤ 8` | `Refines.JamPvm.load_spec` | every load in GP §A.5 reads 1, 2, 4 or 8 octets |
| `start.val = A % 2^64` | `Refines.JamPvm.memory_exception_spec` | not a hypothesis to discharge: it names the raw index `A` whose range the Rust checks |

**Page memory** (`pmem.rs`; Lean `Bridge/JamPvm/PMem.lean`, `Spec/JamPvm/PMem.lean`, `Refines/JamPvm/PMem.lean`).
The same RAM as `memory.rs`, laid out for speed and for the recompiler's runtime. Not yet used by Ψ:
`memory.rs` will be replaced by it in a following PR, keeping the theorem statements' shape.
- **Representation.** Two two-level tables over the $2^{20}$ pages, each $2^{10}$ directories of $2^{10}$ entries:
  - `perm_dirs`: one access byte per page (`Perm::None = 0`, `Read = 1`, `Write = 2`). An absent directory means all its pages are inaccessible; a directory is allocated by the first page set accessible in it and freed when its last accessible page is set inaccessible.
  - `dirs`: page slots, each directory allocated on the first write into it. An allocated page holds its 4096 octets `data` and `mark`, the offsets written.
  - jam-lean's `write` stores explicit zeros, so `mark` records which offsets jam-lean's octet map has an entry for. An unmarked octet is 0, so `read` never looks at `mark`.
  - **Why no flat table.** Aeneas's Lean model of a vector or array is a list. With a flat $2^{20}$-entry table, `PMem::empty` did not finish in 5 minutes in the generated Lean (`vec![x; n]` is quadratic there: $2^{15}$ entries take 0.9 s), so the differential test could not run on it. Every table here has at most $2^{12}$ entries, and the $2^{10}$-entry ones are built with `vec![Slot::Empty; 1024]` (a `Slot` enum whose derived `Clone` Aeneas translates; `Option::clone` is not modelled). A recompiler runtime can keep its own flat table, proved equal to this one.
- **Bridge.** `Bridge.Pvm.pmemOf` gives jam-lean's octet map an entry at address $i$ exactly when $i$'s page is allocated and marked at $i$'s offset (`cell`), and its page map an entry at page $p$ exactly when $p$'s permission directory is allocated and holds `Read` or `Write` for $p$ (`permAt`, through `permOf`, constructor to constructor). Both maps are read through `ofList` from lists that enumerate addresses and pages in ascending order, the bridge rule's ordered-map exception.
  - `pmemOf_injective_of_inv`: injective under `PMemInv`, which rules out the ways the Rust could hold more than jam-lean's μ: an unmarked non-zero octet, an allocated page or octet directory with nothing written in it, and an allocated permission directory with no accessible page.
  - `PMemInv` is established by `empty_spec` and preserved by `write_spec`, `set_page_spec` and `store_spec`.
- **`set_page` takes an address**, not a page index, so the page is below $2^{20}$ by its type and the theorem needs no bound.
- **Fast paths.** `load` and `store` of $n$ octets that stay inside one page read and write the page's arrays directly; otherwise (across a page boundary or past $2^{32}$) they go octet by octet. Both paths are covered by `load_spec` and `store_spec`.
- **No `h64`.** The page memory never grows a vector beyond its fixed sizes, so none of its theorems needs the 64-bit hypothesis.
- **Speed** (`cargo run --release -p jam-pvm --example mem_bench [MiB]`, against `memory.rs`; one run, 4 MiB image, ns per operation): `empty()` 830 (sorted map 1); octet-by-octet image write 3.5 vs 21.6 (6×); random 8-octet loads 22 vs 1500 (69×); random 8-octet stores to fresh addresses 15 vs 4560 (312×); the access check (`memory_exception`) of an 8-octet read 3.3 vs 59 (18×). The two-level permission table costs nothing measurable over the earlier flat one (3.3 vs 3.2–3.3 ns per check), and `empty()` fell from 22 µs to under 1 µs.
- **Differential test.** `crates/jam-difftest/src/pvm_pmem.rs` / `lean/DiffTest/JamPvmPMem.lean`: 320 cases (80 memories × ε^μ, load, read_n, store), including `Perm::None` erasures, explicit zero writes, and loads and stores inside written pages, across page boundaries and past $2^{32}$. About 0.5 s per case in the generated Lean.

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `PMemInv m` | every `Refines.JamPvmPMem` theorem on an existing memory | **Discharged for every page memory built through the API**: `empty_spec` establishes it; `write_spec`, `set_page_spec` and `store_spec` preserve it |
| `n ≤ 8` | `Refines.JamPvmPMem.load_spec` | every load in GP §A.5 reads 1, 2, 4 or 8 octets |
| `start.val = A % 2^64` | `Refines.JamPvmPMem.memory_exception_spec` | names the raw index `A`, as for `memory.rs` |

**Blob** (`blob.rs`; Lean `{Spec,Bridge,Refines}/JamPvm/Blob.lean`).
- `parse_spec` is an exact equality with jam-lean's `Blob.parse?`. Every bound and check of the encoding is inside it: $\mathsf{Z}_J$, $\mathsf{Z}_C$, $z \le 4$, the lengths, exactly $\lceil |\mathbf{c}|/8 \rceil$ mask octets, and zero padding bits.
- **The jump table is lossless.** Each entry is $\mathcal{E}_z^{-1}$ of $z \le 4$ octets, so it is below $2^{32}$ (`Spec.Pvm.jumpEntries_lt`). The `u32` cast in the Rust is therefore exact, which `parse_spec` relies on.
- **Total.** `v_blob` walks the instructions with a plain loop. `v_blob_spec` proves it returns `ok` and equals jam-lean's fuelled `vBlob`, using jam-lean's `vBlobAux_fuel`. Each step moves forward and stays within $|\mathbf{k}|$ (`Spec.Pvm.next_le_size`, `skip_of_ge`).
- **Cross-crate code.** The octet decoding is jam-codec's `decode_le` and `decode_nat` (jam-pvm depends on jam-codec). The extraction leaves them external to jam-pvm's translation and imports jam-codec's Generated Lean for them (`Generated/JamPvm/FunsExternal.lean`, written by `scripts/extract.sh`; CI fails if that file declares anything), so the blob proofs use `Refines.JamCodec.decode_le_spec` and `decode_nat_spec` as they are.
- **Mutation testing.** `cargo mutants` on the deblob functions of `blob.rs` (102 mutants: 94 caught, 8 time out) leaves no survivors. (The 4 equivalent `decode_nat` mutants it used to report were in the copied codec functions; they now belong to jam-codec and are documented in `docs/jam-codec.md`.)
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
- **Difftest scope.** `pvm_std` skips accepted blobs with more than 16 heap pages or a stack over 64 KiB: the Lean interpreter's list-based maps build such a RAM far too slowly. Those inputs are covered by `standard_init_spec`, not by the difftest; rejected blobs are always kept. The Rust tests `init_fit_check_unreachable` (z = 2^16 − 1 with s = 2^24 − 1) and `init_fit_check_extremes` run `standard_init` on maximum-size heap and stack blobs, which checks the Rust performance there.

**Memory instructions** (`exec_mem.rs`; Lean `{Spec,Refines}/JamPvm/ExecMem.lean`).

| Rust (`crates/jam-pvm`) | jam-lean | Theorem |
|---|---|---|
| `exec_mem::exec_mem` (the 30 rows of §A.5.4, §A.5.6, §A.5.7, §A.5.10 that read or write $\mu$) | $\Psi_1$ once gas is charged: `Program.finalState .cont i φ μ m (memoryException μ m.reads m.writes)`, `m = P.exec i ins φ μ` | `Refines.JamPvmExecMem.exec_mem_spec` |
| `exec_mem::is_mem_instr` | `Spec.Pvm.isMemRow` (jam-lean's memory rows) | `Refines.JamPvmExecMem.exec_mem_rows` |

- **What `exec_mem_spec` proves.** For every memory instruction, program, index, registers and memory satisfying `MemInv`, the Rust returns without panicking. Its status, next index, registers and memory, read through `statusOf`, `regsOf` and `memoryOf`, equal jam-lean's: ☇ or a page fault with $\imath$, $\varphi$ and $\mu$ unchanged when an index read or written is inaccessible; otherwise the load or store and $\imath + 1 + \text{skip}(\imath)$. The resulting memory satisfies `MemInv`.
- **What it does not prove.** It says nothing about the gas stage or the other instructions. It also says nothing about what `exec_mem` does on an instruction that is not a memory row (it returns ☇ and changes nothing, which is tested but not proved). It is glued into $\Psi_1$ by the lead's `step_spec`, whose dispatch discharges `hm`.
- **Spec.** `Spec/JamPvm/ExecMem.lean` restates each row as a load (`loadMut`) or a store (`storeMut`) at jam-lean's raw index (possibly $\ge 2^{64}$), with two proved normalisations: $\mathcal{E}_n(v \bmod 2^{8n}) = \mathcal{E}_n(v)$ (`encodeLE_mod`), and §A.5.10's signed loads $\mathcal{Z}^{-1}_8(\mathcal{Z}_n(\cdot))$ written as $\mathcal{X}_n(\cdot)$ (`u64_signed_eq_sext`). The Rust takes the raw index mod $2^{64}$ (`wrapping_add`), which is all `memory_exception_spec` needs, and casts it to `u32` for the octets (`readN_congr`, `writeN_congr`).
- **Tests.** Each rejection path has its own test in `exec_mem.rs`: load panic below $2^{16}$, load fault, load straddling into an inaccessible page, store to a read-only page (only the write check rejects it), store panic, store straddle, and a non-memory instruction. Further tests cover each row's result, sign extension, stores writing only the low octets, wrapping mod $2^{64}$ and mod $2^{32}$, and the next index through skip. Differential block: `pvm_exec_mem.rs` / `DiffTest/JamPvmExecMem.lean`.
- **Mutation testing.** `cargo mutants` on `exec_mem.rs`: 46 mutants, 43 caught, 3 unviable, none surviving.

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `hm : is_mem_instr ins = ok true` | `Refines.JamPvmExecMem.exec_mem_spec` | the caller's dispatch: `exec_mem_rows` says it holds exactly on jam-lean's memory rows |
| `hinv : MemInv mem` | `Refines.JamPvmExecMem.exec_mem_spec` | type invariant; established by `empty_spec` and by the standard initialisation (`Refines.JamPvmInit.standard_init_spec`, which returns `MemInv` of its RAM), preserved here: `exec_mem_spec` returns `MemInv` of the new memory |
| `hi : i + 25 ≤ usize::MAX` | `Refines.JamPvm.next_spec`, `branch_spec`, `exec_reg_spec`, `step_spec` | **discharged inside `Refines.JamPvm.psi_spec`**: Ψ steps only where 𝔳_inst holds, so `i < |c|`, then `psi_bounds` |
| `h64 : 2^32 < Usize.max` | `Refines.JamPvmExecMem.exec_mem_spec` | **64-bit target; not discharged in Lean**, as for the memory theorems |

**Equivalent mutants.** These `cargo mutants` survivors from the CI run of 2026-11-29 cannot change any
result, so no test or proof can tell them apart from the original:

| Mutant | Why equivalent |
|---|---|
| `alu.rs` `max`, `max_u`, `min`, `min_u`: `<` → `<=` | when the two operands are equal, both branches return the same value |
| `decode.rs` `min4`: `x < 4` → `x <= 4` | at `x = 4` both branches return 4 |
| `operands.rs` `zeta`, `mask_ext`: `i < len` → `i <= len` | at `i = len` the second conjunct `off < len - i = 0` is false, so the result is unchanged |
| `operands.rs` `skip`: `j < 24` → `j <= 24` | the extra iteration at `j = 24` returns 24, as the loop's exit does |
| `control.rs` `follows_terminator`: `d < 25` → `d <= 25` | at `d = 25`, `next(m) ≤ m + 25 = n − 1 < n`, so the extra iteration can never return true. `follows_terminator_loop_spec` still rejects it, because its invariant is `d ≤ 25` |
| `control.rs` `is_block_start_int`: `b > usize::MAX` → `b >= usize::MAX` | `is_block_start(usize::MAX)` is false anyway: `is_instr_start` needs `usize::MAX < |c|`, which no slice satisfies |

The other 28 survivors in these files are rejected by proofs. Each now also has a test, in
`tests::ci_mutant_kills`:
- `-> 0` and `-> 1` for the 12 wrappers of §A.5.10, each rejected by its `Refines.JamPvmAlu.<op>_spec`;
- `control.rs` `is_instr_start` `<=` (`is_instr_start_spec`);
- `control.rs` `is_block_start_int` `b <= 0` and `b == 0` (`is_block_start_int_spec`);
- `control.rs` `block_start_of` `n >= 0` (`block_start_of_spec`).
