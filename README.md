# jam-rs-verified

Provably correct Rust components of a JAM node, proved equal to the Lean model
[jam-lean](https://github.com/ascrivener/jam-lean) (Gray Paper v0.8.1).

The Rust code is written in a provable style. [Aeneas](https://github.com/AeneasVerif/aeneas)
(with Charon) translates it into pure Lean functions, and Lean theorems prove those functions equal
to jam-lean's definitions. The long-term target is jam-lean's state-transition function, with
cryptography kept as a parameter.

**Status.** The pipeline (Rust → Charon → Aeneas → Lean, proof against jam-lean) runs end to end in
CI.

**Editing the two tables below.** Each table has rows grouped by crate, with crates in alphabetical
order. A crate edits only its own rows. A new crate appends its rows in its alphabetical place and
does not touch shared prose, which describes the layout per crate and does not list crates. Full
statements, hypotheses and tests are on each crate's page, `docs/<crate>.md`.

| Crate | GP | What is proved, by theorem (all in `lean/Refines/`) | Details |
|---|---|---|---|
| `crates/jam-codec` | Appendix C | ℰ_l `encode_fixed_spec`; ℰ `encode_nat_spec`; ℰ(↕b) `encode_var_spec`; seq/varSeq `encode_seq_spec`, `encode_var_seq_spec`; ℰ⁻¹ `decode_nat_spec`; `workResult_encode_refines`, `workDigest_encode_refines`, `refineContext_encode_refines`, `workItem_encode_refines`, `availabilitySpec_encode_refines`, `workReport_encode_refines`; `hash_lt_spec`, `hashSet_from_sorted_spec`, `hashDict_from_sorted_spec`, `hashSet_as_slice_spec`, `hashDict_as_slice_spec` (all `Refines.JamCodec.*`) | [docs/jam-codec.md](docs/jam-codec.md) |
| `crates/jam-collections` | (Std maps/sets, sorting) | `SortedMap`/`SortedSet` refine `Std.ExtTreeMap`/`ExtTreeSet`: `sortedMap_{empty,from_sorted,get,contains,insert,remove,len,is_empty,as_slice}_spec`, `sortedSet_{empty,from_sorted,from_vec,contains,insert,remove,len,is_empty,as_slice}_spec`; sorting `merge_sort_spec` (= `List.mergeSort`), `sort_dedup_spec` (= `eraseDups.mergeSort`); invariant for every API-built value `mapBuilt_inv`, `setBuilt_inv`; key instances `u32_keyRefines`, `octets32_keyRefines` (all `Refines.JamCollections.*`) | [docs/jam-collections.md](docs/jam-collections.md) |
| `crates/jam-pvm`: ALU (`alu.rs`) | §A.5.9, A.5.10, A.5.13 | `Refines.JamPvmAlu.three_reg_alu_spec` (§A.5.13, 41 rows), `two_reg_imm_alu_spec` (§A.5.10), `two_reg_alu_spec` (§A.5.9); per-row `<op>_spec` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: argument invocation Ψ_M (`psi_m.rs`) | §A.8 | **Ψ_M `Refines.JamPvm.psi_m_spec`** (Y, then Ψ_H, then the result; terminates; hypotheses `h64` and Ψ_H's handler parameters `hf`, `hhost` only; witnesses `psi_m_null`, `psi_m_panic`, `psi_m_counting`); `range_readable_spec` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: blob (`blob.rs`) | §A.1 (eq. `deblob`), §A.7 (Y) | `parse_spec`, `v_inst_spec`, `v_blob_spec`, `deblob_spec` (all `Refines.JamPvmBlob.*`); Y: `parse_std_spec`, `standard_init_spec` (`Refines.JamPvmInit.*`); bridge `Bridge.Pvm.jamBlobOf_injective`; observation `Spec.Pvm.standardInit_fit_never_fails` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: control flow (`control.rs`) | §A.3–A.4 | `next_spec`, `is_instr_start_spec`, `follows_terminator_spec`, ϖ `is_block_start_spec`, `is_block_start_int_spec`, 𝔏 `block_start_of_spec`, `sjump_spec`, `branch_spec`, `djump_spec` (all `Refines.JamPvm.*`) | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: decoding (`operands.rs`, `instr.rs`, `decode.rs`) | §A.1, A.5 | `sext_spec`, `zeta_spec`, `mask_ext_spec`, `skip_spec`, `read_le_spec`, `imm_at_spec`, `format_of_spec`, `offset_at_spec`, `decode_spec`, `reg_idx_spec`, `instr_toLean_injective` (all `Refines.JamPvm.*`) | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: exec_mem (`exec_mem.rs`) | §A.4–A.5 (30 memory rows, ε^μ) | `Refines.JamPvmExecMem.exec_mem_spec` (Ψ₁ after the gas stage, for the 30 load/store rows), `exec_mem_rows` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: execution and Ψ (`exec.rs`) | §A.1, A.4–A.5 | **Ψ `psi_spec`** (every blob, index, gas, flag, registers and memory; terminates; hypotheses `h64` and `MemInv` only); Ψ₁ `step_spec`; non-memory rows `exec_reg_spec` (for every memory μ), `reg_imm_branch_cond_spec`, `two_reg_branch_cond_spec`; frame `Spec.Pvm.exec_nonmem_frame`, `step_exit_frame` (all `Refines.JamPvm.*` unless named) | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: gas (`gas.rs`, `gas_charge.rs`) | §A.9–A.10 | cost table `cost_row_spec`, instruction costs `instr_cost_spec`, block cost ϱ^Δ `block_cost_spec`, `block_cost_opt_spec` (`Refines.JamPvm.Gas.*`); gas stage of Ψ₁ `Refines.JamPvm.charge_gas_spec` (eq. (A.8)) | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: host calls Ψ_H (`psi_h.rs`) | §A.6 | `Refines.JamPvm.psi_h_star_spec`, `psi_h_spec` (for every handler satisfying `HostRefines` and `GasNonIncreasing`; witnesses `psi_h_null`, `psi_h_panic`); the host-exit index `Spec.Pvm.PsiH.psi_host_pc_lt`. Says nothing about real host calls (Ω_*), which are a parameter | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: memory (`memory.rs`, page-based) | §A.1 (μ) | RAM page by page (two-level tables), equal to jam-lean's `PVM.Memory` operation by operation: `empty_spec`, `read_spec`, `write_spec`, `readable_spec`, `writable_spec`, `set_page_spec` (jam-lean's `setPages` for one page, ∅ included), `read_n_spec`, `load_spec`, `store_spec` (both on the in-page and the octet-by-octet paths), `memory_exception_spec` (all `Refines.JamPvm.*`); bridge `Bridge.Pvm.memoryOf_injective_of_inv`, `permOf_injective` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-pvm`: T (`terminator.rs`) | §A.3 | `Refines.JamPvm.is_terminator_spec` | [docs/jam-pvm.md](docs/jam-pvm.md) |
| `crates/jam-recomp-arm64`: encoder (`encode.rs`) | (Arm ARM C4; recompiler, docs/recompiler-core.md) | the Rust `encode` computes the spec word `Refines.JamRecompArm64.Encode.encode_spec` (and never fails, `Refines.JamRecompArm64.encode_ok`), little-endian bytes `encode_le_spec`; checked constructors `Imm2_new_spec` … `Imm26_new_spec`, literals `Imm2_lit_spec` … `Imm26_lit_spec`; branch fields `imm26_offset_spec`, `imm19_offset_spec`, `b_short_spec`, `bcond_short_spec`, `cbz_short_spec`, far jump `jump_far_spec`. In `lean-isa/` (over LNSym): its decoder inverts the encoder, `RecompArm64.Encode.decode_encWord`, `encode_correct`; bridge `lnsymOf_injective`; the far jump executes to its target, `RecompArm64.JumpFar.jump_far_steps` | [docs/jam-recomp-arm64.md](docs/jam-recomp-arm64.md) |
| `lean-isa/` ARM64 target and ALU templates (assembly level; Rust `alu.rs` not yet) | §A.5.9, §A.5.10, §A.5.13 (ALU rows) on ARM64 (LNSym) | **Assembly level, for 68 of the 79 ALU rows; not yet connected to the Rust emitter.** The ARM64 `Target` (φ_k in X0–X12, ϱ X19, bases X20–X23, the return address X24, `Cfg` = no LNSym error) is well-formed, `Recomp.Arm64.wellFormed`. For every backend and every context the compiler can produce for a covered row, the template placed at `entryL i` runs one gas-free Ψ₁ step within a `Segment` (namespace `Recomp.Arm64`: `alu_templateOKAsm`, from `alu_rows_template`, `nat_body3`, `bodyOK_imm`). The assembly-level obligation gives `TemplateOK`'s byte-level form given the encoder theorem: `templateOKOn_of_asm`, `templateOK_iff_on`. Row semantics as `BitVec 64`: `Spec.Pvm.row_*_bv`, `immMap`/`twoRegImmAlu_immMap` (lean/Spec/Recomp/AluBv.lean) | [docs/recompiler-core.md](docs/recompiler-core.md) |
| `crates/jam-shuffle` | Appendix F | ℱ `shuffle_spec`; 𝒬_l `seq_from_hash_spec`; ℱ(s, h) `shuffle_hash_spec` (all `Refines.JamShuffle.*`) | [docs/jam-shuffle.md](docs/jam-shuffle.md) |
| `crates/jam-trie` | Appendix D | B `branch_spec`; L `leaf_spec` (witness `leaf_model`); bit `bit_spec`; M `merkle_spec`, `root_spec` (witness `root_model`), `root_dict_spec`; `SortedEntries` constructor `from_sorted_spec`; `root_sorted_spec` (witness `root_sorted_model`) (all `Refines.JamTrie.*`) | [docs/jam-trie.md](docs/jam-trie.md) |
| `lean/Recomp` (recompiler core; no Rust yet) | §A.1, §A.4 (Ψ, Ψ₁) against an abstract ISA | **Conditional on the per-target backend obligations; those are shown satisfiable by a toy PVM-level target (`RecompilerCore.Toy.toy_obligations`, applied in `toy_simulation`, `toy_psi`), not yet by ARM64.** `RecompilerCore.core_simulation_holds` (per-index `ChargeOK`/`InstrOK`/`PanicEntryOK` ⇒ native run reaches its first return, writes confined, related to `PVM.psi`); `compile_correct_of_backend` (`LayoutSpec` + per-target `TemplateOK`/`ChargeTemplateOK`/`StubsOK` + `CodeSub` ⇒ `compile_correct`); `relDeterminate`, `exitDeterminate` (relations determine the PVM state up to `Equiv32`); `Spec.Recomp.step_of_cont`, `step_of_ne_cont`, `freeStep_nonmem`, `invocationResult_congr32`; Ψ respects GP's equality of RAM `Spec.Recomp.psi_agree32`, Ψ₁ keeps page modes `freeStep_pages` | [docs/recompiler-core.md](docs/recompiler-core.md) |

**Preconditions to discharge.** Every hypothesis of a theorem beyond "the output fits", with the
theorems that carry it and how it is (or will be) discharged:

| Crate | Hypothesis | Carried by | Status |
|---|---|---|---|
| `jam-codec` | `prerequisites` strictly ascending (`hsorted`) | `Refines.JamCodec.refineContext_encode_refines`, `workReport_encode_refines`, `hashSet_as_slice_spec` | **Discharged for every `HashSet` built through the API**: `Refines.JamCodec.hashSet_from_sorted_spec` proves that `HashSet::from_sorted v` returns `Some v` exactly when `v` is strictly ascending in jam-lean's order (`compare` on octet sequences; `hash_lt_spec` shows the Rust comparison is that unsigned lexicographic order), else `None`; `HashSet::empty` is trivially ascending. Still to come: the proved `RefineContext` decoder, which will establish the order, so decode-then-encode needs no hypothesis. |
| `jam-codec` | `segment_root_lookup` keys strictly ascending (`hkeys`) | `Refines.JamCodec.workReport_encode_refines`, `hashDict_as_slice_spec` | **Discharged for every `HashDict` built through the API**: `Refines.JamCodec.hashDict_from_sorted_spec`, likewise on keys. Still to come: the proved `WorkReport` decoder. |
| `jam-collections` | `KeyRefines inst bk`: the `Key` instance's `key_cmp` returns `compare` of the bridged keys, without panicking | every `Refines.JamCollections` theorem on lookup, insertion, removal, `from_sorted`, `from_vec` and sorting | **Discharged per instance**: `u32_keyRefines` (`u32` ↦ `Nat`), `octets32_keyRefines` (`[u8; 32]` ↦ `List UInt8`); corollaries `sortedMap_insert_u32`, `sortedMap_get_octets32`, `sortedMap_remove_octets32_bytes`, `sortedSet_insert_octets32`, `sort_dedup_u32` apply the theorems to them |
| `jam-collections` | `CloneTotal cv`: the value type's `clone` does not fail (a dropped placeholder: Aeneas models no shrinking `Vec` operation but `resize`) | `Refines.JamCollections.sortedMap_remove_spec`, `mapBuilt_inv` | **Discharged per instance**: `cloneTotal_vec_u8` (`Vec<u8>`), `cloneTotal_u32` (`u32`); applied in `sortedMap_remove_octets32_bytes` |
| `jam-collections` | `hcap`: the map or set has fewer than `usize::MAX` elements | `Refines.JamCollections.sortedMap_insert_spec`, `sortedSet_insert_spec` | **physical bound, not discharged** (memory capacity) |
| `jam-collections` | `MapInv` / `SetInv`: bridged keys strictly ascending | every `Refines.JamCollections` theorem on an existing map or set | **Discharged for every value built through the API**: established by `empty`, `from_sorted` (`sortedMap_from_sorted_spec`, `sortedSet_from_sorted_spec`) and `from_vec`, preserved by `insert`/`remove`; `mapBuilt_inv`, `setBuilt_inv` |
| `jam-pvm` | `MemInv m`: the memory's two top tables have $2^{10}$ entries, every allocated permission directory has an accessible page, every allocated octet directory has $2^{10}$ slots and an allocated page, and every allocated page has a marked octet and 0 at every unmarked one | every `Refines.JamPvm` memory theorem on an existing memory, `Refines.JamPvmExecMem.exec_mem_spec`, `Refines.JamPvm.step_spec`, `run_spec`, `psi_spec`, `psi_h_star_spec`, `psi_h_spec` (type invariant; `Bridge.Pvm.memoryOf_injective_of_inv` needs it; established by `empty`/standard init, preserved by `exec_mem_spec`, `step_spec` and `psi_spec`, which returns `MemInv` of the new memory; across host calls, `HostRefines` assumes `MemInv` on the memory it is given and re-establishes it on the memory it returns) | **Discharged for every memory built through the API**: `empty_spec` and `Refines.JamPvmInit.standard_init_spec` establish it; `write_spec`, `set_page_spec`, `store_spec` preserve it |
| `jam-pvm` | `h64 : 2^32 < Usize.max` (usize is 64 bits) | `Refines.JamPvm.step_spec`, `run_spec`, `psi_spec`, `Refines.JamPvm.psi_empty`, `psi_standard_init`, `psi_h_star_spec`, `psi_h_spec`, `psi_h_null`, `psi_h_panic`, `psi_m_spec`, `psi_m_null`, `psi_m_panic`, `psi_h_counting`, `psi_m_counting` | **64-bit target; not discharged in Lean** (Aeneas leaves the usize width open) |
| `jam-pvm` | `hc`/`hk` (program data): `P.code = Bridge.Pvm.byteArray code`, `P.mask = mask.val.toArray` | `Refines.JamPvm.decode_spec`, the operand, blob and control theorems over program slices | not assumptions about the input: they name the jam-lean program `P` whose $\mathbf{c}$ and $\mathbf{k}$ the slices hold (`byteArray_injective`). **Discharged before `psi_spec`**: there `P` is deblob's output (`Refines.JamPvmBlob.parse_spec`, `as_program_spec`), and `psi_spec` has no such hypothesis |
| `jam-pvm` | `n ≤ 8`, `off + n ≤ usize::MAX` | `Refines.JamPvm.read_le_spec`, `imm_at_spec`, `offset_at_spec` | **discharged before `psi_spec`**, inside `Refines.JamPvm.decode_spec`, whose calls use `n ≤ 8` and offsets `≤ 11` |
| `jam-pvm` | `n ≤ 8` | `Refines.JamPvm.load_spec` | **discharged before `psi_spec`**, inside `Refines.JamPvmExecMem.exec_mem_spec`: every load of GP §A.5 reads 1, 2, 4 or 8 octets |
| `jam-pvm` | `hA : start.val = A % 2^64` | `Refines.JamPvm.memory_exception_spec` | not an assumption about the input: it names jam-lean's raw index `A` whose range the Rust checks. **Discharged before `psi_spec`**, inside `Refines.JamPvmExecMem.exec_mem_spec`, which computes `start` as `A mod 2^64` (`wrapping_add`) |
| `jam-pvm` | `hc : prog.code.length + 25 ≤ Usize.max` | `Refines.JamPvm.follows_terminator_spec`, `is_block_start_spec`, `is_block_start_int_spec`, `block_start_of_spec`, `sjump_spec`, `branch_spec`, `djump_spec`, `charge_gas_spec`, `Refines.JamPvm.exec_reg_spec`, `step_spec` | **Discharged inside `Refines.JamPvm.psi_spec`**: `Refines.JamPvm.psi_bounds` derives it from deblob's bound $|\mathbf{c}| \le \mathsf{Z}_C$ and `h64` |
| `jam-pvm` | `hm : is_mem_instr ins = ok true` | `Refines.JamPvmExecMem.exec_mem_spec` | **Discharged inside `Refines.JamPvm.step_spec`** (its dispatch); `Refines.JamPvmExecMem.exec_mem_rows` says it holds exactly on jam-lean's memory rows |
| `jam-pvm` | `hm : Spec.Pvm.isMemRow (Instr.toLean ins) = false` (a non-memory row) | `Refines.JamPvm.exec_reg_spec` | **Discharged inside `Refines.JamPvm.step_spec`**, which runs `exec_reg` only when `exec_mem::is_mem_instr` is false (`Refines.JamPvmExecMem.exec_mem_rows`) |
| `jam-pvm` | `hi : i + 25 ≤ Usize.max` | `Refines.JamPvm.next_spec`, `branch_spec`, `Refines.JamPvmExecMem.exec_mem_spec`, `Refines.JamPvm.exec_reg_spec`, `step_spec` | **Discharged inside `Refines.JamPvm.psi_spec`**: Ψ steps only where 𝔳_inst holds, so `i < |c|`, and `Refines.JamPvm.psi_bounds` gives it for every such `i` |
| `jam-pvm` | `256 · (\|c\| + 2) ≤ usize::MAX` (`hlen`) | `Refines.JamPvm.Gas.block_cost_spec`, `block_cost_opt_spec`, `Refines.JamPvm.charge_gas_spec`, `step_spec` | **Discharged inside `Refines.JamPvm.psi_spec`**: `Refines.JamPvm.psi_bounds` (and `Refines.JamPvm.Gas.hlen_of_deblob`) derives it from deblob's \|c\| ≤ Z_C = 2^25 and the shared platform fact `h64 : 2^32 < usize::MAX`. Satisfiable on every platform for code of at most 2^23 octets (`Refines.JamPvm.Gas.hlen_of_small`). It keeps the `u64` cycle counter, the fuel and the reorder buffer's length in range |
| `jam-pvm` | `hhost : HostRefines inst f`: the Rust handler refines jam-lean's handler `f` under the bridges and keeps `MemInv` | `Refines.JamPvm.psi_h_star_spec`, `psi_h_spec`, `psi_m_spec` | **parameter; discharged per concrete host function when Ω_* are proved (refine/accumulate)**. Satisfiable: `Refines.JamPvm.null_host_refines`, `panic_host_refines`, applied in `psi_h_null`, `psi_h_panic`; and, by a handler that changes gas, registers, memory and its context, `counting_host_refines` (no hypotheses), applied in `psi_h_counting`, `psi_m_counting` |
| `jam-pvm` | `hf : f.GasNonIncreasing`: the handler never returns more gas than it was given (jam-lean's own predicate) | `Refines.JamPvm.psi_h_star_spec`, `psi_h_spec`, `psi_m_spec` | **parameter; discharged per concrete host function when Ω_* are proved (refine/accumulate)**; every handler of the paper charges a non-negative amount. Termination of the Rust loop rests on it. Satisfiable: `nullHostFn_gasNonIncreasing`, `panicHostFn_gasNonIncreasing`, `countingHostFn_gasNonIncreasing` |
| `jam-recomp-arm64` | `hx : x.WF`: every `ImmN` field of the instruction is below 2^N | `Refines.JamRecompArm64.Encode.encode_spec`, `encode_le_spec`; in `lean-isa/` it is carried by the subtype `WfInst` (`RecompArm64.Encode.decode_encWord`, `encode_correct`) | **type invariant, established by the checked constructors** (`Imm2_new_spec` … `Imm26_new_spec`, `Imm2_new_lt` … `Imm26_new_lt`) and the offset helpers (`imm26_offset_spec`, `imm19_offset_spec`, `jump_far_spec`); fields with no bound (registers, enums, `imm16 : u16`) need none. Satisfiable: every instruction those constructors build |
| `jam-shuffle` | `Bridge.HashRefines` on the `Hasher` instance: its `hash256` returns `JAM.Blake2b.hash256` of every input, without panicking | `Refines.JamShuffle.seq_from_hash_spec`, `Refines.JamShuffle.shuffle_hash_spec` | the Blake2b implementation a node plugs in, which is trusted, not proved (see below). The hypothesis is satisfiable: `Bridge.hashRefines_model` gives an instance (jam-lean's own hash) and `Refines.JamShuffle.shuffle_hash_model` applies the theorem to it |
| `jam-trie` | `Bridge.HashRefines`, as for `jam-shuffle` | `Refines.JamTrie.leaf_spec`, `merkle_spec`, `root_spec`, `root_dict_spec`, `root_sorted_spec` | as for `jam-shuffle`; satisfiable: `Refines.JamTrie.leaf_model`, `root_model` and `root_sorted_model` apply the theorems to `Bridge.hashRefines_model` |
| `jam-trie` | trie keys of 31 octets (the Rust type `[u8; 31]`, not a hypothesis) | every `Refines.JamTrie` theorem | nothing to discharge for state keys, which are 31 octets (GP §D.1); jam-lean's trie functions also accept other key lengths, which these theorems do not cover |
| `jam-trie` | trie entries in strictly ascending key order (`hs : KeysAscending d`) | `Refines.JamTrie.root_dict_spec` | **Discharged for every `SortedEntries` built through the API**: `SortedEntries::from_sorted` checks it (`Refines.JamTrie.from_sorted_spec`), and `Refines.JamTrie.root_sorted_spec` states the result for every value it builds, with no order hypothesis |
| `jam-trie` | indices in bounds (`hidx`) and `depth + fuel ≤ usize::MAX` (`hb`) | `Refines.JamTrie.merkle_spec` | `root`, which passes `0..|d|` with fuel 248 from depth 0 (`Refines.JamTrie.root_spec`) |
| `lean/Recomp` | the per-index obligations `ChargeOK`, `InstrOK`, `PanicEntryOK` | `RecompilerCore.core_simulation_holds` | **satisfiable** (toy witness: `RecompilerCore.Toy.toy_obligations` for every blob, applied in `toy_simulation`, `toy_psi`). For a real target, discharged by `obligations_of_backend` from `LayoutSpec` (compiler, piece 5) and `TemplateOK`/`ChargeTemplateOK`/`StubsOK`/`CodeSub` (ARM64 templates and encoder, pieces 2–3); **ARM64 instance pending** |
| `lean/Recomp` | `CodeSub T`, `LayoutSpec L B p`, `TemplateOK T B`, `ChargeTemplateOK T B`, `StubsOK T B`, `T.WellFormed` | `RecompilerCore.compile_correct_of_backend`, `obligations_of_backend` | **witness pending** (the ARM64 instance; the toy witness above meets the per-index obligations directly, not these backend-level ones). Each is a per-target or compiler obligation, not an assumption about inputs |

**Layout.** `crates/` is the Cargo workspace. `lean/` is the Lean project (Lean v4.36.0) that requires
jam-lean and Aeneas at pinned commits: `Generated/` is Aeneas output, `Spec/` characterises jam-lean's functions (the only part of jam-lean the proofs use), `Bridge/` relates Aeneas's types
to jam-lean's, `Refines/` holds the theorems, and `AxiomCheck.lean` checks that every module under `Refines/`,
`Spec/` and `Bridge/` is imported and that every theorem there uses only `propext`,
`Classical.choice` and `Quot.sound`; CI also rejects `sorry`, `admit` and `native_decide` outside
`Generated/`. `tools/aeneas-pin` pins Aeneas, Charon and the rustc
nightly; `scripts/extract.sh` regenerates `lean/Generated` (CI fails if the result differs).

**What is proved and what is trusted.** Theorems relate the Aeneas translation of the Rust source
to jam-lean. The Rust compiler (rustc/LLVM), Charon's reading of Rust, Aeneas's translation and
Aeneas's models of the Rust standard library are trusted, not proved. So is cryptography: the Rust
takes hashes through traits, and the theorems assume the implementation computes jam-lean's function
(`Bridge.HashRefines`). The implementation used in tests and the differential test, the `blake2`
crate, is trusted and tested (the differential test checks it against jam-lean's Blake2b), not
proved. The Lean kernel and toolchain (Lean v4 at the pinned version, which checks every proof) are
trusted too. Finally, the theorems say the Rust equals jam-lean; that jam-lean faithfully models the
Gray Paper v0.8.1 is assumed here, not proved (jam-lean is tested against the paper's test vectors,
which is evidence, not proof).

**The recompiler adds to the trusted base** (`lean/Recomp`, `crates/jam-recomp-arm64`;
docs/recompiler-core.md §4). Its theorems are about the emitted machine code as run by an ISA model
in Lean, so the following are trusted:
- **The ISA model.** That is LNSym's decoder and instruction semantics for the instructions the
  recompiler emits, including the instructions our LNSym fork adds. The additions are validated
  against Arm's sail-arm model and real ARM64 hardware.
- **The CPU's conformance** to Armv8.0-A for that subset.
- **The OS-level steps of code installation:** the code mapped read-execute and never writable, the
  computed bytes landing where the model's program map says, and the instruction-cache flush.
- **The OS's non-interference:** preemption and signals preserve state, and no other writer touches
  the module's memory during a call.
- **The Rust-to-native call boundary**, including the trampoline setting the exit register (X24 on
  ARM64) to the return address.

These are exactly what the stated hypothesis `NativeCall` covers. The values the runtime writes
(relocated entries, the djump table, the page table) are not trusted: they are computed by runtime
Rust whose proof is still to come (piece 4).

**Differential tests.** The trusted base is also tested. `crates/jam-difftest` runs the compiled Rust
functions on boundary and pseudo-random inputs, and `lean/DiffTest.lean` runs the executable Lean that
Aeneas generated from them on the same inputs (one module per crate on each side:
`crates/jam-difftest/src/<crate>.rs`, `lean/DiffTest/<Crate>.lean`). CI fails on any difference. This guards rustc, Charon,
Aeneas and its standard-library models empirically, on the tested inputs only; it is evidence, not
proof.

**Mutation testing.** `.github/workflows/mutants.yml` runs `cargo mutants` on each crate nightly
and on demand (Actions → Mutation testing). Each crate's surviving mutants are in the run summary and
the `mutants-<crate>` artifact; a survivor is a finding (a missing test, or dead code).

Licensed under the [Apache License 2.0](LICENSE).
