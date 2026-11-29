# Recompiler piece 2a (ALU templates): handoff note

Session: https://claude.ai/code/session_01FAPLsdTfDsCtbBMTn8KW3z (child of the recompiler parent).
Delete this file when piece 2a is finished.

## Where things stand (2026-11-29)

- **PR #77 merged** (e08ed34). load_imm/load_imm_64 are now proved on `claude/recomp-alu-rust`
  (`loadImm_template`, `body_movConst`, Spec `freeStep_loadImm*`, `isTerminator_of_decode_loadImm*`).
- PR #77 (branch `claude/recomp-alu`) was the Lean side.
  - What it adds:
    - lean-isa `Target.lean`, `Step.lean`, `Insts.lean` and `Templates/Alu.lean`;
    - `lean/Spec/Recomp/AluBv.lean`;
    - a README row.
  - Rebased onto main after #76, #78 and #79. `TemplateOKOn`/`TemplateOKAsmOn` carry #76's `InCode stubBase` and `i < 2^32` hypotheses.
  - Merge on green, after reading notifications.
- **Branch `claude/recomp-alu-rust`** (stacked on #77; open its PR once #77 merges, rebasing with `git rebase --onto origin/main <old #77 head>`):
  - `crates/jam-recomp-arm64/src/templates/alu.rs`:
    - mirrors lean-isa `aluBody` for the 68 proved rows;
    - also emits the 11 unproved rows, plus load_imm and load_imm_64 (MOVZ+3×MOVK into X_a);
    - emits one NOP for instructions outside group 0. That case is unreachable via `templates::group`. It makes `alu_len_pos` hold for every input.
  - `lean/Refines/JamRecompArm64/Alu.lean`:
    - `AppendsLe` combinators;
    - `body_ok`: body is ok, with 1 ≤ length ≤ 40.
  - `Templates.lean` alu section: `alu_len_ok`, `alu_emit_len`, `alu_len_mono`, `alu_len_pos`. The compiler child's placeholders use the same names; whichever PR merges second drops the duplicate.
  - `lean-isa/RecompArm64/Templates/AluRust.lean`: **`Recomp.Arm64.alu_templateOK : TemplateOKOn arm64Backend AluRows`**, with no hypotheses. Statement approved by the parent. Supporting lemmas: `body_lnsym`, `emit_eq_body`, `aluRows_preimage`, `rustInstr_toLean`, `emit_facts`.
  - AxiomCheck: lean 2705, lean-isa 758 theorems, three axioms only.
  - The PR's Claims section must state the NOP fallback, "unreachable via dispatch", and the lemma that shows it. That lemma is `emit_eq_body`: covered rows go to `templates.alu.body`. Point also to `templates.group`.

## Open items, in order

1. Merge #77. Then open the PR for `claude/recomp-alu-rust`: Claims section, mirroring the PR template.
2. Add the remaining rows to `AluRows` (approved by the parent):
   - mulUpperSS/UU/SU, rotL32, div/rem U/S 32, reverseBytes, the leading- and trailing-zero counts (32 and 64), countSetBits32/64 (load_imm/load_imm_64 done).
   - For each: an `exec_*` lemma in `Insts.lean` (kernel-only, no `bv_decide`/`native_decide`), a `row_*_bv` in `AluBv.lean`, then the row in `Templates/Alu.lean` and `AluRust.lean`.
   - The Rust for these is already written (see `alu.rs`). The popcount SWAR is about 33 instructions.
3. Optional: switch the 32-bit sign extension to SXTW and use the flag lemmas from LNSym `PVMLemmas` (now on the pin, 495319c). This would drop the duplicate flag lemmas in `Insts.lean`.

## Decisions made (parent-approved)

- ctxBaseReg = X23. The ALU template has no tail; it relies on #74's contiguity hypothesis.
- `AluBv.lean` is imported from `lean/Recomp.lean`.
- Bridges:
  - no new bridge;
  - `alu_templateOK` uses `Bridge.Pvm.Instr.toLean` together with right inverses proved by `cases`;
  - the encoder bridge is `lnsymOf` on `WfInst`.
- The NOP fallback for out-of-group instructions is accepted; load_imm/load_imm_64 belong to this group.
- The LNSym pin is owned by the encoder child (#79 done).

## Proof tactics worth knowing

- Aeneas compiles `let (a, b) := p` to `Aeneas.Std.uncurry`; add it to `simp` to reduce.
- `push_ok` (AluRust) rewrites `Vec.push` on short vectors; `lnsym_simp` evaluates `lnsymOf` on the forms used.
- In macros, identifiers are hygienic. That is why there are three `appends*` macros, each defined after the lemmas it calls.
