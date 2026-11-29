# Recompiler spike: RV64 side

> **Spike code, not part of any claim. add64_template assumes DecodeAddSpec and LpadReadable, and execute-level theorems inherit RiscvExtras' 70 axioms.**

Two-week spike (docs/recompiler-scoping.md, "First concrete step"), RV64 half. Written 2026-11-29.
Code: `lean/Spike/Rv64/` (a standalone lake project, outside the main build and AxiomCheck) and
`scripts/spike-rv64-gen.sh`. Nothing generated is committed.

## Summary for the ARM64-vs-RV64 decision

- **The model is usable.** The official Sail RISC-V model (sail-riscv master) translates to Lean
  and builds at our Lean v4.36.0 after two small patches. Its `execute`, `fetch` and `try_step`
  are ordinary total definitions. Reasoning about `execute` and the register file is cheap: the
  `add` execute lemma is 6 lines and elaborates in about 1 s, kernel-only.
- **Decoding is the problem.** The generated decoder `encdec_backwards` is one 31k-line monadic
  term that tries the ~1000 instruction clauses in order. I could make `simp` (kernel-checked
  lemmas plus one meta-level pre-simproc) walk only the taken path and reduce it to exactly the
  intended result for `add`. Elaboration then ran out of memory (15 GB, killed after 17 min) after
  the rewriting had finished, in what looks like proof-term post-processing over the huge term.
  `decode_add` is therefore **not proved**. The `add_64` theorem carries it as an explicit
  hypothesis, `DecodeAddSpec`.
- **Axioms.** Every theorem that mentions the model's `execute` inherits all 70
  `RiscvExtras.lean` axioms (FP, LR/SC reservations, randomness, terminal I/O), because `#print
  axioms` follows `execute`'s definition into its FP branches. Our three-axiom rule therefore
  fails for any execute-level theorem until those `axiom`s become `opaque` constants: a
  generated-code patch, not attempted here. Register-file and bit-level lemmas are clean.
- **Cost per instruction (estimate).** If decoding is solved once, per R-type opcode: an `execute`
  lemma (about 6 lines, about 1 s), a semantic lemma relating it to jam-lean's row (5–30 lines,
  depending on the op), and a decode lemma. The decode lemma is the open cost: about 25 lines of
  per-opcode simp set, with no working elaboration yet.
- **Recommendation input.** RV64 via Sail is smooth for semantics and blocked on decoding. Two
  fixes look promising, neither tried:
  1. A **decode table proved against the Sail decoder once, by evaluation**. Kernel reduction
     follows only the taken branch, so concrete words should be cheap. The recompiler emits few
     encodings per template, and register fields are a 5-bit parameter.
  2. A **small hand-written decoder proved equal to Sail's per instruction form**. This is the
     Isla-style summary the scoping report already suggests for ARM.

  Either needs the `axiom` → `opaque` patch for the three-axiom rule. If the ARM64 side (LNSym)
  has a decoder that is a plain match on bits, that is a real advantage for it.

## 1. Generating and building the model

Pins (in `scripts/spike-rv64-gen.sh`):

| Component | Pin |
|---|---|
| Sail (rems-project/sail) | `996bda46` (master, 2026-11-26), built from source with opam (OCaml 4.14.1) |
| sail-riscv (riscv/sail-riscv, BSD-2) | `e81a4367` (master, 2026-11-26) |
| lean-sail (rems-project/lean-sail) | `e4745c82` (tag v10); builds unchanged at Lean v4.36.0 (6 s) |
| Lean | v4.36.0 |

**What had to be patched.**
1. **Sail's Lean backend**, one line (`lean/Spike/Rv64/patches/sail-regtype-exist.patch`). The
   new Sdtrig register `written_trigger_index : option((trigger_index, tdata))` has a `range`
   synonym whose bound is a configuration constant. It reaches `State.id_of_regtyp` as an
   existential type and fails with "Unsupported register type". The patch names the underlying
   type; it only affects the generated field name.
2. **Generated output, whitespace only.** Lean v4.36 rejects a structure-update field whose value
   starts to the left of the field name. Sail's pretty-printer produces that 19 times
   (`{ pma with …, read_idempotent := ⏎ true, … }`). The script joins those lines, and only inside
   `{ … with … }` updates: newline-separated structure literals depend on their columns, and
   joining every `:= ⏎` broke `Events.lean`.

**Candidate upstream report** (outward-facing, Adam's call): Sail `996bda46`, `src/lib/state.ml`,
`id_of_regtyp` — add the case

```
  | Typ_exist (_, _, t') -> id_of_regtyp builtins t'
```

so that sail-riscv `e81a4367`'s `register written_trigger_index : option((trigger_index, tdata))`
generates Lean (full patch: `lean/Spike/Rv64/patches/sail-regtype-exist.patch`).

Upstream sail-riscv's own Lean CI builds the same target with Sail "latest"
(`.github/workflows/compile-lean.yml`, `.github/actions/sail-setup`). The register-type failure
suggests that combination currently fails on master, but I did not check upstream CI runs.

**Size and time** (4 cores, 15 GB):

| | Full model (`--all-modules`) |
|---|---|
| Generated Lean | 178 files, 179,913 lines (50 MB); `InstsEnd.lean` 75k lines |
| Sail generation | 429 s cold, 131 s with Sail's z3 cache warm |
| `lake build` | 379 jobs, 581 s summed module time. Longest: `InstsEnd` 181 s, `PlatformConfig` 72 s, `Defs` 52 s. Wall time about 5 min on 4 cores (built incrementally across patch attempts; no single clean timed build) |
| Build output | 161 MB (`.olean` 125 MB) |

**Restricting to RV64IM + Zba/Zbb.** `SAIL_MODULES` takes module names (`I_insts;M_insts;Zba;Zbb;…`;
plain `M` selects only the parent module). Sail closes the set over `requires`. `postlude` (which
holds the step and the decoder) requires `FD_instructions`, `H_insts`, `Zaamo`, `Zalrsc`, Zicbom
and others, so F, D, H, the vector register file and A remain. A first try
(`I;M;Zba;Zbb;postlude;main`) generated 139 files and 103k lines (`InstsEnd` 28k), but it lacked
the M instructions, because of the module name. The corrected run died when the machine ran out
of memory alongside a proof job, and I did not retry. The restriction saves about 40%; it does not
yield a small model.

**Layout proposed.** `lean/Spike/Rv64/` is its own lake project. It requires jam-lean at the main
project's pin, plus `.gen/Lean_RV64D` as a path dependency, produced by
`scripts/spike-rv64-gen.sh` (gitignored together with `.work/` and `.lake/`). The main `lean/`
lakefile and AxiomCheck are untouched. Vendoring was not needed.

## 2. Is the model usable in proofs?

- **No `partial def`** anywhere in the generated code.
- **Loops.** The only do-notation `while` (opaque to proofs) is the top-level `loop`, which runs
  until HTIF signals done. `try_step`, `run_hart_active`, `fetch` and `execute` use `for … in`
  over ranges and `untilFuelM` (fuel-bounded), so they are transparent. Some functions
  (`currentlyEnabled`, `hartSupports`, `get_xLPE`) are well-founded recursions (`termination_by`),
  so they unfold by their equation lemmas but not by `rfl`.
- **Semantics.** `SailM` is lean-sail's *ArchSem* free monad (`FreeM` over register, memory and
  choice effects), not a state monad. State comes from lean-sail's sequential interpreter
  `interpretSailEffects`: registers in an `ExtDHashMap`, memory a byte map with no protection.
  The spike's theorems are about that interpreter.
- **The decoder reads state.** On the way to `add` the decoder evaluates the Zicfilp
  landing-pad guard `currentlyEnabled Ext_Zicfilp`. That reads `cur_privilege` and then
  `mseccfg`, `menvcfg` or `senvcfg` before the bit test fails. So decode is an effect tree, not a
  pure function of the word, and a state-level theorem needs those reads to succeed
  (`LpadReadable`).
- **Decoding `add` needs `rd ≠ 0`**: `add x0, x0, x2..x5` are the Zihintntl hints, which decode
  earlier. This is automatic under any mapping into x1–x31.
- **The `encdec_*` decoders are `noncomputable`** in the proof build, so the
  `--lean-noncomputable-function` flags of sail-riscv's CMake apply.

## 3. The `add_64` template

Files (589 lines in all, about 60 of them proof script beyond definitions and statements):

| File | Lines | Contents | Elaboration |
|---|---|---|---|
| `Spec.lean` | 19 | `exec_add64_regs`: jam-lean's `add_64` sets ω_D to ω_A + ω_B (the only use of jam-lean) | 0.6 s |
| `Regs.lean` | 268 | register view `xreg`/`getX`/`setX` of x1–x31, `xreg_injective`, `getX_setX`; `interp_rX`, `interp_wX` (what `rX_bits`/`wX_bits` do under the interpreter; 31 generated cases each) | 8 s |
| `Decode.lean` | 181 | `encAdd` (the emitted word); bit-level lemmas; monad laws for `FreeM`; `reg_bind`; the `bindWhnfPre` simproc | 3 s |
| `Add64.lean` | 121 | `execute_add`, `Agrees`, `LpadReadable`, `DecodeAddSpec`, `add64_template`, `add64_fixed` | 0.8 s |

**Statement (`Rv64Spike.add64_template`).** Assume:
- `m : Fin 13 → Fin 31` is injective (PVM ω_i lives in RV64 `x(m i + 1)`);
- the model state `s` agrees with ω (`Agrees m ω s`), and the landing-pad read succeeds without
  changing state (`LpadReadable s`);
- `DecodeAddSpec` holds.

Then interpreting `ext_decode (encAdd x_d x_a x_b) >>= execute` from `s` returns
`ok RETIRE_SUCCESS (setX s (m d) (ω_A + ω_B))`, and that state agrees with
`(P.exec pc (.threeReg .add64 a b d) ω μ).regs`. `setX` changes only that register, so memory and
every other register are unchanged. `add64_fixed` instantiates this with the fixed mapping
ω_0…ω_12 ↦ x5…x17.

**Not covered.** The proof does not include `DecodeAddSpec` (a hypothesis), fetch, pc/nextPC, gas,
or the step function. `LpadReadable` is not discharged and has no witness state yet. The three
hypotheses are spike-only and are not in README's preconditions table.

**Axioms** (`lean/Spike/Rv64/AxiomCheck.lean`): `getX_setX`, `interp_rX`, `interp_wX`,
`extract_beq`, `reg_bind` and `Spec.exec_add64_regs` use only `propext`, `Classical.choice` and
`Quot.sound`. `execute_add`, `add64_template` and `add64_fixed` additionally list the 70 axioms
of sail-riscv's `handwritten_support/RiscvExtras.lean` (`riscv_f*`, `load/match/cancel_reservation`,
`get_16_random_bits`, `plat_term_write`, `sys_enable_experimental_extensions`), because they
mention `execute`. No `bv_decide`, `native_decide` or `decide +native` is used; the one
meta-level piece is the `dsimproc` `bindWhnfPre`, which only rewrites by definitional unfolding.

## 4. The decode stall

What worked (kernel-checked throughout):
- Bit-blasting each guard (`x == c` ↦ a conjunction of per-bit comparisons, through the named
  functions `allBits`/`eqBitAt`, so simp never rewrites under a binder with a symbolic bit index).
- Pre-rewrites `freeM_bind_ite` and `freeM_bind_assoc`, plus `reduceIte`, so each guard is
  decided before simp enters its branches.
- `reg_bind` for register fields, and `uop_matches_OP` (a `match` on literal bit patterns that
  simp does not decide).
- A pre-simproc that reduces `pure a >>= f` and the following `match` at once, so the rest of the
  clause chain (about 30k lines) is never visited.

With these, simp walks the 11 clauses before `add` in about 2,000 rewrites and 15–20 s, and its
result is exactly `do _ ← currentlyEnabled Ext_Zicfilp; pure (RTYPE (rs2, rs1, rd, ADD))`. After
that, Lean used 100% CPU and growing memory until the out-of-memory kill at 17 min. This happened
whether or not the right-hand side was simplified, and with `cleanup.letToHave false`. My
hypothesis: some post-processing over the proof term (`instantiateMVars`, cleanup, or type
inference across the ~2,000 congruence steps) loses sharing of the 31k-line continuation. Not
confirmed: the spike was stopped there. Each wrong turn before that also showed how fragile this
is: one undecided guard makes simp traverse the entire rest of the decoder.

## 5. What would scale to the other ~139 opcodes

- **Reusable as is:** the register view and `interp_rX`/`interp_wX`; `interp_bind`; the state
  relation `Agrees`; the composition proof. It is the same for every three-register ALU template
  (`add64_template`'s second half is 8 lines).
- **Per opcode, cheap:** `execute_<op>` (unfold `execute_Make_instruction_R`, about 1 s) plus the
  arithmetic link to jam-lean's `threeRegAlu` row. That link is trivial for add/sub/and/or/xor.
  Shifts, compares, mulh, div/rem and the 32-bit `W` forms need BitVec↔Nat lemmas with
  `bv_omega`/`simp` and no bit-blasting: likely 10–40 lines each, the same kind of work as
  `crates/jam-pvm`'s existing ALU proofs.
- **Per opcode, unsolved:** the decode lemma (see §4 and the two options in the summary). This
  dominates the cost estimate, and I cannot put a number on it yet.
- **Not started:** fetch (vmem/PMP/PMA in the model), pc update and multi-instruction sequences
  (`try_step` reads interrupts, triggers and more CSRs, which means more `LpadReadable`-style
  hypotheses), loads and stores, and branches.

## Reproducing

```
scripts/spike-rv64-gen.sh            # needs opam, cmake, z3, libgmp-dev, elan; ~10 min first time
cd lean/Spike/Rv64 && lake update && lake build && lake env lean AxiomCheck.lean
```
