# Checking the proof yourself

This page is for someone who wants to check, without trusting us or our CI, that the Rust
`import_block` in this repository is proved to compute what jam-lean's `JAM.importBlockWith` computes.
Steps 1 and 2 take about 15 minutes, most of it the build.

The claim being checked is the headline theorem
`Refines.JamBlock.Wrapper.import_block_spec_interp` (`lean/Refines/JamBlock/Wrapper.lean`). What it
assumes, and what you have to trust whatever you check, is in the README ("What is proved and what is
trusted", and the jam-block rows of "Preconditions to discharge"). This page covers what you *can*
check, in six steps:

1. the proofs build and use only Lean's three standard axioms;
2. the statement says what we say it says, and its right-hand side is jam-lean's, at a pinned commit;
3. the bridge between Rust values and jam-lean values does not make the statement weaker than it looks;
4. the hypotheses can all hold at once;
5. the Lean the theorems are about is what Charon and Aeneas produce from the Rust in `crates/`;
6. (testing, not proof) the compiled Rust agrees with the published v0.8.1 trace vectors.

## What you need

- [elan](https://github.com/leanprover/elan) (the Lean version manager). `lean/lean-toolchain` pins
  Lean `v4.36.0`, and elan installs it on the first `lake` command.
- About 10 GB of free disk (most of it Mathlib's prebuilt cache, which Aeneas's library depends on).
- Time. With Mathlib's cache, a cold build of jam-lean, Aeneas's library and our proofs takes
  about 15 minutes on an Apple M-series laptop (measured from a fresh clone on 2026-12-02: 4 min
  for the Mathlib cache, 10 min for `lake build`; 8,555 theorems checked).
- For step 5 only: Linux on x86_64 (the pinned Aeneas release is a Linux x86_64 build) and rustup.
- For step 6 only: a Rust toolchain (stable).

## 1. Build the proofs and check the axioms

```bash
git clone https://github.com/ascrivener/jam-rs-verified
cd jam-rs-verified
git checkout a640338          # the announced commit; or any later main commit
cd lean
lake exe cache get            # Mathlib's prebuilt cache (otherwise Mathlib builds from source)
lake build
lake env lean AxiomCheck.lean
```

`lake build` exits non-zero if any proof fails to check. `AxiomCheck.lean` then goes through every
theorem in this repository's proof layers (`Refines`, `Spec`, `Bridge`, `Recomp`). It fails if one
depends on any axiom other than `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx` (an
unfinished proof), no `Lean.ofReduceBool` (from `native_decide`, which trusts the compiler) and none
of the axioms in Aeneas's library. It also fails if some `.lean` file in those layers is not
imported, so no file escapes the check.

## 2. Read the statement

```bash
lake env lean Verify.lean
```

[`lean/Verify.lean`](lean/Verify.lean) prints what Lean actually elaborated, so you don't depend on
how the source reads:

- **The full statement** (`#check`). Its conclusion has the form

  ```
  import.import_block … rp S h k inv ancestors s b ⦃ p =>
    Lifts (fun st => (stateOf st.1, importTrace st.2)) p.1
      (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf …)) chain (stateOf s) (blockOf b)) ∧ … ⦄
  ```

  `import.import_block` is the Aeneas translation of the Rust function (`crates/jam-block/src/import.rs`).
  The `⦃ p => … ⦄` form (Lean prints it as `Aeneas.Std.WP.spec (import_block …) fun p => …`) is a
  total-correctness statement in Aeneas's monad: the function returns (no panic, no divergence),
  and the value it returns satisfies the predicate.
- **Its axioms** (`#print axioms`), checked as well as printed: only the three standard ones.
- **Where the right-hand side comes from.** `Verify.lean` fails unless `JAM.importBlockWith`,
  `JAM.cryptoFor` and `JAM.ringDomainOf` are defined in jam-lean's modules (`JAM.*`), not in this
  repository. The function on the right is jam-lean's; its arguments are the Rust values converted
  by our bridges (`stateOf`, `blockOf`, `Work.paramsOf`), which step 3 is about.

**Which jam-lean.** `lean/lakefile.lean` requires jam-lean from
`https://github.com/ascrivener/jam-lean` at commit `8a129dc72a5be43074792c3d1c9a8cc1c704237b`, and
`lean/lake-manifest.json` records the same revision. After the build, confirm the checkout Lake used:

```bash
git -C .lake/packages/jam-lean rev-parse HEAD      # 8a129dc72a5be43074792c3d1c9a8cc1c704237b
git -C .lake/packages/jam-lean remote get-url origin
```

`JAM.importBlockWith` is in jam-lean's `JAM/BlockImport.lean`, and `JAM.cryptoFor` and
`JAM.ringDomainOf` are in `JAM/Model.lean`. How faithfully jam-lean follows the Gray Paper is a
separate question: see jam-lean's README and its audits. This repository trusts it.

## 3. Check the bridge

The two sides have different types: Aeneas's translation of the Rust structs, and jam-lean's
records. The statement relates them through bridge functions. The weak point to look for is a bridge
that throws information away. If `stateOf` sent every state to the same value, for example, the
theorem would say almost nothing.

- `Bridge.Block.Lifts` (`lean/Bridge/JamBlockError.lean`, printed by `Verify.lean`): on `Ok a`,
  jam-lean returns `.ok (f a)`; on `Err x`, jam-lean returns the corresponding error. It never holds
  of the Rust's `Internal` error, so the theorem also rules that case out.
- `stateOf` (`lean/Bridge/JamBlockState.lean`), `blockOf` (`lean/Bridge/JamBlockType.lean`) and
  `importTrace` (`lean/Bridge/JamBlock.lean`) convert field by field (lists, maps and integers to
  jam-lean's types): read them.
- `Refines.JamBlock.TraceSorted.import_block_lift_injective` (printed by `Verify.lean`) proves that
  on success, the Rust result is the only state and trace satisfying the invariants that maps to
  jam-lean's result. So jam-lean's answer determines the Rust answer: the bridge loses nothing on
  the result. It takes exactly the headline's hypotheses.

## 4. Check the hypotheses can hold together

A theorem with contradictory hypotheses is true and useless. The hypotheses are listed one per row
in the README ("Preconditions to discharge", jam-block rows), with what each one means.
`Refines.JamBlock.Wrapper.import_block_spec_witness` (same file) shows they can all hold at once
(all but `h64`, which says the target is 64-bit). It instantiates them at a small concrete state, an
empty block and the tiny parameters. As its docstring says, that witness only reaches the *reject*
path under the real cryptography. Step 6's trace replay is the evidence for accepted blocks, and it
is testing, not proof.

## 5. Check the Lean is the Rust

The theorems are about `lean/Generated/`, which Charon and Aeneas produce from `crates/`. Our CI
regenerates it on every run and fails on any difference ("lean/Generated is up to date"). To redo
that yourself, on Linux x86_64:

```bash
scripts/extract.sh --install       # pinned Aeneas release and rustc nightly (tools/aeneas-pin)
scripts/extract.sh                 # regenerate lean/Generated from crates/
git status --porcelain lean/Generated    # expect no output
```

`extract.sh` checks that `aeneas` and `charon` report the versions pinned in `tools/aeneas-pin`
before it runs. Rust's compiler, Charon and Aeneas themselves stay in the trusted base: the proof is
about the Rust *as Aeneas translates it*, not about the machine code rustc emits.

## 6. Run the Rust against the test vectors (testing)

```bash
scripts/check-srs.sh              # the ring VRF's SRS file equals ark-vrf's published copy
JAM_TRACES_V081="$(scripts/fetch-traces.sh)" \
  cargo test --locked --release -p jam-vectors --test traces -- --ignored --nocapture
```

The second command replays the 1000 blocks of the v0.8.1 trace vectors (jam-test-vectors PR #117,
pinned at `af66762`) through the compiled `import_block` with the real cryptography, and fails on any
post-state root mismatch. The theorems treat the SRS as data (hypothesis `hSrs`); the first command
is what ties that data to a published file.

## The ARM64 recompiler variant

`Recomp.Arm64.import_block_wrapper_spec` (in `lean-isa/`) is the same statement with the PVM run
through the proved ARM64 recompiler. It has its own build and axiom check:

```bash
cd lean-isa
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

It adds to the trusted base the LNSym ARM64 model, a CPU that behaves as that model says, and the
small native runtime's contract (README, "The recompiler adds to the trusted base").

## If something doesn't check

Open an issue with the command, its output and the commit you checked out.
