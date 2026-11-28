# jam-rs-verified

Provably correct Rust components of a JAM node, proved equal to the Lean model
[jam-lean](https://github.com/ascrivener/jam-lean) (Gray Paper v0.8.1).

The Rust code is written in a provable style. [Aeneas](https://github.com/AeneasVerif/aeneas)
(with Charon) translates it into pure Lean functions, and Lean theorems prove those functions equal
to jam-lean's definitions. The long-term target is jam-lean's state-transition function, with
cryptography kept as a parameter.

**Status.** The pipeline (Rust → Charon → Aeneas → Lean, proof against jam-lean) runs end to end in
CI. One line per crate; each crate's page lists its theorems, hypotheses and tests.

| Crate | GP | What is proved | Details |
|---|---|---|---|
| `crates/jam-codec` | Appendix C | ℰ, ℰ_l, var/seq/varSeq, the ℰ decoder, and the work-result, work-digest, refinement-context, work-item, availability-spec and work-report encoders, against jam-lean | [docs/jam-codec.md](docs/jam-codec.md) |
| `crates/jam-shuffle` | Appendix F | ℱ (Fisher–Yates) equals `JAM.Shuffle.shuffle`, no hypotheses | [docs/jam-shuffle.md](docs/jam-shuffle.md) |

**Layout.** `crates/` is the Cargo workspace. `lean/` is the Lean project (Lean v4.36.0) that requires
jam-lean and Aeneas at pinned commits: `Generated/` is Aeneas output, `Spec/` characterises jam-lean's functions (the only part of jam-lean the proofs use), `Bridge/` relates Aeneas's types
to jam-lean's, `Refines/` holds the theorems, and `AxiomCheck.lean` checks that every module under `Refines/`,
`Spec/` and `Bridge/` is imported and that every theorem there uses only `propext`,
`Classical.choice` and `Quot.sound`; CI also rejects `sorry`, `admit` and `native_decide` outside
`Generated/`. `tools/aeneas-pin` pins Aeneas, Charon and the rustc
nightly; `scripts/extract.sh` regenerates `lean/Generated` (CI fails if the result differs).

**What is proved and what is trusted.** Theorems relate the Aeneas translation of the Rust source
to jam-lean. The Rust compiler (rustc/LLVM), Charon's reading of Rust, Aeneas's translation and
Aeneas's models of the Rust standard library are trusted, not proved.

**Differential tests.** The trusted base is also tested. `crates/jam-difftest` runs the compiled Rust
functions on boundary and pseudo-random inputs, and `lean/DiffTest.lean` runs the executable Lean that
Aeneas generated from them on the same inputs (one module per crate on each side:
`crates/jam-difftest/src/<crate>.rs`, `lean/DiffTest/<Crate>.lean`). CI fails on any difference. This guards rustc, Charon,
Aeneas and its standard-library models empirically, on the tested inputs only; it is evidence, not
proof.

Licensed under the [Apache License 2.0](LICENSE).
