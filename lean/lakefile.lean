import Lake
open Lake DSL

/-! Proofs that the Aeneas translation of the Rust crates equals jam-lean's model.

* `Generated/<Crate>/`: Aeneas output (`scripts/extract.sh`), committed, never hand-edited.
* `Spec/`: characterisation lemmas about jam-lean's functions; the only interface `Refines/` uses.
* `Bridge/`: lemmas relating Aeneas's types to jam-lean's.
* `Refines/<Crate>.lean`: the refinement theorems.

Pins: Aeneas and the Lean toolchain as in `../tools/aeneas-pin`; jam-lean at a fixed commit. -/

-- Aeneas's Lean library (pulls in Mathlib v4.36.0).
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "b434e6e83413c88a359dd15a2068885ccc4744c2" / "backends/lean"

-- jam-lean's model (`PVM`, `JAM`); only the modules we import are built.
require «jam-lean» from git
  "https://github.com/ascrivener/jam-lean" @ "8a129dc72a5be43074792c3d1c9a8cc1c704237b"

package «jam-rs-verified» where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Generated where
  globs := #[.submodules `Generated]

lean_lib Spec where
  globs := #[.submodules `Spec]

lean_lib Bridge where
  globs := #[.submodules `Bridge]

/-- The differential-test checkers (`DiffTest/<Crate>.lean`), run by `DiffTest.lean`. -/
@[default_target]
lean_lib DiffTestLib where
  globs := #[.submodules `DiffTest]

@[default_target]
lean_lib Refines where
  globs := #[.andSubmodules `Refines]

/-- The recompiler's target-neutral core (`docs/recompiler-core.md`): the abstract ISA, the
    PVM ↔ machine relations, the obligations and the core simulation theorem. ISA-free: the
    LNSym-dependent proofs live in a separate package (decision D6). -/
@[default_target]
lean_lib Recomp where
  globs := #[.andSubmodules `Recomp]

/-- The differential test (`DiffTest.lean`), compiled: `lake exe difftest CASES`. -/
lean_exe difftest where
  root := `DiffTest
