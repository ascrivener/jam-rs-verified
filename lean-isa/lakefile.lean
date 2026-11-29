import Lake
open Lake DSL

/-! ISA-dependent proofs for the PVM recompiler (docs/recompiler-core.md, decision D6).

Kept out of `lean/` so the target-neutral core stays ISA-free and its build fast.

* `RecompArm64/Target.lean`: the ARM64 `Target` instance over LNSym (register assignment, `Cfg`).
* `RecompArm64/Templates/<Group>.lean`: assembly-level template lemmas, per group.

LNSym is Adam's fork (`ascrivener/LNSym`, branch `pvm-recompiler`), pinned by commit. -/

-- LNSym fork: Armv8 AArch64 model, extended with the instructions the templates need.
require lnsym from git
  "https://github.com/ascrivener/LNSym" @ "495319c75564fe74dddcb3df6f0a03e9dfb839ef"

-- The main package: the recompiler core interface (`Recomp.Core.*`) and `Spec`.
require «jam-rs-verified» from "../lean"

package «jam-rs-verified-isa» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib RecompArm64 where
  globs := #[.andSubmodules `RecompArm64]

/-- The binary-proof spike (docs/spike-binary.md): rustc's ARM64 output proved equal to the Aeneas
    translation of the same Rust functions, over LNSym. -/
@[default_target]
lean_lib BinarySpike where
  globs := #[.andSubmodules `BinarySpike]
