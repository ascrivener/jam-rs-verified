import Lake
open Lake DSL

/-! ISA-dependent proofs for the PVM recompiler (docs/recompiler-core.md, decision D6).

Kept out of `lean/` so the target-neutral core stays ISA-free and its build fast.

* `RecompArm64/Encode.lean`: LNSym's decoder inverts the proved Rust encoder.
* `RecompArm64/Target.lean`, `RecompArm64/Templates/<Group>.lean`: the ARM64 target and the
  template lemmas (template children).

LNSym is Adam's fork (`ascrivener/LNSym`, branch `pvm-recompiler`), pinned by commit. -/

-- LNSym fork: Armv8 AArch64 model, extended with the instructions the templates need.
require lnsym from git
  "https://github.com/ascrivener/LNSym" @ "53f5ee3e8c9b896c0df19dab527da02c26a1f58f"

-- The main package (Generated, Spec, Bridge, Refines, Recomp). Required after LNSym so that
-- Mathlib's dependency pins (Cli) take precedence over those of LNSym's doc tooling, which
-- `lake exe cache get` needs.
require «jam-rs-verified» from "../lean"

package «jam-rs-verified-isa» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib RecompArm64 where
  globs := #[.andSubmodules `RecompArm64]
