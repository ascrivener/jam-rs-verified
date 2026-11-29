import Lake
open Lake DSL

/-! ISA-dependent proofs of the PVM recompiler's ARM64 backend (decision D6 in
`docs/recompiler-core.md`): everything that needs LNSym lives here, so `lean/` stays ISA-free.

* `JamRecompArm64/Encode.lean`: LNSym's decoder inverts the proved Rust encoder.

Pins: the Lean toolchain and Aeneas as in `../lean` (this package requires it by path); LNSym at a
fixed commit of the fork `ascrivener/LNSym` (branch `pvm-recompiler`). -/

-- LNSym (Apache-2.0), the Armv8 AArch64 model, at the PVM-recompiler fork.
require lnsym from git
  "https://github.com/ascrivener/LNSym" @ "8145a38cef88855d4392ccdc038eef3808d62418"

-- The main proof package, required last so that Mathlib's dependency versions take precedence
-- over those LNSym's doc tooling pins (Cli).
-- Aeneas output, Spec, Bridge and Refines (and through it Aeneas, Mathlib
-- and jam-lean at its pins).
require «jam-rs-verified» from "../lean"

package «jam-rs-verified-isa» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib JamRecompArm64 where
  globs := #[.andSubmodules `JamRecompArm64]
