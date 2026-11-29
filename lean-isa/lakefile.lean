import Lake
open Lake DSL

/-! ISA-dependent proofs for the PVM recompiler (docs/recompiler-core.md, decision D6).

Kept out of `lean/` so the target-neutral core stays ISA-free and its build fast.

* `RecompArm64/Target.lean`: the ARM64 `Target` instance over LNSym (register assignment, `Cfg`).
* `RecompArm64/Templates/<Group>.lean`: assembly-level template lemmas, per group.

LNSym is Adam's fork (`ascrivener/LNSym`, branch `pvm-recompiler`), pinned by commit. -/

-- LNSym fork: Armv8 AArch64 model, extended with the instructions the templates need.
require lnsym from git
  "https://github.com/ascrivener/LNSym" @ "8145a38cef88855d4392ccdc038eef3808d62418"

-- The main package: `Spec` (jam-lean characterisations, incl. `Spec/Recomp/*`) and, once the core
-- child lands it, the core interface in `Recomp/Core`.
require «jam-rs-verified» from "../lean"

-- The frozen core interface. TEMPORARY: the reviewed spike, until the core child moves it into
-- `lean/Recomp/Core/` (decision D6); this `require` then points at that.
require «recompiler-core» from "../lean/Spike/RecompilerCore"

package «jam-rs-verified-isa» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib RecompArm64 where
  globs := #[.andSubmodules `RecompArm64]
