import Lake
open Lake DSL

/-! Statement sketches for the target-neutral core of the PVM recompiler
(`docs/recompiler-core.md`).

Standalone: not part of `lean/`'s build or AxiomCheck. Every theorem here is written as a
`def … : Prop` and is never proved: these are statements for review, not results.
jam-lean is fetched at the commit `lean/` pins; nothing else is required. -/

require «jam-lean» from git
  "https://github.com/ascrivener/jam-lean" @ "8a129dc72a5be43074792c3d1c9a8cc1c704237b"

package «recompiler-core» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib RecompilerCore where
  globs := #[.andSubmodules `RecompilerCore]
