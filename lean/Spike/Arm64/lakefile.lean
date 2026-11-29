import Lake
open Lake DSL

/-! M0 spike (ARM64): the PVM `add_64` template proved against LNSym's Armv8 model.

Standalone: not part of `lean/`'s build or AxiomCheck. LNSym and jam-lean are fetched at pinned
commits at build time; nothing is vendored. Build with `lake build` here; `Spike/Add64.lean`
ends with `#print axioms` for its two theorems. -/

-- LNSym (Apache-2.0), Armv8 AArch64 model in Lean 4. Upstream pins v4.35.0; it builds unpatched
-- at v4.36.0.
require lnsym from git
  "https://github.com/leanprover/LNSym" @ "9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e"

-- jam-lean at the commit `lean/` pins.
require «jam-lean» from git
  "https://github.com/ascrivener/jam-lean" @ "224d892090f64a14f425bc58638a0eb3844e960d"

package «spike-arm64» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Spike where
  globs := #[.submodules `Spike]
