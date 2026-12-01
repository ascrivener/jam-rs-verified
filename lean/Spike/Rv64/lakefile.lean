import Lake
open Lake DSL

/-! Spike code, not part of any claim. add64_template assumes DecodeAddSpec and LpadReadable, and execute-level theorems inherit RiscvExtras' 70 axioms.

Recompiler spike, RV64 side (docs/spike-rv64.md). A standalone project, kept out of the main
`lean/` build and its AxiomCheck: it needs the Sail RISC-V model's Lean translation, which
`scripts/spike-rv64-gen.sh` generates into `.gen/Lean_RV64D` (not committed). -/

package «rv64-spike» where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- jam-lean at the commit the main project pins (only `PVM` is used).
require «jam-lean» from git
  "https://github.com/ascrivener/jam-lean" @ "8a129dc72a5be43074792c3d1c9a8cc1c704237b"

-- The generated Sail RISC-V model (RV64), which itself requires lean-sail at a pinned commit.
require Lean_RV64D from ".gen/Lean_RV64D"

@[default_target]
lean_lib Rv64Spike where
  globs := #[.andSubmodules `Rv64Spike]
