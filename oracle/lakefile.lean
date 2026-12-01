import Lake
open Lake DSL

/-! The crypto oracle: jam-lean's own crypto, compiled, checked against the compiled Rust.

`crates/jam-difftest` writes case lines with the Rust's results; `oracle` recomputes each with
jam-lean's reference functions (natively compiled, independent of Aeneas) and reports
disagreements. The interpreted differential test (`lean/DiffTest.lean`) checks the Rust against
its Aeneas translation; this checks it against jam-lean directly, fast enough for the full case
counts (and, later, the ring VRF's pairings).

jam-lean is pinned at the same commit as in `../lean/lakefile.lean` (CI checks they agree). -/

require «jam-lean» from git
  "https://github.com/ascrivener/jam-lean" @ "8a129dc72a5be43074792c3d1c9a8cc1c704237b"

package oracle where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_exe oracle where
  root := `Oracle
