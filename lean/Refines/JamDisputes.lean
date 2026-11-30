import Refines.JamDisputes.Basic
import Refines.JamDisputes.Main

/-! # `crates/jam-disputes` refines jam-lean's disputes transition (GP v0.8.1 §10)

* `Basic`: the signed messages, one verdict's checks `check_verdict_spec`, the verdict list
  `verdicts_spec`.
* `Main`: the posterior `posterior_spec`, the culprits' and faults' checks, $\rho^\ddagger$
  `clear_non_positive_spec` (and `clear_non_positive_spec_rho`: it keeps `RhoInv`), $\mathbf{H}_O$
  `offenders_mark_spec`, and **`disputes_transition_spec`** (with `disputes_transition_spec_rho`,
  which adds that ρ‡ keeps `RhoInv`)
  (= `JAM.disputesTransition params c`, under `hepoch`, `EdVerifyRefines`, `HashRefines`,
  `StateInv`, `StateCap` and `RhoInv`), with `disputes_transition_model` (the parameter hypotheses
  discharged by jam-lean's hashes and our proved Ed25519 for `JAM.crypto srs`) and `emptyState_inv`,
  `rhoInv_empty` (the value hypotheses satisfiable). -/
