import Refines.JamAssurances.Basic
import Refines.JamAssurances.Main
import Refines.JamAssurances.Inv

/-! # `crates/jam-assurances` refines jam-lean's assurances transition (GP v0.8.1 §11.2)

* `Basic`: the signed message `assurance_message_spec`, one assurance's checks `check_assurance_spec`.
* `Main`: **`assurances_spec`** (= `JAM.assurances params c`, under `HashRefines`,
  `EdVerifyRefines`, `htimeout` and `RhoInv`), and `assurances_model` (the hypotheses discharged by
  jam-lean's hashes and our proved Ed25519 for `JAM.crypto srs`). -/
