import Refines.JamReports.Checks
import Refines.JamReports.Assign
import Refines.JamReports.Guarantee
import Refines.JamReports.Pass
import Refines.JamReports.Pass2
import Refines.JamReports.Main
import Refines.JamReports.Size

/-! # `crates/jam-reports` refines jam-lean's guarantees transition (GP v0.8.1 §11.3–11.5)

* `Checks`: one report's shape (`check_report_shape_spec`), work-package limits
  (`check_report_load_spec`) and anchor (`check_anchor_spec`).
* `Assign`: $R$, $P$ and $\Phi$ (`rotate_spec`, `permute_spec`, `blacklist_spec`); $\mathbf{M}$ and
  $\mathbf{M}^\ast$ (`assignments_spec`, `prior_assignments_spec`).
* `Guarantee`: the signed message (`guarantee_message_spec`), the credential checks
  (`check_credentials_loop_spec`) and one guarantee's conditions (`check_guarantee_spec`).
* `Pass`, `Pass2`: the two passes over $\mathbf{E}_G$ (`first_pass_loop_spec`,
  `second_pass_loop_spec`).
* `Main`: **`guarantees_spec`** (= `JAM.guarantees params c`, under `HashRefines`,
  `EdVerifyRefines`, `AnchorRefines`, `InputInv`, `AccountsInv` and, per guarantee, `GuaranteeOk`),
  and `guarantees_model` (the crypto hypotheses discharged by jam-lean's hashes and our proved
  Ed25519 for `JAM.crypto srs`).
* `Size`: a report that passes `checkReportShape` encodes to at most `reportBound params` octets
  (`encode_length_of_shape`), so ρ′ satisfies `RhoInv` when ρ does (`guarantees_rhoInv`). -/
