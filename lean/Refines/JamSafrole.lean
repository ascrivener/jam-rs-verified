import Refines.JamSafrole.Basic
import Refines.JamSafrole.Tickets
import Refines.JamSafrole.Parts
import Refines.JamSafrole.Main
import Refines.JamSafrole.Instances

/-! # `crates/jam-safrole` refines jam-lean's Safrole (GP v0.8.1 §6)

* `Basic`: keys, hashes and their order; Φ and the key sequences.
* `Tickets`: the ticket context, the order and membership checks, and the capped stable insertion
  that builds $\gamma'_A$ (`accumulate_spec`: the first $\mathsf{E}$ of jam-lean's stable sort).
* `Parts`: the outside-in sequencer $Z$, the fallback keys $F$, $n$ and the extrinsic loops.
* `Main`: **`safrole_spec`** (= `JAM.safrole params c`, under `HashRefines`, `BsRingRefines` and
  `ParamsAgree`), **`seal_valid_spec`** (= `JAM.sealValid params c`, under `BsVrfRefines`), and the
  witness corollaries `safrole_model`, `seal_valid_model`.
* `Instances`: the proved Bandersnatch instances (`instances.rs`): **`vrf_refines`** (the Thin VRF
  refines `JAM.cryptoFor s dom`), **`ring_refines`** (the ring VRF over a parsed SRS and a ring domain
  in `[257, 2^16]` refines `JAM.cryptoFor s dom`), and `safrole_real`, `seal_valid_real` (Safrole and
  the seal check against the closed model's crypto), with hash witnesses `safrole_real_model`,
  `seal_valid_real_model`, and the `JAM.crypto s` corollaries (`dom = 2048`). -/
