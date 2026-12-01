import Refines.JamRing.Field
import Refines.JamRing.Curve
import Refines.JamRing.Ntt
import Refines.JamRing.Srs
import Refines.JamRing.Root
import Refines.JamRing.Transcript
import Refines.JamRing.Verify
import Refines.JamRing.VerifyCheck

/-! # `crates/jam-ring` refines jam-lean's ring root (`JamCrypto.Ring`)

* `Field`: $\mathbb{F}_r$ through jam-lean's `JamCrypto.Fr` operations; `sqrt_spec` (`Fr.sqrt?`),
  `batch_inv_spec` (`Fr.batchInv`).
* `Curve`: the ring curve (`CAff`, `CExt`): addition, doubling, `normalize`, `smulW`,
  `inSubgroup`, key decoding (`decode_spec`), the v0.8.1 ring constants.
* `Ntt`: `ntt_spec` (`Ring.ntt`), `omega_spec`, `interpolate_spec`.
* `Srs`: `srs_parse_spec` (`Ring.Srs.parse`), with `SrsRepr`.
* `Root`: `ring_root_spec`: `Ring.root s (keysetSize 2048) keys (Consts.v081 .vectors)`, the closed
  model's `bsRingRoot`; `ring_root_withSelectors_spec`; the witness `ring_root_empty`.
* `Transcript`: the ring proof's Fiat–Shamir transcript (`TRel`) against `Ring.Transcript`, with
  SHAKE128 a parameter (`Bridge.Shake128Refines`).
* `Verify`: ring proof decoding (`decode_ring_proof_spec`) and the transcript's challenges
  (`ring_challenges_spec`).
* `VerifyCheck`: the constraints, commitments and KZG check (`ring_proof_ok_spec`, `Ring.ringProofOk`),
  **`verify081_spec`** (`Ring.verify081 … .vectors`), **`ring_verify_spec`** (domain 2048, the closed
  model's `bsRingVerify`), `ring_verify_withSelectors_spec`, and the witness `ring_verify_model`. -/
