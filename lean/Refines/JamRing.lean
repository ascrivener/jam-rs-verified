import Refines.JamRing.Field
import Refines.JamRing.Curve
import Refines.JamRing.Ntt
import Refines.JamRing.Srs
import Refines.JamRing.Root

/-! # `crates/jam-ring` refines jam-lean's ring root (`JamCrypto.Ring`)

* `Field`: $\mathbb{F}_r$ through jam-lean's `JamCrypto.Fr` operations; `sqrt_spec` (`Fr.sqrt?`),
  `batch_inv_spec` (`Fr.batchInv`).
* `Curve`: the ring curve (`CAff`, `CExt`): addition, doubling, `normalize`, `smulW`,
  `inSubgroup`, key decoding (`decode_spec`), the v0.8.1 ring constants.
* `Ntt`: `ntt_spec` (`Ring.ntt`), `omega_spec`, `interpolate_spec`.
* `Srs`: `srs_parse_spec` (`Ring.Srs.parse`), with `SrsRepr`.
* `Root`: `ring_root_spec`: `Ring.root s (keysetSize 2048) keys (Consts.v081 .vectors)`, the closed
  model's `bsRingRoot`; `ring_root_withSelectors_spec`; the witness `ring_root_empty`. -/
