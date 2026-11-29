import Refines.JamBls12381.Fq2
import Refines.JamBls12381.Fq6
import Refines.JamBls12381.Fq12
import Refines.JamBls12381.G1
import Refines.JamBls12381.Pairing
import Refines.JamBls12381.Msm
import Refines.JamBls12381.Codec

/-! # `crates/jam-bls12381` refines jam-lean's BLS12-381 (`JamCrypto.Pairing`)

* `Fq2`, `Fq6`, `Fq12`: the extension tower (`Fq2Repr`, `Fq6Repr`, `Fq12Repr`, componentwise),
  every operation against jam-lean's, with no hypotheses.
* `G1`: Jacobian and affine points (`JacRepr`, `AffRepr`): dbl, addMixed, addJ, negJ, toAff,
  onCurve, smul, inSubgroup.
* `Pairing`: `Fq2.pow`, the Frobenius (`frob`, `frobGammas`), `powX`, the final exponentiation,
  the Miller loop (`lines`, `miller`) and the product check (`pairing_check_spec` = `pairingCheck`).
* `Msm`: the window choice (`window_spec`), digits, buckets and the Pippenger sum: `msm_spec`
  equals jam-lean's `G1.msm` for up to $2^{16}$ points.
* `Codec`: the zcash point encodings, with no hypotheses: `encode_uncompressed_spec`,
  `compress_spec` (octets via `Bridge.abytes`), `decode_uncompressed_spec`, `decompress_spec`
  (with the subgroup check) and `g2_decode_spec` (inputs via `Bridge.byteArr`/`Bridge.sbytes`). -/
