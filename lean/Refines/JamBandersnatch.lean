import Refines.JamBandersnatch.Edwards
import Refines.JamBandersnatch.Codec
import Refines.JamBandersnatch.Decode
import Refines.JamBandersnatch.VecBytes
import Refines.JamBandersnatch.Transcript
import Refines.JamBandersnatch.H2c
import Refines.JamBandersnatch.Thin
import Refines.JamBandersnatch.Pedersen

/-! # `crates/jam-bandersnatch` refines jam-lean's Bandersnatch Thin VRF (GP v0.8.1 Appendix G)

* `Edwards`: the curve (`PtRepr`): add, neg, sub, eq, affine maps, smul.
* `Codec`, `Decode`: point and scalar encodings, the subgroup check.
* `VecBytes`, `Transcript`: octet vectors and the SHA-512 transcript squeeze.
* `H2c`: Elligator 2 and hash to curve.
* `Thin`: Thin VRF verification (`verify_spec`) and output (`output_spec`).
* `Pedersen`: Pedersen VRF proof decoding (`proof_decode_spec`) and verification
  (`pedersen_verify_spec`), which the ring VRF builds on. -/
