import Refines.JamCryptoField.Limbs
import Refines.JamCryptoField.Mont
import Refines.JamCryptoField.Fields
import Refines.JamCryptoField.Bytes
import Refines.JamCryptoField.Fr
import Refines.JamCryptoField.Divide
import Refines.JamCryptoField.Euclid
import Refines.JamCryptoField.Fq

/-! # `crates/jam-crypto-field` refines jam-lean's modular arithmetic

* `Limbs`: multi-precision and Montgomery arithmetic on `N` 64-bit limbs.
* `Mont`: field operations in Montgomery form (the relation `Repr`), square-and-multiply, Tonelli–Shanks.
* `Fields`: the 𝔽_r and 𝔽_q modulus constants.
* `Bytes`: octet strings ↔ limbs.
* `Fr`: every 𝔽_r operation against jam-lean (`FrRepr`), with no hypotheses.
* `Divide`: bits, shifts, `Nat.log2` and long division on limbs.
* `Euclid`: the extended Euclidean inverse, step for step jam-lean's `Field.invMod`.
* `Fq`: 𝔽_q of BLS12-381 against jam-lean's `JamCrypto.Fq` (`FqRepr`), with no hypotheses, and
  the BLS12-381 `Fr.inv`. -/
