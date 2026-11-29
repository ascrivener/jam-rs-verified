import Refines.JamCryptoField.Limbs
import Refines.JamCryptoField.Mont
import Refines.JamCryptoField.Fields
import Refines.JamCryptoField.Bytes
import Refines.JamCryptoField.Fr

/-! # `crates/jam-crypto-field` refines jam-lean's modular arithmetic

* `Limbs`: multi-precision and Montgomery arithmetic on `N` 64-bit limbs.
* `Mont`: field operations in Montgomery form (the relation `Repr`), square-and-multiply, Tonelli–Shanks.
* `Fields`: the 𝔽_r and 𝔽_q modulus constants.
* `Bytes`: octet strings ↔ limbs.
* `Fr`: every 𝔽_r operation against jam-lean (`FrRepr`), with no hypotheses. -/
