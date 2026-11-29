import Refines.JamEd25519.Field
import Refines.JamEd25519.Edwards
import Refines.JamEd25519.Decode
import Refines.JamEd25519.Scalar
import Refines.JamEd25519.Verify

/-! # `crates/jam-ed25519` refines jam-lean's Ed25519 (ZIP 215)

* `Field`: 𝔽_p, $p = 2^{255} - 19$, as an instance of jam-crypto-field's Montgomery layer (`FeRepr`).
* `Edwards`: the curve operations of `JamCrypto.Curve` on `Ed25519.curve` (`PtRepr`).
* `Decode`: point decoding, `Ed25519.decode zip215`.
* `Scalar`: $S < L$ and the digest modulo $L$.
* `Verify`: **`verify_spec`**, the Rust `verify` = jam-lean's `Ed25519.verify`, under
  `Bridge.Sha512Refines` and `msg.length + 64 ≤ Usize.max`; `verify_model` (the hypothesis is
  satisfiable); `verify_edVerify` (= `(JAM.crypto srs).edVerify`). -/
