import JAM.Model
import Spec.Ring

/-! # The ring domain the closed block-import theorems use

`ringDomainOf p = JamCrypto.Ring.domainSize (3 * p.coreCount)`: the ring VRF's domain sized by the
chain's genesis validator count V = 3C. This is the definition jam-lean-target's session uses
(`JamTarget/Session.lean`, `validatorsOf` and `ringDomainOf`), restated here so the closed theorems
`import_block_spec` and `import_block_spec_interp` target the same crypto,
`JAM.cryptoFor srs (ringDomainOf p)`. The paper does not fix the ring size (Appendix G defers commit
to the VRF spec).

Values: 512 for `Params.tiny` and `Params.fuzz`, 2048 (`JamCrypto.Ring.domain081`) for `Params.full`,
where the crypto is jam-lean's `JAM.crypto srs` (`cryptoFor_full`). -/

namespace Spec.BlockImportClosed

open JAM

/-- The ring VRF's domain for a chain: `domainSize V` with V = 3C (jam-lean-target's `ringDomainOf`). -/
def ringDomainOf (p : Params) : Nat := JamCrypto.Ring.domainSize (3 * p.coreCount)

theorem ringDomainOf_tiny : ringDomainOf Params.tiny = 512 := by
  unfold ringDomainOf; rw [Spec.Ring.domainSize_eq, Spec.Ring.nextPow2_eq]; decide

theorem ringDomainOf_fuzz : ringDomainOf Params.fuzz = 512 := by
  unfold ringDomainOf; rw [Spec.Ring.domainSize_eq, Spec.Ring.nextPow2_eq]; decide

theorem ringDomainOf_full : ringDomainOf Params.full = JamCrypto.Ring.domain081 := by
  unfold ringDomainOf; rw [Spec.Ring.domainSize_eq, Spec.Ring.nextPow2_eq, Spec.Ring.domain081_eq]; decide

/-- On the full chain the closed theorems' crypto is jam-lean's `JAM.crypto srs`. -/
theorem cryptoFor_full (srs : JamCrypto.Ring.Srs) :
    cryptoFor srs (ringDomainOf Params.full) = crypto srs := by
  rw [ringDomainOf_full, crypto_eq_cryptoFor]

/-- The Ed25519 verifier of `cryptoFor srs dom` does not depend on the ring domain: it is jam-lean's
    `crypto srs`'s (ZIP-215). -/
theorem cryptoFor_edVerify (srs : JamCrypto.Ring.Srs) (dom : Nat) :
    (cryptoFor srs dom).edVerify = (crypto srs).edVerify := by
  rw [crypto_eq_cryptoFor]; simp only [cryptoFor, JamCrypto.withSignatures]

end Spec.BlockImportClosed
