import JAM.Model
import Spec.Ring

/-! # The ring domain the closed block-import theorems use

The closed theorems target `JAM.cryptoFor srs (JAM.ringDomainOf P)`. `JAM.ringDomainOf` and its
values (`JAM.ringDomainOf_tiny`, `_fuzz`, `_full`), `JAM.cryptoFor_full` and `JAM.cryptoFor_edVerify`
are jam-lean's (`JAM/Model.lean`, a reading recorded there as v0.8.1-A5: the paper does not fix the
ring size). This file states the one characterisation the refinement proofs use, so they never
unfold jam-lean's definition (CLAUDE.md, "Spec layer"). -/

namespace Spec.BlockImportClosed

/-- `JAM.ringDomainOf p` is the ring domain sized by the genesis validator count V = 3C. -/
theorem ringDomainOf_eq (p : JAM.Params) :
    JAM.ringDomainOf p = JamCrypto.Ring.domainSize (3 * p.coreCount) := rfl

end Spec.BlockImportClosed
