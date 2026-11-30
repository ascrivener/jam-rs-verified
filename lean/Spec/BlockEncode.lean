import JAM.BlockImport

/-! # Characterisation lemmas for jam-lean's block hashes (`JAM/BlockImport.lean`)

`Refines/JamBlock/Encode.lean` uses jam-lean's `Header.hash` only through these lemmas. -/

namespace Spec.BlockEncode

/-- $\mathcal{H}(\mathcal{E}(\mathbf{H}))$: Blake2b-256 of the header's encoding, as an octet list. -/
theorem header_hash_eq (h : JAM.Header) :
    JAM.Header.hash h = (JAM.Blake2b.hash256 ⟨h.encode.toArray⟩).toList := rfl

end Spec.BlockEncode
-- timing probe (reverted before merge)
