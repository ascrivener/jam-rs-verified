import JAM.BlockImport

/-! # Characterisation lemmas for jam-lean's block hashes (`JAM/BlockImport.lean`)

`Refines/JamBlock/Encode.lean` uses jam-lean's `Header.hash` only through these lemmas. -/

namespace Spec.BlockEncode

/-- $\mathcal{H}(\mathcal{E}(\mathbf{H}))$: Blake2b-256 of the header's encoding, as an octet list. -/
theorem header_hash_eq (h : JAM.Header) :
    JAM.Header.hash h = (JAM.Blake2b.hash256 ⟨h.encode.toArray⟩).toList := rfl

/-- $\mathcal{H}$ on octet lists (jam-lean `hashL`). -/
theorem hashL_eq (m : List UInt8) : JAM.hashL m = (JAM.Blake2b.hash256 ⟨m.toArray⟩).toList := rfl

/-- $\mathbf{p}$ of GP eq. `extrinsichash`: each preimage as its service and the hash of its data. -/
def pPart (x : JAM.Extrinsic) : List UInt8 :=
  JAM.Codec.varSeq (fun (q : JAM.Preimage) => JAM.Codec.fixed 4 q.requester ++ JAM.hashL q.blob.toList)
    x.preimages

/-- $\mathbf{g}$ of GP eq. `extrinsichash`: each guarantee with its report replaced by the report's hash. -/
def gPart (x : JAM.Extrinsic) : List UInt8 :=
  JAM.Codec.varSeq (fun (g : JAM.Guarantee) => JAM.hashL g.report.encode ++ JAM.Codec.fixed 4 g.slot ++
    JAM.encodeCredential g.credential) x.guarantees

/-- $\mathbf{a}$ (jam-lean `Extrinsic.hashParts`). -/
theorem hashParts_eq (x : JAM.Extrinsic) :
    x.hashParts = [JAM.encodeTickets x.tickets, pPart x, gPart x, JAM.encodeAssurances x.assurances,
      x.disputes.encode] := rfl

/-- $\mathbf{H}_X$ (jam-lean `Extrinsic.hash`): the hash of the five parts' hashes. -/
theorem extrinsic_hash_eq (x : JAM.Extrinsic) :
    JAM.Extrinsic.hash x = JAM.hashL (JAM.hashL (JAM.encodeTickets x.tickets) ++ JAM.hashL (pPart x) ++
      JAM.hashL (gPart x) ++ JAM.hashL (JAM.encodeAssurances x.assurances) ++ JAM.hashL x.disputes.encode) := by
  rw [JAM.Extrinsic.hash, hashParts_eq]
  simp [List.flatMap, List.append_assoc]

end Spec.BlockEncode
