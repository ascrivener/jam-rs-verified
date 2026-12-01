import Spec.DecodeExtrinsicLen

/-! # Re-encoding lengths for blocks, and parts of a block's encoding

As `Spec.Decode.encLen_header` and `encLen_extrinsic`: a block jam-lean's decoder reads from `pos` to
`q` re-encodes to exactly `q - pos` octets. Plus two length facts about jam-lean's encoders: the
unsigned header is a prefix of the header's encoding, its three leading hashes are in it, and every
guaranteed report's encoding is part of the extrinsic's. Used by `Refines.JamBlock.Decoded` to derive
the block-import capacity hypotheses from the length of the input. -/

namespace Spec.Decode

open JAM JAM.Decoder

/-- A block read from `b` at `pos`, ending at `q`, encodes to exactly `q - pos` octets. -/
theorem encLen_block (p : Params) : EncLen (Block.decode p) Block.encode := by
  intro b pos x q hh
  rw [at?_block] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_header p b pos x1 p1 h1
  have e2 := encLen_extrinsic p b p1 x2 p2 h2
  simp only [Block.encode, List.length_append]
  omega

/-- $\mathcal{E}(\mathbf{B})$ is the header's encoding followed by the extrinsic's. -/
theorem block_encode_length (B : Block) :
    B.encode.length = B.header.encode.length + B.extrinsic.encode.length := by
  simp [Block.encode]

/-- The unsigned header is a prefix of the header's encoding. -/
theorem header_encodeUnsigned_le (h : Header) : h.encodeUnsigned.length ≤ h.encode.length := by
  simp [Header.encode]

/-- The unsigned header contains $\mathbf{H}_P$, $\mathbf{H}_R$ and $\mathbf{H}_X$ in full. -/
theorem header_hashes_le_encodeUnsigned (h : Header) :
    h.parent.size + h.priorStateRoot.size + h.extrinsicHash.size ≤ h.encodeUnsigned.length := by
  simp only [Header.encodeUnsigned, List.length_append, JAM.Codec.blob, length_toList]
  omega

/-- Every guaranteed report's encoding is part of the extrinsic's encoding. -/
theorem report_encode_le (x : Extrinsic) (g : Guarantee) (hg : g ∈ x.guarantees) :
    g.report.encode.length ≤ x.encode.length := by
  have h1 : g.report.encode.length ≤ g.encode.length := by simp [Guarantee.encode]
  have h2 : g.encode.length ≤ ((x.guarantees.map Guarantee.encode).flatten).length := by
    exact (List.sublist_flatten_of_mem (List.mem_map_of_mem hg)).length_le
  have h3 : ((x.guarantees.map Guarantee.encode).flatten).length ≤ x.encode.length := by
    simp only [Extrinsic.encode, encodeGuarantees, JAM.Codec.varSeq, List.length_append]
    omega
  omega

end Spec.Decode
