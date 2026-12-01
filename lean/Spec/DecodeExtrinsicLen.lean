import Spec.DecodeExtrinsic
import Spec.Blake2b

/-! # Re-encoding lengths for the extrinsic decoders

As `Spec.Decode.encLen_header`: a term jam-lean's decoder reads from offset `pos` to `q` re-encodes, by
jam-lean's encoder, to exactly `q - pos` octets (`Spec.Decode.EncLen`). The decoders are canonical
(lengths are re-checked, sets and dictionaries must be strictly ascending, padding bits must be zero), so
re-encoding loses nothing. Used to bound the extrinsic's encoding by the input's length. -/

namespace Spec.Decode

open JAM JAM.Decoder

theorem at?_bytes_size {n : Nat} {b : ByteArray} {pos : Nat} {x : ByteArray} {q : Nat}
    (h : at? (bytes n) b pos = some (x, q)) : x.size = n ∧ q = pos + n := by
  rw [at?_bytes] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ByteArray.size_extract, and_true]; omega
  · simp at h

theorem encLen_var : EncLen var JAM.Codec.var := by
  intro b pos x q h
  rw [at?_var] at h
  obtain ⟨⟨n, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 := decodeNat?_length h1
  obtain ⟨hs, hq⟩ := at?_bytes_size h
  simp only [JAM.Codec.var, JAM.Codec.nat, List.length_append, length_toList, hs]
  omega

theorem encodeNat_zero_length : (PVM.Blob.encodeNat 0).length = 1 := by
  simp [PVM.Blob.encodeNat]

theorem encodeNat_one_length : (PVM.Blob.encodeNat 1).length = 1 := by
  simp [PVM.Blob.encodeNat, List.find?, List.range, List.range.loop, PVM.Num.encodeLE]

theorem encLen_bool : EncLen Decoder.bool JAM.Codec.bool := by
  intro b pos x q h
  rw [at?_bool, at?_byte] at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [JAM.Codec.bool, JAM.Codec.nat, encodeNat_zero_length]; omega
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [JAM.Codec.bool, JAM.Codec.nat, encodeNat_one_length]; omega
      · simp at h
  · simp at h

theorem length_codec_bits (l : List Bool) : (JAM.Codec.bits l).length = (l.length + 7) / 8 := by
  simp [JAM.Codec.bits]

theorem encLen_bits (n : Nat) : EncLen (bits n) JAM.Codec.bits := by
  intro b pos x q h
  rw [at?_bits] at h
  obtain ⟨⟨oct, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hs, hq⟩ := at?_bytes_size h1
  have hl : oct.toList.length = (n + 7) / 8 := by rw [length_toList, hs]
  obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [decodeBits?_eq _ _ hl] at ha
  split at ha
  · simp only [Option.some.injEq] at ha
    subst ha
    rw [length_codec_bits]
    simp only [List.length_map, List.length_range, List.toList_toArray]; omega
  · simp at ha

theorem encLen_varHashSet : EncLen varHashSet JAM.Codec.varHashSet := by
  intro b pos s q h
  rw [at?_varHashSet] at h
  obtain ⟨⟨xs, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 := encLen_varSeq (encLen_bytes 32) b pos xs p1 h1
  dsimp only at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [JAM.Codec.varHashSet, Spec.toList_ofList_of_sorted _ hs]
    simpa [JAM.Codec.varSeq, JAM.Codec.blob, Function.comp_def] using e1
  · simp at h

theorem encLen_hashPairD : EncLen hashPairD (fun (kv : List UInt8 × List UInt8) => kv.1 ++ kv.2) := by
  intro b pos kv q h
  rw [at?_hashPairD] at h
  obtain ⟨⟨k, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_bytes 32 b _ _ _ h2
  simp only [JAM.Codec.blob] at e1 e2
  simp only [List.length_append]; omega

theorem encLen_varHashDict : EncLen varHashDict JAM.Codec.varHashDict := by
  intro b pos d q h
  rw [at?_varHashDict] at h
  obtain ⟨⟨kvs, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 := encLen_varSeq encLen_hashPairD b pos kvs p1 h1
  dsimp only at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [JAM.Codec.varHashDict, Spec.toList_ofList_of_sorted_keys _ hs]
    exact e1
  · simp at h

/-- A refinement context. -/
theorem encLen_refineContext : EncLen RefineContext.decode RefineContext.encode := by
  intro b pos x q hh
  rw [at?_refineContext] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x6, p6⟩, h6, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x7, p7⟩, h7, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x8, p8⟩, h8, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_fixed 4 b _ _ _ h2
  have e3 := encLen_bytes 32 b _ _ _ h3
  have e4 := encLen_bytes 32 b _ _ _ h4
  have e5 := encLen_bytes 32 b _ _ _ h5
  have e6 := encLen_fixed 4 b _ _ _ h6
  have e7 := encLen_bytes 32 b _ _ _ h7
  have e8 := encLen_varHashSet b _ _ _ h8
  simp only [RefineContext.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  omega

/-- A work result. -/
theorem encLen_workResult : EncLen WorkResult.decode WorkResult.encode := by
  intro b pos x q hh
  rw [at?_workResult] at hh
  obtain ⟨⟨k, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  have e1 := decodeNat?_length h1
  dsimp only at hh
  split at hh
  · rename_i hk; subst hk
    obtain ⟨⟨o, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have e2 := encLen_var b _ _ _ h2
    simp only [WorkResult.encode, List.length_append, JAM.Codec.nat] at e1 e2 ⊢
    omega
  all_goals
    repeat' (split at hh)
  all_goals first
    | (simp at hh; done)
    | (rename_i hk; subst hk
       simp only [Option.some.injEq, Prod.mk.injEq] at hh
       obtain ⟨rfl, rfl⟩ := hh
       simpa [WorkResult.encode, JAM.Codec.nat] using e1)

/-- A work digest. -/
theorem encLen_workDigest : EncLen WorkDigest.decode WorkDigest.encode := by
  intro b pos x q hh
  rw [at?_workDigest] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x6, p6⟩, h6, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x7, p7⟩, h7, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x8, p8⟩, h8, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x9, p9⟩, h9, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x10, p10⟩, h10, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_fixed 4 b _ _ _ h1
  have e2 := encLen_bytes 32 b _ _ _ h2
  have e3 := encLen_bytes 32 b _ _ _ h3
  have e4 := encLen_fixed 8 b _ _ _ h4
  have e5 := encLen_workResult b _ _ _ h5
  have e6 := decodeNat?_length h6
  have e7 := decodeNat?_length h7
  have e8 := decodeNat?_length h8
  have e9 := decodeNat?_length h9
  have e10 := decodeNat?_length h10
  simp only [WorkDigest.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢
  omega

/-- An availability specification. -/
theorem encLen_availabilitySpec : EncLen AvailabilitySpec.decode AvailabilitySpec.encode := by
  intro b pos x q hh
  rw [at?_availabilitySpec] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x6, p6⟩, h6, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_fixed 4 b _ _ _ h2
  have e3 := encLen_bytes 32 b _ _ _ h3
  have e4 := encLen_fixed 2 b _ _ _ h4
  have e5 := encLen_bytes 32 b _ _ _ h5
  have e6 := encLen_fixed 2 b _ _ _ h6
  simp only [AvailabilitySpec.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 e5 e6 ⊢
  omega

/-- A work report. -/
theorem encLen_workReport : EncLen WorkReport.decode WorkReport.encode := by
  intro b pos x q hh
  rw [at?_workReport] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x6, p6⟩, h6, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x7, p7⟩, h7, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x8, p8⟩, h8, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_availabilitySpec b _ _ _ h1
  have e2 := encLen_refineContext b _ _ _ h2
  have e3 := decodeNat?_length h3
  have e4 := encLen_bytes 32 b _ _ _ h4
  have e5 := decodeNat?_length h5
  have e6 := encLen_var b _ _ _ h6
  have e7 := encLen_varHashDict b _ _ _ h7
  have e8 := (encLen_varSeq encLen_workDigest) b _ _ _ h8
  simp only [WorkReport.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  omega

/-- An element of $\mathcal{E}_T$. -/
theorem encLen_ticketProofD : EncLen ticketProofD (fun (t : TicketProof) => JAM.Codec.fixed 1 t.attempt ++ JAM.Codec.blob t.proof) := by
  intro b pos x q hh
  rw [at?_ticketProofD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_fixed 1 b _ _ _ h1
  have e2 := encLen_bytes 784 b _ _ _ h2
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 ⊢
  omega

/-- An element of $\mathcal{E}_P$. -/
theorem encLen_preimageD : EncLen preimageD (fun (p : Preimage) => JAM.Codec.fixed 4 p.requester ++ JAM.Codec.var p.blob) := by
  intro b pos x q hh
  rw [at?_preimageD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_fixed 4 b _ _ _ h1
  have e2 := encLen_var b _ _ _ h2
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 ⊢
  omega

/-- An element of a credential. -/
theorem encLen_credentialD : EncLen credentialD (fun (c : Nat × Blob) => match c with | (v, s) => JAM.Codec.fixed 2 v ++ JAM.Codec.blob s) := by
  intro b pos x q hh
  rw [at?_credentialD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_fixed 2 b _ _ _ h1
  have e2 := encLen_bytes 64 b _ _ _ h2
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 ⊢
  omega

/-- A guarantee. -/
theorem encLen_guarantee : EncLen Guarantee.decode Guarantee.encode := by
  intro b pos x q hh
  rw [at?_guarantee] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_workReport b _ _ _ h1
  have e2 := encLen_fixed 4 b _ _ _ h2
  have e3 := (encLen_varSeq encLen_credentialD) b _ _ _ h3
  simp only [Guarantee.encode, encodeCredential, List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- An element of $\mathcal{E}_A$. -/
theorem encLen_assuranceD (n : Nat) : EncLen (assuranceD n) (fun (a : Assurance) => JAM.Codec.bits a.bitfield ++ JAM.Codec.fixed 2 a.assurer ++ JAM.Codec.blob a.signature) := by
  intro b pos x q hh
  rw [at?_assuranceD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := (encLen_bits n) b _ _ _ h1
  have e2 := encLen_fixed 2 b _ _ _ h2
  have e3 := encLen_bytes 64 b _ _ _ h3
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- A judgment. -/
theorem encLen_judgmentD : EncLen judgmentD Judgment.encode := by
  intro b pos x q hh
  rw [at?_judgmentD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bool b _ _ _ h1
  have e2 := encLen_fixed 2 b _ _ _ h2
  have e3 := encLen_bytes 64 b _ _ _ h3
  simp only [Judgment.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- A verdict. -/
theorem encLen_verdictD : EncLen verdictD (fun (v : Verdict) => JAM.Codec.blob v.target ++ JAM.Codec.fixed 4 v.age ++ JAM.Codec.varSeq Judgment.encode v.votes) := by
  intro b pos x q hh
  rw [at?_verdictD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_fixed 4 b _ _ _ h2
  have e3 := (encLen_varSeq encLen_judgmentD) b _ _ _ h3
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- A culprit. -/
theorem encLen_culpritD : EncLen culpritD (fun (c : Culprit) => JAM.Codec.blob c.target ++ JAM.Codec.blob c.key ++ JAM.Codec.blob c.signature) := by
  intro b pos x q hh
  rw [at?_culpritD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_bytes 32 b _ _ _ h2
  have e3 := encLen_bytes 64 b _ _ _ h3
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- A fault. -/
theorem encLen_faultD : EncLen faultD (fun (f : Fault) => JAM.Codec.blob f.target ++ JAM.Codec.bool f.valid ++ JAM.Codec.blob f.key ++ JAM.Codec.blob f.signature) := by
  intro b pos x q hh
  rw [at?_faultD] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_bool b _ _ _ h2
  have e3 := encLen_bytes 32 b _ _ _ h3
  have e4 := encLen_bytes 64 b _ _ _ h4
  simp only [List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 ⊢
  omega

/-- The disputes extrinsic. -/
theorem encLen_disputes : EncLen Disputes.decode Disputes.encode := by
  intro b pos x q hh
  rw [at?_disputes] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := (encLen_varSeq encLen_verdictD) b _ _ _ h1
  have e2 := (encLen_varSeq encLen_culpritD) b _ _ _ h2
  have e3 := (encLen_varSeq encLen_faultD) b _ _ _ h3
  simp only [Disputes.encode, List.length_append, JAM.Codec.nat] at e1 e2 e3 ⊢
  omega

/-- An extrinsic read from `b` at `pos`, ending at `q`, encodes to exactly `q - pos` octets. -/
theorem encLen_extrinsic (p : Params) : EncLen (Extrinsic.decode p) Extrinsic.encode := by
  intro b pos x q hh
  rw [at?_extrinsic] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := (encLen_varSeq encLen_ticketProofD) b _ _ _ h1
  have e2 := (encLen_varSeq encLen_preimageD) b _ _ _ h2
  have e3 := (encLen_varSeq encLen_guarantee) b _ _ _ h3
  have e4 := (encLen_varSeq (encLen_assuranceD p.coreCount)) b _ _ _ h4
  have e5 := encLen_disputes b _ _ _ h5
  simp only [Extrinsic.encode, encodeTickets, encodePreimages, encodeGuarantees, encodeAssurances, List.length_append, JAM.Codec.nat] at e1 e2 e3 e4 e5 ⊢
  omega


/-! ## The extrinsic hash's parts are at most eight times the extrinsic's encoding -/

theorem encodeNat_length_pos (x : Nat) : 0 < (PVM.Blob.encodeNat x).length := by
  unfold PVM.Blob.encodeNat
  split
  · simp
  · split <;> simp

theorem length_hashL (m : List UInt8) : (JAM.hashL m).length = 32 := by
  rw [Spec.BlockEncode.hashL_eq, length_toList]
  exact Spec.Blake2b.hash256_size _

/-- Element-wise, `f` at most eight times `g` gives the same for the length-prefixed sequences. -/
theorem varSeq_length_le_8 {α : Type} (f g : α → List UInt8) (xs : List α)
    (h : ∀ a ∈ xs, (f a).length ≤ 8 * (g a).length) :
    (JAM.Codec.varSeq f xs).length ≤ 8 * (JAM.Codec.varSeq g xs).length := by
  have hs : ((xs.map f).flatten).length ≤ 8 * ((xs.map g).flatten).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      have h1 := h a (by simp)
      have h2 := ih (fun b hb => h b (by simp [hb]))
      omega
  simp only [JAM.Codec.varSeq, List.length_append]
  omega

theorem pPart_length_le (x : Extrinsic) :
    (Spec.BlockEncode.pPart x).length ≤ 8 * (encodePreimages x.preimages).length := by
  unfold Spec.BlockEncode.pPart encodePreimages
  apply varSeq_length_le_8
  intro q _
  have := encodeNat_length_pos q.blob.size
  simp only [List.length_append, JAM.Codec.fixed, length_encodeLE, length_hashL, JAM.Codec.var,
    JAM.Codec.nat]
  omega

theorem gPart_length_le (x : Extrinsic) :
    (Spec.BlockEncode.gPart x).length ≤ 8 * (encodeGuarantees x.guarantees).length := by
  unfold Spec.BlockEncode.gPart encodeGuarantees
  apply varSeq_length_le_8
  intro g _
  have := encodeNat_length_pos g.credential.length
  simp only [Guarantee.encode, List.length_append, JAM.Codec.fixed, length_encodeLE, length_hashL,
    encodeCredential, JAM.Codec.varSeq, JAM.Codec.nat]
  omega

/-- The five parts of the extrinsic hash ($\mathbf{a}$, jam-lean `Extrinsic.hashParts`) total at most
eight times the extrinsic's encoding. $\mathbf{p}$ has one 36-octet element (service and data hash) per
preimage, whose encoding is at least 5 octets; $\mathbf{g}$ has one element of $36 + k$ octets (report hash,
slot, credential of $k \ge 1$ octets) per guarantee, whose encoding is at least $4 + k$ octets; both share
the length prefix of the term they replace. The other three parts are parts of the encoding. -/
theorem hashParts_length_le (x : Extrinsic) :
    (x.hashParts.map List.length).sum ≤ 8 * x.encode.length := by
  rw [Spec.BlockEncode.hashParts_eq]
  have hp := pPart_length_le x
  have hg := gPart_length_le x
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Extrinsic.encode,
    List.length_append]
  omega

end Spec.Decode
