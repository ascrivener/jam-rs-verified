import Refines.JamCodec

/-! # jam-codec: the extrinsic and block encoders

Each Rust encoder appends exactly jam-lean's encoding of the bridged value:
* the disputes extrinsic $\mathcal{E}_D$: `disputes_encode_refines` (from `judgment_encode_refines`,
  `verdict_encode_refines`, `culprit_encode_refines`, `fault_encode_refines`);
* the tickets and preimages items: `ticketProof_encode_refines`, `preimage_encode_refines`;
* the extrinsic $\mathcal{E}(\mathbf{E})$: `extrinsic_encode_refines` (for extrinsics with
  `Bridge.ExtrinsicSorted`);
* the block $\mathcal{E}(\mathbf{B})$: `block_encode_refines`.

jam-lean is used only through `Spec.Codec`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCodec

open jam_codec Bridge

theorem length_bool (b : Bool) : (JAM.Codec.bool b).length = 1 := by cases b <;> rfl

/-- $\mathcal{E}$ of a boolean. -/
theorem encode_bool_spec (b : Bool) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.bool b).length ≤ Usize.max) :
    encode_bool b out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.bool b ⦄ := by
  unfold encode_bool
  rw [Spec.Codec.bool_eq] at hlen ⊢
  cases b
  · have h := encode_nat_spec_fit 0#u64 out (by simpa using hlen)
    simpa using h
  · have h := encode_nat_spec_fit 1#u64 out (by simpa using hlen)
    simpa using h

/-- The `Judgment` instance: $\mathcal{E}(v) \frown \mathcal{E}_2(i) \frown s$. -/
theorem judgment_encode_refines :
    EncodeRefines Judgment.Insts.Jam_codecEncode (fun j => (judgment j).encode) := by
  intro j out hlen
  simp only [Judgment.Insts.Jam_codecEncode, Judgment.Insts.Jam_codecEncode.encode, judgment,
    Spec.Codec.judgment_eq, List.length_append, Spec.Codec.length_fixed, blob_ablob64_length,
    length_bool] at hlen ⊢
  step with encode_bool_spec j.valid out (by rw [length_bool]; omega) as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [length_bool] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = j.index.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with encode_signature_spec as ⟨out3, h3⟩
  rw [h3, h2, h1, hiv]
  simp only [List.append_assoc]

/-- The `Verdict` instance: $r \frown \mathcal{E}_4(a) \frown \mathcal{E}(\updownarrow\mathbf{j})$. -/
theorem verdict_encode_refines :
    EncodeRefines Verdict.Insts.Jam_codecEncode (fun v =>
      JAM.Codec.blob (verdict v).target ++ JAM.Codec.fixed 4 (verdict v).age ++
        JAM.Codec.varSeq JAM.Judgment.encode (verdict v).votes) := by
  intro v out hlen
  simp only [Verdict.Insts.Jam_codecEncode, Verdict.Insts.Jam_codecEncode.encode, verdict,
    Spec.Codec.varSeq_map_comp, List.length_append, Spec.Codec.length_fixed, blob_ablob_length] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step as ⟨i, hi⟩
  have hiv : i.val = v.age.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  have hd : (alloc.vec.Vec.deref v.votes).val = v.votes.val := by simp [alloc.vec.Vec.deref]
  have h3 := encode_var_seq_spec_fit _ _ judgment_encode_refines (alloc.vec.Vec.deref v.votes)
    out2 (by rw [hd]; omega)
  step with h3 as ⟨out3, h3p⟩
  rw [h3p, h2, h1, hiv, hd]
  simp only [List.append_assoc]

/-- The `Culprit` instance: $r \frown f \frown s$. -/
theorem culprit_encode_refines :
    EncodeRefines Culprit.Insts.Jam_codecEncode (fun c =>
      JAM.Codec.blob (culprit c).target ++ JAM.Codec.blob (culprit c).key ++
        JAM.Codec.blob (culprit c).signature) := by
  intro c out hlen
  simp only [Culprit.Insts.Jam_codecEncode, Culprit.Insts.Jam_codecEncode.encode, culprit,
    List.length_append, blob_ablob_length, blob_ablob64_length] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step with encode_hash_spec as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
  step with encode_signature_spec as ⟨out3, h3⟩
  rw [h3, h2, h1]
  simp only [List.append_assoc]

/-- The `Fault` instance: $r \frown \mathcal{E}(v) \frown f \frown s$. -/
theorem fault_encode_refines :
    EncodeRefines Fault.Insts.Jam_codecEncode (fun f =>
      JAM.Codec.blob (fault f).target ++ JAM.Codec.bool (fault f).valid ++ JAM.Codec.blob (fault f).key ++
        JAM.Codec.blob (fault f).signature) := by
  intro f out hlen
  simp only [Fault.Insts.Jam_codecEncode, Fault.Insts.Jam_codecEncode.encode, fault,
    List.length_append, blob_ablob_length, blob_ablob64_length, length_bool] at hlen ⊢
  step with encode_hash_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
  step with encode_bool_spec f.valid out1 (by rw [length_bool]; omega) as ⟨out2, h2⟩
  have l2 := bytes_length_of h2; rw [length_bool] at l2
  step with encode_hash_spec as ⟨out3, h3⟩
  have l3 := bytes_length_of h3; rw [blob_ablob_length] at l3
  step with encode_signature_spec as ⟨out4, h4⟩
  rw [h4, h3, h2, h1]
  simp only [List.append_assoc]

/-- **$\mathcal{E}_D$.** The `Disputes` instance appends exactly jam-lean's `Disputes.encode` of the
    bridged extrinsic. -/
theorem disputes_encode_refines :
    EncodeRefines Disputes.Insts.Jam_codecEncode (fun d => (disputes d).encode) := by
  intro d out hlen
  simp only [Disputes.Insts.Jam_codecEncode, Disputes.Insts.Jam_codecEncode.encode, disputes,
    Spec.Codec.disputes_eq, Spec.Codec.varSeq_map_comp, List.length_append] at hlen ⊢
  have hv : (alloc.vec.Vec.deref d.verdicts).val = d.verdicts.val := by simp [alloc.vec.Vec.deref]
  have hc : (alloc.vec.Vec.deref d.culprits).val = d.culprits.val := by simp [alloc.vec.Vec.deref]
  have hf : (alloc.vec.Vec.deref d.faults).val = d.faults.val := by simp [alloc.vec.Vec.deref]
  have h1 := encode_var_seq_spec_fit _ _ verdict_encode_refines (alloc.vec.Vec.deref d.verdicts) out
    (by rw [hv]; omega)
  step with h1 as ⟨out1, h1p⟩
  rw [hv] at h1p
  have l1 := bytes_length_of h1p
  have h2 := encode_var_seq_spec_fit _ _ culprit_encode_refines (alloc.vec.Vec.deref d.culprits) out1
    (by rw [hc]; omega)
  step with h2 as ⟨out2, h2p⟩
  rw [hc] at h2p
  have l2 := bytes_length_of h2p
  have h3 := encode_var_seq_spec_fit _ _ fault_encode_refines (alloc.vec.Vec.deref d.faults) out2
    (by rw [hf]; omega)
  step with h3 as ⟨out3, h3p⟩
  rw [hf] at h3p
  rw [h3p, h2p, h1p]
  simp only [List.append_assoc]

/-- The `TicketProof` instance: $\mathcal{E}_1(e) \frown p$, the element encoding of jam-lean's
    `encodeTickets`. -/
theorem ticketProof_encode_refines :
    EncodeRefines TicketProof.Insts.Jam_codecEncode (fun t =>
      JAM.Codec.fixed 1 (ticketProof t).attempt ++ JAM.Codec.blob (ticketProof t).proof) := by
  intro t out hlen
  simp only [TicketProof.Insts.Jam_codecEncode, TicketProof.Insts.Jam_codecEncode.encode, ticketProof,
    List.length_append, Spec.Codec.length_fixed] at hlen ⊢
  step as ⟨i, hi⟩
  have hiv : i.val = t.attempt.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  have hpl : (JAM.Codec.blob (ablob t.proof)).length = 784 := by simp [Spec.Codec.blob_eq]
  step*
  simp only [out'_post, s_post, Array.to_slice, bytes_def, List.map_append, Spec.Codec.blob_eq, ablob_toList]
  rw [show List.map (fun b : U8 => UInt8.ofNat b.val) out1.val = bytes out1 from rfl, h1, hiv]
  simp

/-- The `Preimage` instance: $\mathcal{E}_4(s) \frown \mathcal{E}(\updownarrow\mathbf{d})$, the element
    encoding of jam-lean's `encodePreimages`. -/
theorem preimage_encode_refines :
    EncodeRefines Preimage.Insts.Jam_codecEncode (fun p =>
      JAM.Codec.fixed 4 (preimageItem p).requester ++ JAM.Codec.var (preimageItem p).blob) := by
  intro p out hlen
  have hblob : blob (alloc.vec.Vec.deref p.blob) = vblob p.blob := by
    simp [blob, vblob, alloc.vec.Vec.deref, sbytes, bytes]
  simp only [Preimage.Insts.Jam_codecEncode, Preimage.Insts.Jam_codecEncode.encode, preimageItem,
    List.length_append, Spec.Codec.length_fixed] at hlen ⊢
  step as ⟨i, hi⟩
  have hiv : i.val = p.requester.val := by rw [hi]; exact cast_u64_val _ (by decide)
  step with encode_fixed_spec as ⟨out1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_var_spec_fit (alloc.vec.Vec.deref p.blob) out1 (by rw [hblob]; omega) as ⟨out2, h2⟩
  rw [h2, h1, hiv, hblob]
  simp only [List.append_assoc]

/-- An `Encode` instance refines `e` on the elements satisfying `P`. -/
def EncodeRefinesOn {T : Type} (P : T → Prop) (inst : Encode T) (e : T → List UInt8) : Prop :=
  ∀ (t : T) (out : alloc.vec.Vec U8), P t → out.val.length + (e t).length ≤ Usize.max →
    inst.encode t out ⦃ out' => bytes out' = bytes out ++ e t ⦄

/-- `encode_seq_loop_spec` for an instance that refines `e` on the elements satisfying `P`. -/
theorem encode_seq_loop_spec_on {T : Type} (P : T → Prop) (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefinesOn P inst e) (xs : Slice T) (hP : ∀ x ∈ xs.val, P x) (out : alloc.vec.Vec U8)
    (i : Usize) (hlen : out.val.length + (JAM.Codec.seq e (xs.val.drop i.val)).length ≤ Usize.max) :
    encode_seq_loop inst xs out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq e (xs.val.drop i.val) ⦄ := by
  unfold encode_seq_loop
  dsimp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [hd, Spec.Codec.seq_cons] at hlen ⊢
    step*
    subst t_post
    have hlen1 : out.val.length + (e xs.val[i.val]).length ≤ Usize.max := by
      simp only [List.length_append] at hlen; omega
    have he1 := he _ out (hP _ (List.getElem_mem hi)) hlen1
    step with he1 as ⟨out1, h1⟩
    step*
    have := congrArg List.length h1
    simp only [bytes_def, List.length_map, List.length_append] at this hlen ⊢
    rw [i2_post]; omega
  · have : xs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- `encode_var_seq_spec_fit` for an instance that refines `e` on the elements satisfying `P`, and a
    sequence of such elements. -/
theorem encode_var_seq_spec_fit_on {T : Type} (P : T → Prop) (inst : Encode T) (e : T → List UInt8)
    (he : EncodeRefinesOn P inst e) (xs : Slice T) (hP : ∀ x ∈ xs.val, P x) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq e xs.val).length ≤ Usize.max) :
    encode_var_seq inst xs out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.varSeq e xs.val ⦄ := by
  unfold encode_var_seq
  rw [Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using slice_len_lt xs)
  have h1 := encode_nat_spec_fit i1 out (by rw [hi1]; omega)
  step with h1 as ⟨out1, h1post⟩
  rw [hi1] at h1post
  have hl1 := bytes_length_of h1post
  have h2 := encode_seq_loop_spec_on P inst e he xs hP out1 0#usize (by simpa using (by omega :
    out1.val.length + (JAM.Codec.seq e xs.val).length ≤ Usize.max))
  unfold encode_seq
  step with h2 as ⟨out2, h2post⟩
  simp only [List.drop_zero] at h2post
  rw [h2post, h1post, List.append_assoc]

/-- The `Guarantee` instance refines jam-lean's `Guarantee.encode` on guarantees whose reports carry
    the order invariants. -/
theorem guarantee_encode_refines_on :
    EncodeRefinesOn (fun g : Guarantee => ReportSorted g.report) Guarantee.Insts.Jam_codecEncode
      (fun g => (guarantee g).encode) :=
  fun g out hs hlen => guarantee_encode_refines g hs out hlen

/-- **$\mathcal{E}(\mathbf{E})$.** For an extrinsic whose guaranteed reports carry the order invariants
    (`ExtrinsicSorted`), the `Extrinsic` instance appends, without panicking, exactly jam-lean's
    `Extrinsic.encode` of the bridged extrinsic. -/
theorem extrinsic_encode_refines (x : Extrinsic) (hs : ExtrinsicSorted x) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (extrinsic x).encode.length ≤ Usize.max) :
    Extrinsic.Insts.Jam_codecEncode.encode x out ⦃ out' => bytes out' = bytes out ++ (extrinsic x).encode ⦄ := by
  unfold Extrinsic.Insts.Jam_codecEncode.encode
  simp only [extrinsic, Spec.Codec.extrinsic_eq, Spec.Codec.encodeTickets_eq, Spec.Codec.encodePreimages_eq,
    Spec.Codec.encodeGuarantees_eq, Spec.Codec.encodeAssurances_eq, Spec.Codec.varSeq_map_comp,
    List.length_append] at hlen ⊢
  have ht : (alloc.vec.Vec.deref x.tickets).val = x.tickets.val := by simp [alloc.vec.Vec.deref]
  have hp : (alloc.vec.Vec.deref x.preimages).val = x.preimages.val := by simp [alloc.vec.Vec.deref]
  have hg : (alloc.vec.Vec.deref x.guarantees).val = x.guarantees.val := by simp [alloc.vec.Vec.deref]
  have ha : (alloc.vec.Vec.deref x.assurances).val = x.assurances.val := by simp [alloc.vec.Vec.deref]
  have h1 := encode_var_seq_spec_fit _ _ ticketProof_encode_refines (alloc.vec.Vec.deref x.tickets) out
    (by rw [ht]; omega)
  step with h1 as ⟨out1, h1p⟩
  rw [ht] at h1p
  have l1 := bytes_length_of h1p
  have h2 := encode_var_seq_spec_fit _ _ preimage_encode_refines (alloc.vec.Vec.deref x.preimages) out1
    (by rw [hp]; omega)
  step with h2 as ⟨out2, h2p⟩
  rw [hp] at h2p
  have l2 := bytes_length_of h2p
  have h3 := encode_var_seq_spec_fit_on _ _ _ guarantee_encode_refines_on (alloc.vec.Vec.deref x.guarantees)
    (by rw [hg]; exact hs) out2 (by rw [hg]; omega)
  step with h3 as ⟨out3, h3p⟩
  rw [hg] at h3p
  have l3 := bytes_length_of h3p
  have h4 := encode_var_seq_spec_fit _ _ assurance_encode_refines (alloc.vec.Vec.deref x.assurances) out3
    (by rw [ha]; omega)
  step with h4 as ⟨out4, h4p⟩
  rw [ha] at h4p
  have l4 := bytes_length_of h4p
  step with disputes_encode_refines x.disputes out4 (by beta_reduce; omega) as ⟨out5, h5p⟩
  rw [h5p, h4p, h3p, h2p, h1p]
  simp only [List.append_assoc]

/-- **$\mathcal{E}(\mathbf{B})$.** For a block whose extrinsic carries the order invariants, the `Block`
    instance appends, without panicking, exactly jam-lean's `Block.encode` of the bridged block. -/
theorem block_encode_refines (b : Block) (hs : ExtrinsicSorted b.extrinsic) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (block b).encode.length ≤ Usize.max) :
    Block.Insts.Jam_codecEncode.encode b out ⦃ out' => bytes out' = bytes out ++ (block b).encode ⦄ := by
  unfold Block.Insts.Jam_codecEncode.encode
  simp only [block, Spec.Codec.block_eq, List.length_append] at hlen ⊢
  step with header_encode_refines b.header out (by beta_reduce; omega) as ⟨out1, h1p⟩
  have l1 := bytes_length_of h1p
  step with extrinsic_encode_refines b.extrinsic hs out1 (by omega) as ⟨out2, h2p⟩
  rw [h2p, h1p, List.append_assoc]

end Refines.JamCodec
