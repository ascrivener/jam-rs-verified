import Generated.JamBlock.Funs
import Refines.JamCodec
import Refines.JamCodec.Extrinsic
import Refines.JamHash.Blake2b
import Bridge.JamCollections
import Spec.BlockEncode
import Spec.ByteArray

/-! # jam-block: the hashes a block commits to (`crates/jam-block/src/encode.rs`)

* `header_hash_spec`: the Rust `header_hash` returns, without panicking, jam-lean's
  `JAM.Header.hash` of the bridged header, for any `Blake2b256` instance satisfying
  `Bridge.HashRefines`.
* `header_hash_blake2b`: the same for the proved `jam_hash::Blake2b`, with no hash hypothesis. -/

open Aeneas Aeneas.Std Result Bridge Bridge.JamCollections

namespace Refines.JamBlock

/-- **$\mathcal{H}(\mathcal{E}(\mathbf{H}))$.** For a Blake2b-256 instance satisfying `HashRefines`, and a
    header whose encoding fits in a `usize` (`hfit`, a physical bound), `header_hash` returns,
    without panicking, the 32 octets of jam-lean's `JAM.Header.hash (header h)`. -/
theorem header_hash_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (h : jam_codec.Header) (hfit : (header h).encode.length ≤ Usize.max) :
    jam_block.encode.header_hash inst h ⦃ r => octets32 r = JAM.Header.hash (header h) ⦄ := by
  unfold jam_block.encode.header_hash
  have he := Refines.JamCodec.header_encode_refines h (alloc.vec.Vec.new U8) (by simpa using hfit)
  step with he as ⟨out, hout⟩
  obtain ⟨r, hr, hro⟩ := hH (alloc.vec.Vec.deref out)
  simp only [hr, WP.spec_ok]
  rw [Spec.BlockEncode.header_hash_eq]
  have hin : byteArr (alloc.vec.Vec.deref out).val = ⟨(header h).encode.toArray⟩ := by
    have : bytes out = (header h).encode := by simpa [bytes] using hout
    simp only [byteArr, alloc.vec.Vec.deref, Slice.from_val]
    rw [← this]; rfl
  rw [hin] at hro
  rw [← hro, Spec.toList_eq_data]
  simp [octets32, byteArr]

/-- `header_hash_spec` at the proved `jam_hash::Blake2b`: no hash hypothesis left. -/
theorem header_hash_blake2b (h : jam_codec.Header) (hfit : (header h).encode.length ≤ Usize.max) :
    jam_block.encode.header_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 h ⦃ r =>
      octets32 r = JAM.Header.hash (header h) ⦄ :=
  header_hash_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines h hfit

/-! ## $\mathbf{H}_X$ -/

open jam_codec Refines.JamCodec

/-- A `HashRefines` hash of a vector holding the octets `m` returns jam-lean's $\mathcal{H}(m)$. -/
theorem hash_vec_spec {f : Slice U8 → Result (Std.Array U8 32#usize)} (hH : HashRefines f)
    (v : alloc.vec.Vec U8) (m : List UInt8) (hv : bytes v = m) :
    f (alloc.vec.Vec.deref v) ⦃ r => JAM.Codec.blob (ablob r) = JAM.hashL m ∧ octets32 r = JAM.hashL m ⦄ := by
  obtain ⟨r, hr, hro⟩ := hH (alloc.vec.Vec.deref v)
  simp only [hr, WP.spec_ok]
  have hin : byteArr (alloc.vec.Vec.deref v).val = ⟨m.toArray⟩ := by
    simp only [byteArr, alloc.vec.Vec.deref, Slice.from_val]
    rw [← hv]; rfl
  rw [hin] at hro
  rw [Spec.BlockEncode.hashL_eq, ← hro, Spec.toList_eq_data]
  constructor
  · simp [Spec.Codec.blob_eq, ablob, byteArr]
  · simp [octets32, byteArr]

/-- An element's encoding is no longer than the sequence's. -/
theorem length_le_seq {α : Type} (e : α → List UInt8) :
    ∀ (xs : List α) (x : α), x ∈ xs → (e x).length ≤ (JAM.Codec.seq e xs).length
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rw [Spec.Codec.seq_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_seq e ys x h; omega

/-- The element of $\mathbf{p}$ for one preimage: its service and the hash of its data. -/
abbrev pElem (q : Preimage) : List UInt8 :=
  JAM.Codec.fixed 4 (preimageItem q).requester ++ JAM.hashL (preimageItem q).blob.toList

theorem length_hashL (m : List UInt8) : (JAM.hashL m).length = 32 := by
  rw [Spec.BlockEncode.hashL_eq, Spec.toList_eq_data, Array.length_toList, ByteArray.size_data,
    Spec.Blake2b.hash256_size]

/-- Loop of `preimage_part`: from index `i`, appends the elements of $\mathbf{p}$ for the rest. -/
theorem preimage_part_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (xs : Slice Preimage) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq pElem (xs.val.drop i.val)).length ≤ Usize.max) :
    jam_block.encode.preimage_part_loop inst xs out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq pElem (xs.val.drop i.val) ⦄ := by
  unfold jam_block.encode.preimage_part_loop
  dsimp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [hd, Spec.Codec.seq_cons] at hlen ⊢
    simp only [List.length_append, pElem, Spec.Codec.length_fixed, length_hashL] at hlen
    step as ⟨q, hq⟩
    step as ⟨i2, hi2⟩
    have hiv : i2.val = q.requester.val := by rw [hi2]; exact cast_u64_val _ (by decide)
    step with encode_fixed_spec as ⟨out1, h1⟩
    have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
    step with hash_vec_spec hH q.blob (vblob q.blob).toList (by simp) as ⟨h, hh, _⟩
    step with encode_hash_spec as ⟨out2, h2⟩
    have l2 := bytes_length_of h2; rw [blob_ablob_length] at l2
    step as ⟨i3, hi3⟩
    step with preimage_part_loop_spec inst hH xs out2 i3 (by
      rw [show i3.val = i.val + 1 by scalar_tac]; omega) as ⟨out', h'⟩
    rw [h', h2, h1, hh, hiv, show i3.val = i.val + 1 by scalar_tac, hq]
    simp only [pElem, preimageItem, List.append_assoc]
  · have : xs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\mathbf{p}$: `preimage_part xs out` appends jam-lean's $\mathbf{p}$ of the bridged preimages. -/
theorem preimage_part_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (xs : Slice Preimage) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq pElem xs.val).length ≤ Usize.max) :
    jam_block.encode.preimage_part inst xs out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.varSeq pElem xs.val ⦄ := by
  unfold jam_block.encode.preimage_part
  rw [Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using slice_len_lt xs)
  step with encode_nat_spec_fit i1 out (by rw [hi1]; omega) as ⟨out1, h1⟩
  rw [hi1] at h1
  have l1 := bytes_length_of h1
  step with preimage_part_loop_spec inst hH xs out1 0#usize (by simpa using (by omega :
    out1.val.length + (JAM.Codec.seq pElem xs.val).length ≤ Usize.max)) as ⟨out2, h2⟩
  simp only [List.drop_zero] at h2
  rw [h2, h1, List.append_assoc]

/-- The element of $\mathbf{g}$ for one guarantee: the report's hash, the slot and the credential. -/
abbrev gElem (g : Guarantee) : List UInt8 :=
  JAM.hashL (guarantee g).report.encode ++ JAM.Codec.fixed 4 (guarantee g).slot ++
    JAM.encodeCredential (guarantee g).credential

/-- What `guarantee_part` needs of each guarantee: the report's order invariants, and its encoding fits. -/
def GOk (g : Guarantee) : Prop := ReportSorted g.report ∧ (guarantee g).report.encode.length ≤ Usize.max

/-- Loop of `guarantee_part`: from index `i`, appends the elements of $\mathbf{g}$ for the rest. -/
theorem guarantee_part_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (xs : Slice Guarantee) (hP : ∀ g ∈ xs.val, GOk g) (out : alloc.vec.Vec U8) (i : Usize)
    (hlen : out.val.length + (JAM.Codec.seq gElem (xs.val.drop i.val)).length ≤ Usize.max) :
    jam_block.encode.guarantee_part_loop inst xs out i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.seq gElem (xs.val.drop i.val) ⦄ := by
  unfold jam_block.encode.guarantee_part_loop
  dsimp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [hd, Spec.Codec.seq_cons] at hlen ⊢
    have hcred : ∀ g : Guarantee, JAM.encodeCredential (g.credential.val.map credential) =
        JAM.Codec.varSeq (fun c => JAM.Codec.fixed 2 (credential c).1 ++ JAM.Codec.blob (credential c).2)
          g.credential.val := fun g => by
      rw [Spec.Codec.encodeCredential_eq, Spec.Codec.varSeq_map_comp]
    simp only [List.length_append, gElem, guarantee, hcred, Spec.Codec.length_fixed, length_hashL] at hlen ⊢
    step as ⟨g, hg⟩
    have hgok : GOk g := by rw [hg]; exact hP _ (List.getElem_mem hi)
    obtain ⟨hs, hrl⟩ := hgok
    simp only [guarantee] at hrl
    step with workReport_encode_refines g.report hs.1 hs.2 (alloc.vec.Vec.new U8) (by simpa using hrl)
      as ⟨r, hr⟩
    step with hash_vec_spec hH r (workReport g.report).encode (by simpa using hr) as ⟨h, hh, _⟩
    step with encode_hash_spec as ⟨out1, h1⟩
    have l1 := bytes_length_of h1; rw [blob_ablob_length] at l1
    step as ⟨i2, hi2⟩
    have hiv : i2.val = g.slot.val := by rw [hi2]; exact cast_u64_val _ (by decide)
    step with encode_fixed_spec as ⟨out2, h2⟩
    have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
    have hdc : (alloc.vec.Vec.deref g.credential).val = g.credential.val := by simp [alloc.vec.Vec.deref]
    have h3 := encode_var_seq_spec_fit _ _ credential_encode_refines (alloc.vec.Vec.deref g.credential)
      out2 (by rw [hdc]; subst hg; omega)
    step with h3 as ⟨out3, h3p⟩
    rw [hdc] at h3p
    have l3 := bytes_length_of h3p
    step as ⟨i3, hi3⟩
    step with guarantee_part_loop_spec inst hH xs hP out3 i3 (by
      rw [show i3.val = i.val + 1 by scalar_tac]; subst hg; omega) as ⟨out', h'⟩
    rw [h', h3p, h2, h1, hh, hiv, show i3.val = i.val + 1 by scalar_tac, hg]
    simp only [List.append_assoc]
  · have : xs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Codec.seq_nil]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- $\mathbf{g}$: `guarantee_part xs out` appends jam-lean's $\mathbf{g}$ of the bridged guarantees. -/
theorem guarantee_part_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (xs : Slice Guarantee) (hP : ∀ g ∈ xs.val, GOk g) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + (JAM.Codec.varSeq gElem xs.val).length ≤ Usize.max) :
    jam_block.encode.guarantee_part inst xs out ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.varSeq gElem xs.val ⦄ := by
  unfold jam_block.encode.guarantee_part
  rw [Spec.Codec.varSeq_eq] at hlen ⊢
  simp only [List.length_append] at hlen
  step as ⟨i1, i1_post⟩
  have hi1 : i1.val = xs.val.length := by
    rw [i1_post, UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using slice_len_lt xs)
  step with encode_nat_spec_fit i1 out (by rw [hi1]; omega) as ⟨out1, h1⟩
  rw [hi1] at h1
  have l1 := bytes_length_of h1
  step with guarantee_part_loop_spec inst hH xs hP out1 0#usize (by simpa using (by omega :
    out1.val.length + (JAM.Codec.seq gElem xs.val).length ≤ Usize.max)) as ⟨out2, h2⟩
  simp only [List.drop_zero] at h2
  rw [h2, h1, List.append_assoc]

theorem bytes_new : bytes (alloc.vec.Vec.new U8) = [] := rfl

theorem len_new : (alloc.vec.Vec.new U8).val.length = 0 := rfl

/-- **$\mathbf{H}_X$.** For a Blake2b-256 instance satisfying `HashRefines`, an extrinsic whose guaranteed
    reports carry the order invariants (`ExtrinsicSorted`), and whose buffers fit in a `usize` (`hfit`,
    a physical bound), `extrinsic_hash` returns, without panicking, the 32 octets of jam-lean's
    `JAM.Extrinsic.hash (extrinsic x)`. -/
theorem extrinsic_hash_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (x : Extrinsic) (hs : ExtrinsicSorted x)
    (hfit : ((extrinsic x).hashParts.map List.length).sum + (extrinsic x).encode.length ≤ Usize.max) :
    jam_block.encode.extrinsic_hash inst x ⦃ r => octets32 r = JAM.Extrinsic.hash (extrinsic x) ⦄ := by
  have hcred : ∀ g : Guarantee, JAM.encodeCredential (g.credential.val.map credential) =
      JAM.Codec.varSeq (fun c => JAM.Codec.fixed 2 (credential c).1 ++ JAM.Codec.blob (credential c).2)
        g.credential.val := fun g => by
    rw [Spec.Codec.encodeCredential_eq, Spec.Codec.varSeq_map_comp]
  have pEq : Spec.BlockEncode.pPart (extrinsic x) = JAM.Codec.varSeq pElem x.preimages.val := by
    simp only [Spec.BlockEncode.pPart, extrinsic, Spec.Codec.varSeq_map_comp]
  have gEq : Spec.BlockEncode.gPart (extrinsic x) = JAM.Codec.varSeq gElem x.guarantees.val := by
    simp only [Spec.BlockEncode.gPart, extrinsic, Spec.Codec.varSeq_map_comp]
  -- every guarantee is sorted and its report's encoding fits
  have hgok : ∀ g ∈ x.guarantees.val, GOk g := by
    intro g hg
    refine ⟨hs g hg, ?_⟩
    have h1 : (guarantee g).report.encode.length ≤ (guarantee g).encode.length := by
      rw [Spec.Codec.guarantee_eq]; simp only [List.length_append]; omega
    have h2 := length_le_seq (fun g => (guarantee g).encode) x.guarantees.val g hg
    have h3 : (JAM.Codec.seq (fun g => (guarantee g).encode) x.guarantees.val).length ≤
        (extrinsic x).encode.length := by
      simp only [Spec.Codec.extrinsic_eq, extrinsic, Spec.Codec.encodeGuarantees_eq,
        Spec.Codec.varSeq_eq, Spec.Codec.seq_map_comp, List.length_append]
      omega
    omega
  have hmax : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  rw [Spec.BlockEncode.hashParts_eq] at hfit
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hfit
  have hE := hfit
  simp only [Spec.Codec.extrinsic_eq, List.length_append] at hE
  unfold jam_block.encode.extrinsic_hash
  -- E_T
  have ht : (alloc.vec.Vec.deref x.tickets).val = x.tickets.val := by simp [alloc.vec.Vec.deref]
  have tEq : JAM.encodeTickets (extrinsic x).tickets = JAM.Codec.varSeq (fun t =>
      JAM.Codec.fixed 1 (ticketProof t).attempt ++ JAM.Codec.blob (ticketProof t).proof) x.tickets.val := by
    simp only [extrinsic, Spec.Codec.encodeTickets_eq, Spec.Codec.varSeq_map_comp]
  have h1 := encode_var_seq_spec_fit _ _ ticketProof_encode_refines (alloc.vec.Vec.deref x.tickets)
    (alloc.vec.Vec.new U8) (by rw [ht, ← tEq, len_new]; omega)
  step with h1 as ⟨a, ha⟩
  rw [ht, ← tEq, bytes_new, List.nil_append] at ha
  step with hash_vec_spec hH a _ ha as ⟨a1, ha1, _⟩
  step with encode_hash_spec a1 (alloc.vec.Vec.new U8) (by rw [len_new]; scalar_tac) as ⟨parts, hp0⟩
  rw [bytes_new, List.nil_append, ha1] at hp0
  have l0 : parts.val.length = 32 := by
    have := congrArg List.length hp0; simpa [bytes_def, length_hashL] using this
  -- p
  have hpx : (alloc.vec.Vec.deref x.preimages).val = x.preimages.val := by simp [alloc.vec.Vec.deref]
  step with preimage_part_spec inst hH (alloc.vec.Vec.deref x.preimages) (alloc.vec.Vec.new U8)
    (by rw [hpx, ← pEq, len_new]; omega) as ⟨p, hp⟩
  rw [hpx, ← pEq, bytes_new, List.nil_append] at hp
  step with hash_vec_spec hH p _ hp as ⟨a2, ha2, _⟩
  step with encode_hash_spec a2 parts (by omega)
    as ⟨parts1, hp1⟩
  rw [ha2] at hp1
  -- g
  have hgx : (alloc.vec.Vec.deref x.guarantees).val = x.guarantees.val := by simp [alloc.vec.Vec.deref]
  step with guarantee_part_spec inst hH (alloc.vec.Vec.deref x.guarantees) (by rw [hgx]; exact hgok)
    (alloc.vec.Vec.new U8) (by rw [hgx, ← gEq, len_new]; omega) as ⟨g, hg⟩
  rw [hgx, ← gEq, bytes_new, List.nil_append] at hg
  step with hash_vec_spec hH g _ hg as ⟨a3, ha3, _⟩
  step with encode_hash_spec a3 parts1 (by
    have l1 := bytes_length_of hp1
    rw [length_hashL] at l1; omega) as ⟨parts2, hp2⟩
  rw [ha3] at hp2
  -- E_A
  have hax : (alloc.vec.Vec.deref x.assurances).val = x.assurances.val := by simp [alloc.vec.Vec.deref]
  have aEq : JAM.encodeAssurances (extrinsic x).assurances = JAM.Codec.varSeq (fun a =>
      JAM.Codec.bits (assurance a).bitfield ++ JAM.Codec.fixed 2 (assurance a).assurer ++
        JAM.Codec.blob (assurance a).signature) x.assurances.val := by
    simp only [extrinsic, Spec.Codec.encodeAssurances_eq, Spec.Codec.varSeq_map_comp]
  have h4 := encode_var_seq_spec_fit _ _ assurance_encode_refines (alloc.vec.Vec.deref x.assurances)
    (alloc.vec.Vec.new U8) (by rw [hax, ← aEq, len_new]; omega)
  step with h4 as ⟨s7, hs7⟩
  rw [hax, ← aEq, bytes_new, List.nil_append] at hs7
  step with hash_vec_spec hH s7 _ hs7 as ⟨a4, ha4, _⟩
  step with encode_hash_spec a4 parts2 (by
    have l1 := bytes_length_of hp1; have l2 := bytes_length_of hp2
    rw [length_hashL] at l1 l2; omega) as ⟨parts3, hp3⟩
  rw [ha4] at hp3
  -- E_D
  step with disputes_encode_refines x.disputes (alloc.vec.Vec.new U8) (by
    rw [len_new]; simp only [extrinsic] at hfit ⊢; omega) as ⟨d, hd⟩
  rw [bytes_new, List.nil_append] at hd
  step with hash_vec_spec hH d (extrinsic x).disputes.encode (by rw [hd]; rfl) as ⟨a5, ha5, _⟩
  step with encode_hash_spec a5 parts3 (by
    have l1 := bytes_length_of hp1; have l2 := bytes_length_of hp2
    have l3 := bytes_length_of hp3
    rw [length_hashL] at l1 l2 l3; omega) as ⟨parts4, hp4⟩
  rw [ha5] at hp4
  -- the hash of the five hashes
  step with hash_vec_spec hH parts4 _ (by rw [hp4, hp3, hp2, hp1, hp0]) as ⟨r, _, hr⟩
  rw [hr, Spec.BlockEncode.extrinsic_hash_eq]

/-- `extrinsic_hash_spec` at the proved `jam_hash::Blake2b`: no hash hypothesis left. -/
theorem extrinsic_hash_blake2b (x : Extrinsic) (hs : ExtrinsicSorted x)
    (hfit : ((extrinsic x).hashParts.map List.length).sum + (extrinsic x).encode.length ≤ Usize.max) :
    jam_block.encode.extrinsic_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 x ⦃ r =>
      octets32 r = JAM.Extrinsic.hash (extrinsic x) ⦄ :=
  extrinsic_hash_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines x hs hfit

end Refines.JamBlock
