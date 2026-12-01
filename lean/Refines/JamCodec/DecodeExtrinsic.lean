import Refines.JamCodec.Decode
import Spec.DecodeExtrinsic
import Spec.DecodeExtrinsicLen

/-! # The Rust extrinsic and block decoders refine jam-lean's (GP v0.8.1 Appendix C, $\mathcal{E}^{-1}$)

As in `Refines/JamCodec/Decode.lean`: each `*_at bs pos` of `crates/jam-codec` is proved to terminate
without panicking and return, through the bridge, what jam-lean's decoder returns at offset `pos`
(`Spec.Decode.at?`).

One difference is stated, not hidden: the Rust work report holds its core index in a `u16`, so
`work_report_at` rejects a core index of $2^{16}$ or more, which jam-lean's `WorkReport.decode` reads
as any natural. The theorems for terms containing work reports therefore say the Rust decoder returns
jam-lean's result *filtered* by "every core index is below $2^{16}$" (`Option.filter`), and a companion
(`extrinsic_decode_rejects_wide`) says what happens otherwise.

Sequences are read by one generic loop (`seq_at`, over the `DecodeAt` trait), proved once
(`seq_at_loop_spec`) for any element decoder that refines a jam-lean decoder (`DecSpec`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCodec

open jam_codec Bridge Spec.Decode

/-! ## Sequences of any element type -/

/-- The trait instance `inst` refines jam-lean's decoder `d` through `f`, on the terms `d` reads that
satisfy `P`, and every term it returns satisfies `Q`. -/
def DecSpec {T α : Type} (inst : DecodeAt T) (f : T → α) (d : JAM.Decoder α) (P : α → Bool)
    (Q : T → Prop) : Prop :=
  ∀ bs pos, inst.decode_at bs pos ⦃ r =>
    r.map (fun q => (f q.1, q.2.val)) = (at? d (blob bs) pos.val).filter (fun q => P q.1) ∧
      ∀ q, r = some q → Q q.1 ⦄

theorem filter_true {β : Type} (o : Option β) : o.filter (fun _ => true) = o := by
  cases o <;> rfl

/-- An instance that refines `d` outright is a `DecSpec` with no filter and no invariant. -/
theorem decSpec_plain {T α : Type} {inst : DecodeAt T} {f : T → α} {d : JAM.Decoder α}
    (h : ∀ bs pos, inst.decode_at bs pos ⦃ r =>
      r.map (fun q => (f q.1, q.2.val)) = at? d (blob bs) pos.val ⦄) :
    DecSpec inst f d (fun _ => true) (fun _ => True) := by
  intro bs pos
  apply WP.spec_mono (h bs pos)
  intro r hr
  exact ⟨by rw [filter_true]; exact hr, fun _ _ => trivial⟩

/-- Filtering the result of reading one term then a sequence, by "every term satisfies `P`". -/
theorem filter_bind_cons {α : Type} (P : α → Bool) (A : Option (α × Nat))
    (B : Nat → Option (List α × Nat)) :
    ((A.bind fun r => (B r.2).map (fun s => (r.1 :: s.1, s.2))).filter (fun s => s.1.all P)) =
      (A.filter (fun q => P q.1)).bind fun r =>
        ((B r.2).filter (fun s => s.1.all P)).map (fun s => (r.1 :: s.1, s.2)) := by
  rcases A with _ | ⟨a, p⟩
  · rfl
  · by_cases hp : P a = true
    · simp only [Option.bind_some, Option.filter_some, hp, ↓reduceIte, Option.bind_some]
      rcases B p with _ | ⟨s, q⟩
      · rfl
      · simp only [Option.map_some, Option.filter_some, List.all_cons, hp, Bool.true_and]
        split <;> rfl
    · simp only [Option.bind_some, Option.filter_some, hp, Bool.false_eq_true, ↓reduceIte,
        Option.bind_none]
      rcases B p with _ | ⟨s, q⟩
      · rfl
      · simp [hp]

/-- Loop of `seq_at`: `n - i` more terms from offset `p`, appended to `acc`. -/
theorem seq_at_loop_spec {T α : Type} {inst : DecodeAt T} {f : T → α} {d : JAM.Decoder α}
    {P : α → Bool} {Q : T → Prop} (hd : DecSpec inst f d P Q)
    (bs : Slice U8) (n : Usize) (acc : alloc.vec.Vec T) (p i : Usize)
    (hi : i.val ≤ n.val) (hacc : acc.val.length + (n.val - i.val) ≤ Usize.max)
    (hQ : ∀ x ∈ acc.val, Q x) :
    seq_at_loop inst bs n acc p i ⦃ r =>
      r.map (fun q => (q.1.val.map f, q.2.val)) =
        ((at? (JAM.Decoder.seqN (n.val - i.val) d) (blob bs) p.val).filter (fun s => s.1.all P)).map
          (fun s => (acc.val.map f ++ s.1, s.2)) ∧
      ∀ q, r = some q → ∀ x ∈ q.1.val, Q x ⦄ := by
  unfold seq_at_loop
  split
  · have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [hk, at?_seqN_succ, filter_bind_cons]
    step with hd bs p as ⟨o, ho, hoQ⟩
    rw [← ho]
    rcases o with _ | ⟨t, q⟩
    · simp
    · simp only [Option.map_some, Option.bind_some]
      have hQt : Q t := hoQ (t, q) rfl
      step*
      · simp only [acc1_post, List.length_append, List.length_singleton]; scalar_tac
      · intro x hx
        rw [acc1_post] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hQ x hx
        · simp at hx; rw [hx]; exact hQt
      · refine ⟨?_, by assumption⟩
        rw [r_post, i1_post, acc1_post, Option.map_map]
        congr 1; funext s
        simp
  · have : n.val - i.val = 0 := by scalar_tac
    rw [this, at?_seqN_zero]
    simp only [WP.spec_ok, Option.map_some, Option.filter_some, List.all_nil, ↓reduceIte,
      List.append_nil, Option.some.injEq, true_and]
    intro q hq
    cases hq
    exact hQ
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `var_seq_at` refines `JAM.Decoder.varSeq d`, filtered by "every term satisfies `P`". -/
theorem var_seq_at_spec {T α : Type} {inst : DecodeAt T} {f : T → α} {d : JAM.Decoder α}
    {P : α → Bool} {Q : T → Prop} (hd : DecSpec inst f d P Q) (bs : Slice U8) (pos : Usize) :
    var_seq_at inst bs pos ⦃ r =>
      r.map (fun q => (q.1.val.map f, q.2.val)) =
        (at? (JAM.Decoder.varSeq d) (blob bs) pos.val).filter (fun s => s.1.all P) ∧
      ∀ q, r = some q → ∀ x ∈ q.1.val, Q x ⦄ := by
  unfold var_seq_at
  rw [at?_varSeq_split]
  step with seq_len_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨n, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    have h := seq_at_loop_spec hd bs n (alloc.vec.Vec.new _) p 0#usize (by simp) (by simp; scalar_tac)
      (by simp)
    apply WP.spec_mono h
    intro r ⟨hr, hrQ⟩
    refine ⟨?_, hrQ⟩
    rw [hr]
    simp

/-- `var_seq_at` for an instance that refines `d` outright. -/
theorem var_seq_at_spec_plain {T α : Type} {inst : DecodeAt T} {f : T → α} {d : JAM.Decoder α}
    (hd : ∀ bs pos, inst.decode_at bs pos ⦃ r =>
      r.map (fun q => (f q.1, q.2.val)) = at? d (blob bs) pos.val ⦄) (bs : Slice U8) (pos : Usize) :
    var_seq_at inst bs pos ⦃ r =>
      r.map (fun q => (q.1.val.map f, q.2.val)) = at? (JAM.Decoder.varSeq d) (blob bs) pos.val ⦄ := by
  apply WP.spec_mono (var_seq_at_spec (decSpec_plain hd) bs pos)
  intro r ⟨hr, _⟩
  rw [hr]
  rcases at? (JAM.Decoder.varSeq d) (blob bs) pos.val with _ | ⟨s, q⟩
  · rfl
  · simp

/-! ## Primitives -/

/-- Loop of `var_at`: `v` holds the first `i` octets from `p`. -/
theorem var_at_loop_spec (bs : Slice U8) (p n : Usize) (v : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ n.val) (hb : p.val + n.val ≤ bs.val.length)
    (hv : v.val = (bs.val.drop p.val).take i.val) :
    var_at_loop bs p n v i ⦃ v' => v'.val = (bs.val.drop p.val).take n.val ⦄ := by
  unfold var_at_loop
  split
  · step*
    subst i2_post
    rw [i3_post, List.take_succ, List.getElem?_drop, List.getElem?_eq_getElem (by scalar_tac)]
    simp only [v1_post, hv, i1_post, Option.toList_some]
  · have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok, hv, this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `var_at` refines `JAM.Decoder.var`. -/
@[step]
theorem var_at_spec (bs : Slice U8) (pos : Usize) :
    var_at bs pos ⦃ r =>
      r.map (fun q => (vblob q.1, q.2.val)) = at? JAM.Decoder.var (blob bs) pos.val ⦄ := by
  unfold var_at
  rw [at?_var]
  step with decode_nat_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨n, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    have hp : p.val ≤ bs.val.length := by
      have := Spec.Pvm.decodeNat?_le ho.symm; simpa [blob] using this
    rw [at?_bytes, blob_size]
    have hi2 : ∀ i2 : U64, i2.val = (bs.val.length - p.val) % 2 ^ 64 → i2.val = bs.val.length - p.val := by
      intro i2 h
      have := usize_max_le_u64
      rw [h, Nat.mod_eq_of_lt (by scalar_tac)]
    step*
    · rw [if_neg (by have := hi2 i2 (by rw [i2_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits, i1_post]); scalar_tac)]
      rfl
    · have h2 := hi2 i2 (by rw [i2_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits, i1_post])
      have hn1 : n1.val = n.val := by
        rw [n1_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
      step with var_at_loop_spec bs p n1 (alloc.vec.Vec.new U8) 0#usize (by simp) (by scalar_tac)
        (by simp) as ⟨v, hv⟩
      step*
      rw [if_pos (by scalar_tac)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, by scalar_tac⟩
      rw [← hn1, blob_extract]
      apply byteArray_eq_of_toList
      simp [vblob, hv, List.map_take, List.map_drop]

/-- `bool_at` refines `JAM.Decoder.bool`. -/
@[step]
theorem bool_at_spec (bs : Slice U8) (pos : Usize) :
    bool_at bs pos ⦃ r =>
      r.map (fun q => (q.1, q.2.val)) = at? JAM.Decoder.bool (blob bs) pos.val ⦄ := by
  unfold bool_at
  rw [at?_bool]
  step with byte_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨d, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    by_cases h0 : d = 0#u8
    · simp [h0]
    have h0' : ¬ UInt8.ofNat d.val = 0 := fun h => h0 (by
      have := (u8_ofNat_eq_iff d 0 (by decide)).mp (by simpa using h); scalar_tac)
    by_cases h1 : d = 1#u8
    · simp [h1]
    · have h1' : ¬ UInt8.ofNat d.val = 1 := fun h => h1 (by
        have := (u8_ofNat_eq_iff d 1 (by decide)).mp (by simpa using h); scalar_tac)
      simp [h0, h1, h0', h1']

/-! ## Sets and dictionaries of hashes -/

/-- `hash_set_at` refines `JAM.Decoder.varHashSet`; the set it returns is strictly ascending. -/
@[step]
theorem hash_set_at_spec (bs : Slice U8) (pos : Usize) :
    hash_set_at bs pos ⦃ r =>
      r.map (fun q => (hashSet q.1, q.2.val)) = at? JAM.Decoder.varHashSet (blob bs) pos.val ∧
      ∀ q, r = some q → (q.1.val.map hashList).Pairwise (fun a b => compare a b = .lt) ⦄ := by
  unfold hash_set_at
  rw [at?_varHashSet]
  step with var_hashes_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨v, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some, List.map_map]
    have hl : ((fun (a : ByteArray) => a.toList) ∘ ablob) = hashList := rfl
    rw [hl]
    step with hashSet_from_sorted_spec v as ⟨o1, hs, hn⟩
    rcases o1 with _ | s
    · simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_implies, implies_true, and_true]
      rw [if_neg (hn rfl)]
    · obtain ⟨rfl, hsort⟩ := hs s rfl
      simp only [WP.spec_ok, Option.map_some, Option.some.injEq, forall_eq', hsort, and_true, ↓reduceIte]
      rfl

/-- The `DecodeAt` instance of `HashPair` refines a dictionary entry. -/
@[step]
theorem hashPair_decode_at_spec (bs : Slice U8) (pos : Usize) :
    HashPair.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (hashPair q.1, q.2.val)) = at? hashPairD (blob bs) pos.val ⦄ := by
  unfold HashPair.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_hashPairD]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp [hashPair, hashList]

/-- `hash_dict_at` refines `JAM.Decoder.varHashDict`; the dictionary it returns has strictly ascending
keys. -/
@[step]
theorem hash_dict_at_spec (bs : Slice U8) (pos : Usize) :
    hash_dict_at bs pos ⦃ r =>
      r.map (fun q => (hashDict q.1, q.2.val)) = at? JAM.Decoder.varHashDict (blob bs) pos.val ∧
      ∀ q, r = some q → (q.1.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt) ⦄ := by
  unfold hash_dict_at
  rw [at?_varHashDict]
  step with var_seq_at_spec_plain (inst := HashPair.Insts.Jam_codecDecodeAt) hashPair_decode_at_spec bs pos
    as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨v, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    step with hashDict_from_sorted_spec v as ⟨o1, hs, hn⟩
    rcases o1 with _ | s
    · simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_implies, implies_true, and_true]
      rw [if_neg (hn rfl)]
    · obtain ⟨rfl, hsort⟩ := hs s rfl
      simp only [WP.spec_ok, Option.map_some, Option.some.injEq, forall_eq', hsort, and_true, ↓reduceIte]
      rfl

/-! ## The work-report family -/

/-- `refine_context_at` refines `JAM.RefineContext.decode`; its prerequisites are strictly ascending. -/
@[step]
theorem refine_context_at_spec (bs : Slice U8) (pos : Usize) :
    refine_context_at bs pos ⦃ r =>
      r.map (fun q => (refineContext q.1, q.2.val)) = at? JAM.RefineContext.decode (blob bs) pos.val ∧
      ∀ q, r = some q → (q.1.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt) ⦄ := by
  unfold refine_context_at
  rw [at?_refineContext]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 4#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p3 as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p5 4#usize (by simp) as ⟨o6, ho6⟩
  rw [← ho6]; rcases o6 with _ | ⟨x6, p6⟩; · simp
  have h6 : x6.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho6]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p6 as ⟨o7, ho7⟩
  rw [← ho7]; rcases o7 with _ | ⟨x7, p7⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with hash_set_at_spec bs p7 as ⟨o8, ho8, hs8⟩
  rw [← ho8]; rcases o8 with _ | ⟨x8, p8⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  step with UScalar.cast_inBounds_spec .U32 x6 (by simp at h6 ⊢; scalar_tac) as ⟨i1, hi1⟩
  simp only [WP.spec_ok, Option.map_some, Option.some.injEq, forall_eq']
  exact ⟨by simp [refineContext, hi, hi1], hs8 _ rfl⟩

/-- `work_result_at` refines `JAM.WorkResult.decode` ($O^{-1}$). -/
@[step]
theorem work_result_at_spec (bs : Slice U8) (pos : Usize) :
    work_result_at bs pos ⦃ r =>
      r.map (fun q => (workResult q.1, q.2.val)) = at? JAM.WorkResult.decode (blob bs) pos.val ⦄ := by
  unfold work_result_at
  rw [at?_workResult]
  step with decode_nat_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨d, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    show (if d = 0#u64 then _ else _) ⦃ _ ⦄
    by_cases h0 : d = 0#u64
    · have hv : d.val = 0 := by scalar_tac
      rw [if_pos h0, if_pos hv]
      step with var_at_spec bs p as ⟨o1, ho1⟩
      rw [← ho1]; rcases o1 with _ | ⟨v, q⟩ <;> simp [workResult]
    have h0' : d.val ≠ 0 := fun h => h0 (by scalar_tac)
    rw [if_neg h0, if_neg h0']
    by_cases h1 : d = 1#u64
    · have hv : d.val = 1 := by scalar_tac
      rw [if_pos h1, if_pos hv]; simp [workResult, workError]
    have h1' : d.val ≠ 1 := fun h => h1 (by scalar_tac)
    rw [if_neg h1, if_neg h1']
    by_cases h2 : d = 2#u64
    · have hv : d.val = 2 := by scalar_tac
      rw [if_pos h2, if_pos hv]; simp [workResult, workError]
    have h2' : d.val ≠ 2 := fun h => h2 (by scalar_tac)
    rw [if_neg h2, if_neg h2']
    by_cases h3 : d = 3#u64
    · have hv : d.val = 3 := by scalar_tac
      rw [if_pos h3, if_pos hv]; simp [workResult, workError]
    have h3' : d.val ≠ 3 := fun h => h3 (by scalar_tac)
    rw [if_neg h3, if_neg h3']
    by_cases h4 : d = 4#u64
    · have hv : d.val = 4 := by scalar_tac
      rw [if_pos h4, if_pos hv]; simp [workResult, workError]
    have h4' : d.val ≠ 4 := fun h => h4 (by scalar_tac)
    rw [if_neg h4, if_neg h4']
    by_cases h5 : d = 5#u64
    · have hv : d.val = 5 := by scalar_tac
      rw [if_pos h5, if_pos hv]; simp [workResult, workError]
    have h5' : d.val ≠ 5 := fun h => h5 (by scalar_tac)
    rw [if_neg h5, if_neg h5']
    by_cases h6 : d = 6#u64
    · have hv : d.val = 6 := by scalar_tac
      rw [if_pos h6, if_pos hv]; simp [workResult, workError]
    have h6' : d.val ≠ 6 := fun h => h6 (by scalar_tac)
    rw [if_neg h6, if_neg h6']
    simp

/-- The `DecodeAt` instance of `WorkDigest` refines `JAM.WorkDigest.decode`. -/
@[step]
theorem workDigest_decode_at_spec (bs : Slice U8) (pos : Usize) :
    WorkDigest.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (workDigest q.1, q.2.val)) = at? JAM.WorkDigest.decode (blob bs) pos.val ⦄ := by
  unfold WorkDigest.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_workDigest]
  step with fixed_at_spec bs pos 4#usize (by simp) as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  have h1 : x1.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho1]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p3 8#usize (by simp) as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with work_result_at_spec bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p5 as ⟨o6, ho6⟩
  rw [← ho6]; rcases o6 with _ | ⟨x6, p6⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p6 as ⟨o7, ho7⟩
  rw [← ho7]; rcases o7 with _ | ⟨x7, p7⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p7 as ⟨o8, ho8⟩
  rw [← ho8]; rcases o8 with _ | ⟨x8, p8⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p8 as ⟨o9, ho9⟩
  rw [← ho9]; rcases o9 with _ | ⟨x9, p9⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p9 as ⟨o10, ho10⟩
  rw [← ho10]; rcases o10 with _ | ⟨x10, p10⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x1 (by simp at h1 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [workDigest, hi]

/-- `availability_spec_at` refines `JAM.AvailabilitySpec.decode`. -/
@[step]
theorem availability_spec_at_spec (bs : Slice U8) (pos : Usize) :
    availability_spec_at bs pos ⦃ r =>
      r.map (fun q => (availabilitySpec q.1, q.2.val)) =
        at? JAM.AvailabilitySpec.decode (blob bs) pos.val ⦄ := by
  unfold availability_spec_at
  rw [at?_availabilitySpec]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 4#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p3 2#usize (by simp) as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  have h4 : x4.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho4]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p5 2#usize (by simp) as ⟨o6, ho6⟩
  rw [← ho6]; rcases o6 with _ | ⟨x6, p6⟩; · simp
  have h6 : x6.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho6]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  step with UScalar.cast_inBounds_spec .U16 x4 (by simp at h4 ⊢; scalar_tac) as ⟨i1, hi1⟩
  step with UScalar.cast_inBounds_spec .U16 x6 (by simp at h6 ⊢; scalar_tac) as ⟨i2, hi2⟩
  simp [availabilitySpec, hi, hi1, hi2]

/-- `work_report_at` refines `JAM.WorkReport.decode` on reports whose core index is below $2^{16}$:
it returns jam-lean's result filtered by that test (a wider core index is rejected, as the Rust field
is a `u16`). Every report it returns carries the order invariants `ReportSorted`. -/
@[step]
theorem work_report_at_spec (bs : Slice U8) (pos : Usize) :
    work_report_at bs pos ⦃ r =>
      r.map (fun q => (workReport q.1, q.2.val)) =
        (at? JAM.WorkReport.decode (blob bs) pos.val).filter (fun q => decide (q.1.core < 2 ^ 16)) ∧
      ∀ q, r = some q → ReportSorted q.1 ⦄ := by
  unfold work_report_at
  rw [at?_workReport_filter]
  step with availability_spec_at_spec bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with refine_context_at_spec bs p1 as ⟨o2, ho2, hs2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  by_cases hc : 65536 ≤ x3.val
  · have hc' : ¬ x3.val < 2 ^ 16 := by scalar_tac
    simp [hc, hc']
  have hc' : x3.val < 2 ^ 16 := by scalar_tac
  have hc2 : ¬ (x3 ≥ 65536#u64) := by scalar_tac
  simp only [hc', ↓reduceIte]
  show (if x3 ≥ 65536#u64 then _ else _) ⦃ _ ⦄
  rw [if_neg hc2]
  step with bytes_at_spec 32#usize bs p3 as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with decode_nat_spec bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_at_spec bs p5 as ⟨o6, ho6⟩
  rw [← ho6]; rcases o6 with _ | ⟨x6, p6⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with hash_dict_at_spec bs p6 as ⟨o7, ho7, hs7⟩
  rw [← ho7]; rcases o7 with _ | ⟨x7, p7⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := WorkDigest.Insts.Jam_codecDecodeAt) workDigest_decode_at_spec bs p7
    as ⟨o8, ho8⟩
  rw [← ho8]; rcases o8 with _ | ⟨x8, p8⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U16 x3 (by simp; scalar_tac) as ⟨i, hi⟩
  simp only [WP.spec_ok, Option.map_some, Option.some.injEq, forall_eq']
  exact ⟨by simp [workReport, hi], hs2 _ rfl, hs7 _ rfl⟩

/-- The `DecodeAt` instance of `Credential` refines a credential entry. -/
@[step]
theorem credential_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Credential.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (credential q.1, q.2.val)) = at? credentialD (blob bs) pos.val ⦄ := by
  unfold Credential.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_credentialD]
  step with fixed_at_spec bs pos 2#usize (by simp) as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  have h1 : x1.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho1]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 64#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U16 x1 (by simp at h1 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [credential, hi]

/-- The `DecodeAt` instance of `Guarantee` refines `JAM.Guarantee.decode` on guarantees whose report's
core index is below $2^{16}$; the reports it returns carry `ReportSorted`. -/
theorem guarantee_decSpec :
    DecSpec Guarantee.Insts.Jam_codecDecodeAt guarantee JAM.Guarantee.decode
      (fun g => decide (g.report.core < 2 ^ 16)) (fun g => ReportSorted g.report) := by
  intro bs pos
  show Guarantee.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ _ ⦄
  unfold Guarantee.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_guarantee_filter]
  step with work_report_at_spec bs pos as ⟨o1, ho1, hs1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 4#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := Credential.Insts.Jam_codecDecodeAt) credential_decode_at_spec bs p2
    as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  simp only [WP.spec_ok, Option.map_some, Option.some.injEq, forall_eq']
  exact ⟨by simp [guarantee, hi], hs1 _ rfl⟩

/-! ## Tickets, preimages and disputes -/

/-- The `DecodeAt` instance of `TicketProof` refines an element of $\mathcal{E}_T^{-1}$. -/
@[step]
theorem ticketProof_decode_at_spec (bs : Slice U8) (pos : Usize) :
    TicketProof.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (ticketProof q.1, q.2.val)) = at? ticketProofD (blob bs) pos.val ⦄ := by
  unfold TicketProof.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_ticketProofD]
  step with fixed_at_spec bs pos 1#usize (by simp) as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  have h1 : x1.val < 256 ^ 1 := at?_fixed_lt (by rw [← ho1]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 784#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U8 x1 (by simp at h1 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [ticketProof, hi]

/-- The `DecodeAt` instance of `Preimage` refines an element of $\mathcal{E}_P^{-1}$. -/
@[step]
theorem preimage_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Preimage.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (preimageItem q.1, q.2.val)) = at? preimageD (blob bs) pos.val ⦄ := by
  unfold Preimage.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_preimageD]
  step with fixed_at_spec bs pos 4#usize (by simp) as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  have h1 : x1.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho1]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with var_at_spec bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x1 (by simp at h1 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [preimageItem, hi]

/-- The `DecodeAt` instance of `Judgment` refines a judgment. -/
@[step]
theorem judgment_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Judgment.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (judgment q.1, q.2.val)) = at? judgmentD (blob bs) pos.val ⦄ := by
  unfold Judgment.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_judgmentD]
  step with bool_at_spec bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 2#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 64#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U16 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [judgment, hi]

/-- The `DecodeAt` instance of `Verdict` refines a verdict. -/
@[step]
theorem verdict_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Verdict.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (verdict q.1, q.2.val)) = at? verdictD (blob bs) pos.val ⦄ := by
  unfold Verdict.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_verdictD]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 4#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 4 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := Judgment.Insts.Jam_codecDecodeAt) judgment_decode_at_spec bs p2
    as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U32 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [verdict, hi]

/-- The `DecodeAt` instance of `Culprit` refines a culprit. -/
@[step]
theorem culprit_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Culprit.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (culprit q.1, q.2.val)) = at? culpritD (blob bs) pos.val ⦄ := by
  unfold Culprit.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_culpritD]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 64#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp [culprit]

/-- The `DecodeAt` instance of `Fault` refines a fault. -/
@[step]
theorem fault_decode_at_spec (bs : Slice U8) (pos : Usize) :
    Fault.Insts.Jam_codecDecodeAt.decode_at bs pos ⦃ r =>
      r.map (fun q => (fault q.1, q.2.val)) = at? faultD (blob bs) pos.val ⦄ := by
  unfold Fault.Insts.Jam_codecDecodeAt.decode_at
  rw [at?_faultD]
  step with bytes_at_spec 32#usize bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bool_at_spec bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 32#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 64#usize bs p3 as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  simp [fault]

/-- `disputes_at` refines `JAM.Disputes.decode` ($\mathcal{E}_D^{-1}$). -/
@[step]
theorem disputes_at_spec (bs : Slice U8) (pos : Usize) :
    disputes_at bs pos ⦃ r =>
      r.map (fun q => (disputes q.1, q.2.val)) = at? JAM.Disputes.decode (blob bs) pos.val ⦄ := by
  unfold disputes_at
  rw [at?_disputes]
  step with var_seq_at_spec_plain (inst := Verdict.Insts.Jam_codecDecodeAt) verdict_decode_at_spec bs pos
    as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := Culprit.Insts.Jam_codecDecodeAt) culprit_decode_at_spec bs p1
    as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := Fault.Insts.Jam_codecDecodeAt) fault_decode_at_spec bs p2
    as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp [disputes]

/-! ## Bit fields -/

/-- `bit_at bs pos i` is bit `i mod 8` of the octet `bs[pos + i / 8]`. -/
@[step]
theorem bit_at_spec (bs : Slice U8) (pos i : Usize) (h : pos.val + i.val / 8 < bs.val.length) :
    bit_at bs pos i ⦃ b => b = PVM.Num.bit (bs.val[pos.val + i.val / 8]!).val (i.val % 8) ⦄ := by
  unfold bit_at
  step*
  have hidx : (bs.val[pos.val + i.val / 8]!) = i3 := by
    rw [i3_post, getElem!_pos bs.val _ (by scalar_tac)]
    simp [i2_post, i1_post]
  have h6 : i6.val = i3.val / 2 ^ (i.val % 8) % 2 := by
    rw [i6_post, UScalar.val_and, i5_post, i4_post, Nat.shiftRight_eq_div_pow]
    simp [Nat.and_one_is_mod]
  rw [hidx, PVM.Num.bit]
  apply decide_eq_decide.mpr
  rw [← h6]
  constructor
  · intro h; rw [h]; rfl
  · intro h; scalar_tac

/-- Bit `j` of the bit field at `bs[pos ..]`, least significant first. -/
def bitOf (bs : Slice U8) (pos j : Nat) : Bool := PVM.Num.bit (bs.val[pos + j / 8]!).val (j % 8)

/-- Loop of `bits_at`: `v` holds bits `0 .. i`. -/
theorem bits_at_loop_spec (bs : Slice U8) (pos n : Usize) (v : alloc.vec.Vec Bool) (i : Usize)
    (hi : i.val ≤ n.val) (hb : pos.val + (n.val + 7) / 8 ≤ bs.val.length)
    (hv : v.val = (List.range i.val).map (bitOf bs pos.val)) :
    bits_at_loop bs pos n v i ⦃ v' => v'.val = (List.range n.val).map (bitOf bs pos.val) ⦄ := by
  unfold bits_at_loop
  split
  · step with bit_at_spec bs pos i (by scalar_tac) as ⟨b, hb'⟩
    step*
    · simp only [hv, List.length_map, List.length_range]; scalar_tac
    · rw [v1_post, hv, i1_post, List.range_succ, List.map_append, hb']
      rfl
  · have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok, hv, this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- The octets `bs[pos .. pos + L)` as jam-lean reads them: octet `j` is `bs[pos + j]`. -/
theorem extract_getD (bs : Slice U8) (pos L j : Nat) (h : pos + L ≤ bs.val.length) (hj : j < L) :
    (((blob bs).extract pos (pos + L)).toList.getD j 0).toNat = (bs.val[pos + j]!).val := by
  rw [blob_extract, Spec.toList_ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos hj, List.getElem?_drop, sbytes_def, List.getElem?_map,
    List.getElem?_eq_getElem (by omega), getElem!_pos bs.val _ (by omega)]
  have : (bs.val[pos + j]).val < 256 := by have := (bs.val[pos + j]).hBounds; scalar_tac
  simp only [Option.map_some, Option.getD_some]
  simp

theorem extract_length (bs : Slice U8) (pos L : Nat) (h : pos + L ≤ bs.val.length) :
    ((blob bs).extract pos (pos + L)).toList.length = L := by
  rw [length_toList, ByteArray.size_extract, blob_size]; omega

/-- `bits_at bs pos n` refines `JAM.Decoder.bits n`. -/
@[step]
theorem bits_at_spec (bs : Slice U8) (pos n : Usize) :
    bits_at bs pos n ⦃ r =>
      r.map (fun q => (q.1.val, q.2.val)) = at? (JAM.Decoder.bits n.val) (blob bs) pos.val ⦄ := by
  unfold bits_at
  rw [at?_bits, at?_bytes, blob_size]
  step*
  step with (show (if i1 = 0#usize then ok 0#usize else ok 1#usize) ⦃ i2 =>
      i2.val = if n.val % 8 = 0 then 0 else 1 ⦄ by
    split
    · simp only [WP.spec_ok]; rw [if_pos (by scalar_tac)]; rfl
    · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]; rfl) as ⟨i2, hi2⟩
  have hsum : i.val + i2.val = (n.val + 7) / 8 := by
    rw [i_post, hi2]; split <;> omega
  step with (show (i + i2) ⦃ len => len.val = (n.val + 7) / 8 ⦄ by
    step*) as ⟨len, hlen⟩
  rw [← hlen]
  split
  · simp only [WP.spec_ok, Option.map_none]
    rw [if_neg (by scalar_tac)]; rfl
  step as ⟨i5, hi5⟩
  split
  · simp only [WP.spec_ok, Option.map_none]
    rw [if_neg (by scalar_tac)]; rfl
  have hb : pos.val + len.val ≤ bs.val.length := by scalar_tac
  rw [if_pos hb, Option.bind_some]
  simp only
  rw [Spec.Decode.decodeBits?_eq _ _ (by rw [extract_length bs _ _ hb, hlen])]
  have hmap : ((List.range n.val).map fun j =>
      PVM.Num.bit (((blob bs).extract pos.val (pos.val + len.val)).toList.getD (j / 8) 0).toNat (j % 8)) =
      (List.range n.val).map (bitOf bs pos.val) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [extract_getD bs _ _ _ hb (by omega)]
    rfl
  rw [hmap]
  step with bits_at_loop_spec bs pos n (alloc.vec.Vec.new Bool) 0#usize (by simp) (by scalar_tac) (by simp)
    as ⟨v, hv⟩
  step as ⟨i6, hi6⟩
  split
  · rename_i h6
    have h8 : n.val % 8 ≠ 0 := by simp at h6; scalar_tac
    step*
    · rename_i hc
      have hx : (((blob bs).extract pos.val (pos.val + len.val)).toList.getD (n.val / 8) 0).toNat = i9.val := by
        rw [extract_getD bs _ _ _ hb (by omega), i9_post, getElem!_pos bs.val _ (by scalar_tac)]
        simp [i8_post, i7_post]
      rw [hx]
      have h10 : i10.val = i9.val / 2 ^ (n.val % 8) := by
        rw [i10_post, ← hi6, Nat.shiftRight_eq_div_pow]
      have : i10.val ≠ 0 := by simp at hc; scalar_tac
      rw [if_neg (by omega)]; rfl
    · rename_i hc
      have hx : (((blob bs).extract pos.val (pos.val + len.val)).toList.getD (n.val / 8) 0).toNat = i9.val := by
        rw [extract_getD bs _ _ _ hb (by omega), i9_post, getElem!_pos bs.val _ (by scalar_tac)]
        simp [i8_post, i7_post]
      rw [hx]
      have h10 : i10.val = i9.val / 2 ^ (n.val % 8) := by
        rw [i10_post, ← hi6, Nat.shiftRight_eq_div_pow]
      have : i10.val = 0 := by simp at hc; scalar_tac
      rw [if_pos (Or.inr (by omega))]
      step*
      simp [hv, i11_post]
  · rename_i h6
    have h8 : n.val % 8 = 0 := by simp at h6; scalar_tac
    step*
    rw [if_pos (Or.inl h8)]
    simp [hv, i7_post]

/-! ## Assurances -/

/-- `assurance_at` refines an element of $\mathcal{E}_A^{-1}$ with `core_count` bits. -/
@[step]
theorem assurance_at_spec (bs : Slice U8) (pos c : Usize) :
    assurance_at bs pos c ⦃ r =>
      r.map (fun q => (assurance q.1, q.2.val)) = at? (assuranceD c.val) (blob bs) pos.val ⦄ := by
  unfold assurance_at
  rw [at?_assuranceD]
  step with bits_at_spec bs pos c as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with fixed_at_spec bs p1 2#usize (by simp) as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  have h2 : x2.val < 256 ^ 2 := at?_fixed_lt (by rw [← ho2]; rfl)
  simp only [Option.map_some, Option.bind_some]
  step with bytes_at_spec 64#usize bs p2 as ⟨o3, ho3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with UScalar.cast_inBounds_spec .U16 x2 (by simp at h2 ⊢; scalar_tac) as ⟨i, hi⟩
  simp [assurance, hi]

/-- Loop of `assurances_seq_at`: `n - i` more assurances from offset `p`, appended to `acc`. -/
theorem assurances_seq_at_loop_spec (bs : Slice U8) (c n : Usize) (acc : alloc.vec.Vec Assurance)
    (p i : Usize) (hi : i.val ≤ n.val) (hacc : acc.val.length + (n.val - i.val) ≤ Usize.max) :
    assurances_seq_at_loop bs c n acc p i ⦃ r =>
      r.map (fun q => (q.1.val.map assurance, q.2.val)) =
        (at? (JAM.Decoder.seqN (n.val - i.val) (assuranceD c.val)) (blob bs) p.val).map
          (fun s => (acc.val.map assurance ++ s.1, s.2)) ⦄ := by
  unfold assurances_seq_at_loop
  split
  · have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [hk, at?_seqN_succ]
    step with assurance_at_spec bs p c as ⟨o, ho⟩
    rw [← ho]
    rcases o with _ | ⟨t, q⟩
    · simp
    · simp only [Option.map_some, Option.bind_some]
      step*
      · simp only [acc1_post, List.length_append, List.length_singleton]; scalar_tac
      · rw [r_post, i1_post, acc1_post, Option.map_map]
        congr 1; funext s
        simp
  · have : n.val - i.val = 0 := by scalar_tac
    rw [this, at?_seqN_zero]
    simp
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `assurances_at` refines `JAM.decodeAssurances p` ($\mathcal{E}_A^{-1}$) for `p.coreCount = c`. -/
@[step]
theorem assurances_at_spec (bs : Slice U8) (pos c : Usize) :
    assurances_at bs pos c ⦃ r =>
      r.map (fun q => (q.1.val.map assurance, q.2.val)) =
        at? (JAM.Decoder.varSeq (assuranceD c.val)) (blob bs) pos.val ⦄ := by
  unfold assurances_at assurances_seq_at
  rw [at?_varSeq_split]
  step with seq_len_at_spec bs pos as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | ⟨n, p⟩
  · simp
  · simp only [Option.map_some, Option.bind_some]
    have h := assurances_seq_at_loop_spec bs c n (alloc.vec.Vec.new _) p 0#usize (by simp)
      (by simp; scalar_tac)
    apply WP.spec_mono h
    intro r hr
    rw [hr]
    simp

/-! ## The extrinsic and the block -/

/-- `extrinsic_at` refines `JAM.Extrinsic.decode p` for `p.coreCount = c`, filtered by `CoresFit`, and
every extrinsic it returns carries `ExtrinsicSorted`. -/
@[step]
theorem extrinsic_at_spec (p : JAM.Params) (bs : Slice U8) (pos c : Usize) (hp : p.coreCount = c.val) :
    extrinsic_at bs pos c ⦃ r =>
      r.map (fun q => (extrinsic q.1, q.2.val)) =
        (at? (JAM.Extrinsic.decode p) (blob bs) pos.val).filter (fun q => decide (CoresFit q.1)) ∧
      ∀ q, r = some q → ExtrinsicSorted q.1 ⦄ := by
  unfold extrinsic_at
  rw [at?_extrinsic_filter, hp]
  step with var_seq_at_spec_plain (inst := TicketProof.Insts.Jam_codecDecodeAt) ticketProof_decode_at_spec
    bs pos as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec_plain (inst := Preimage.Insts.Jam_codecDecodeAt) preimage_decode_at_spec
    bs p1 as ⟨o2, ho2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with var_seq_at_spec guarantee_decSpec bs p2 as ⟨o3, ho3, hs3⟩
  rw [← ho3]; rcases o3 with _ | ⟨x3, p3⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with assurances_at_spec bs p3 c as ⟨o4, ho4⟩
  rw [← ho4]; rcases o4 with _ | ⟨x4, p4⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with disputes_at_spec bs p4 as ⟨o5, ho5⟩
  rw [← ho5]; rcases o5 with _ | ⟨x5, p5⟩; · simp
  simp [extrinsic]
  exact hs3 _ rfl

/-- **T2.** `decode_extrinsic` refines jam-lean's extrinsic decoder $\mathcal{E}^{-1}$ for $\mathbf{E}$ on
extrinsics whose guaranteed reports' core indices are below $2^{16}$ (`CoresFit`): it accepts exactly the
blobs `JAM.Decoder.run (JAM.Extrinsic.decode p)` accepts with a `CoresFit` result, with the same
extrinsic, for `p.coreCount = core_count`. Every extrinsic it returns carries `ExtrinsicSorted`. -/
@[step]
theorem decode_extrinsic_spec (p : JAM.Params) (bs : Slice U8) (c : Usize) (hp : p.coreCount = c.val) :
    decode_extrinsic bs c ⦃ r =>
      r.map extrinsic =
        (JAM.Decoder.run (JAM.Extrinsic.decode p) (blob bs)).toOption.filter (fun x => decide (CoresFit x)) ∧
      ∀ x ∈ r, ExtrinsicSorted x ⦄ := by
  unfold decode_extrinsic
  rw [run_toOption]
  step with extrinsic_at_spec p bs 0#usize c hp as ⟨o, ho, hs⟩
  generalize at? (JAM.Extrinsic.decode p) (blob bs) 0 = A at ho ⊢
  rcases o with _ | ⟨x, q⟩
  · rcases A with _ | ⟨y, q'⟩
    · simp
    · simp only [Option.map_none, Option.filter_some] at ho
      split at ho
      · simp at ho
      · rename_i hP
        simp only [WP.spec_ok, Option.map_none, Option.mem_def, reduceCtorEq, false_implies,
          implies_true, and_true]
        split
        · rw [Option.filter_some, if_neg hP]
        · rfl
  · rcases A with _ | ⟨y, q'⟩
    · simp at ho
    · simp only [Option.map_some, Option.filter_some] at ho
      split at ho
      · rename_i hP
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        have hx := hs (x, q) rfl
        by_cases hq : q = Slice.len bs
        · simp only [hq, blob_size, Option.mem_def]
          simp [Option.filter_some, hP, hx]
        · have hq' : q.val ≠ bs.val.length := fun h' => hq (by scalar_tac)
          simp [hq, hq']
      · simp at ho

/-- `block_at` refines `JAM.Block.decode p` for `p.epochLen = e` and `p.coreCount = c`, filtered by
`CoresFit` of the extrinsic, and every block it returns has an extrinsic carrying `ExtrinsicSorted`. -/
@[step]
theorem block_at_spec (p : JAM.Params) (bs : Slice U8) (pos e c : Usize) (he : p.epochLen = e.val)
    (hc : p.coreCount = c.val) :
    block_at bs pos e c ⦃ r =>
      r.map (fun q => (block q.1, q.2.val)) =
        (at? (JAM.Block.decode p) (blob bs) pos.val).filter (fun q => decide (CoresFit q.1.extrinsic)) ∧
      ∀ q, r = some q → ExtrinsicSorted q.1.extrinsic ⦄ := by
  unfold block_at
  rw [at?_block_filter]
  step with header_at_spec p bs pos e he as ⟨o1, ho1⟩
  rw [← ho1]; rcases o1 with _ | ⟨x1, p1⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  step with extrinsic_at_spec p bs p1 c hc as ⟨o2, ho2, hs2⟩
  rw [← ho2]; rcases o2 with _ | ⟨x2, p2⟩; · simp
  simp only [Option.map_some, Option.bind_some]
  simp [block]
  exact hs2 _ rfl

/-- **T3.** `decode_block` refines jam-lean's block decoder $\mathcal{E}^{-1}$ for $\mathbf{B}$ on blocks
whose guaranteed reports' core indices are below $2^{16}$: it accepts exactly the blobs
`JAM.Decoder.run (JAM.Block.decode p)` accepts with a `CoresFit` extrinsic, with the same block, for
`p.epochLen = epoch_len` and `p.coreCount = core_count`. Every block it returns has an extrinsic carrying
`ExtrinsicSorted`. -/
@[step]
theorem decode_block_spec (p : JAM.Params) (bs : Slice U8) (e c : Usize) (he : p.epochLen = e.val)
    (hc : p.coreCount = c.val) :
    decode_block bs e c ⦃ r =>
      r.map block =
        (JAM.Decoder.run (JAM.Block.decode p) (blob bs)).toOption.filter
          (fun b => decide (CoresFit b.extrinsic)) ∧
      ∀ b ∈ r, ExtrinsicSorted b.extrinsic ⦄ := by
  unfold decode_block
  rw [run_toOption]
  step with block_at_spec p bs 0#usize e c he hc as ⟨o, ho, hs⟩
  generalize at? (JAM.Block.decode p) (blob bs) 0 = A at ho ⊢
  rcases o with _ | ⟨x, q⟩
  · rcases A with _ | ⟨y, q'⟩
    · simp
    · simp only [Option.map_none, Option.filter_some] at ho
      split at ho
      · simp at ho
      · rename_i hP
        simp only [WP.spec_ok, Option.map_none, Option.mem_def, reduceCtorEq, false_implies,
          implies_true, and_true]
        split
        · rw [Option.filter_some, if_neg hP]
        · rfl
  · rcases A with _ | ⟨y, q'⟩
    · simp at ho
    · simp only [Option.map_some, Option.filter_some] at ho
      split at ho
      · rename_i hP
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        have hx := hs (x, q) rfl
        by_cases hq : q = Slice.len bs
        · simp only [hq, blob_size, Option.mem_def]
          simp [Option.filter_some, hP, hx]
        · have hq' : q.val ≠ bs.val.length := fun h' => hq (by scalar_tac)
          simp [hq, hq']
      · simp at ho

/-- `decode_extrinsic_spec`'s parameter hypothesis is satisfiable: at `JAM.Params.tiny` (C = 2). -/
theorem decode_extrinsic_tiny (bs : Slice U8) :
    decode_extrinsic bs 2#usize ⦃ r =>
      r.map extrinsic =
        (JAM.Decoder.run (JAM.Extrinsic.decode JAM.Params.tiny) (blob bs)).toOption.filter
          (fun x => decide (CoresFit x)) ∧
      ∀ x ∈ r, ExtrinsicSorted x ⦄ :=
  decode_extrinsic_spec JAM.Params.tiny bs 2#usize rfl

/-- `decode_block_spec`'s parameter hypotheses are satisfiable: at `JAM.Params.tiny` (E = 12, C = 2). -/
theorem decode_block_tiny (bs : Slice U8) :
    decode_block bs 12#usize 2#usize ⦃ r =>
      r.map block =
        (JAM.Decoder.run (JAM.Block.decode JAM.Params.tiny) (blob bs)).toOption.filter
          (fun b => decide (CoresFit b.extrinsic)) ∧
      ∀ b ∈ r, ExtrinsicSorted b.extrinsic ⦄ :=
  decode_block_spec JAM.Params.tiny bs 12#usize 2#usize rfl rfl

/-- **The `u16` divergence.** An extrinsic jam-lean's decoder accepts but whose guarantees include a core
index of $2^{16}$ or more is rejected by `decode_extrinsic` (the Rust work report's core index is a `u16`).
A guarantee is valid only for a core index below `C`, so with `C < 2^16` no such extrinsic is valid; the
README's divergence row records this. -/
theorem extrinsic_decode_rejects_wide (p : JAM.Params) (bs : Slice U8) (c : Usize)
    (hp : p.coreCount = c.val) (x : JAM.Extrinsic)
    (hx : (JAM.Decoder.run (JAM.Extrinsic.decode p) (blob bs)).toOption = some x) (hw : ¬ CoresFit x) :
    decode_extrinsic bs c ⦃ r => r = none ⦄ := by
  apply WP.spec_mono (decode_extrinsic_spec p bs c hp)
  intro r ⟨hr, _⟩
  rw [hx, Option.filter_some, if_neg (by simpa using hw)] at hr
  cases r
  · rfl
  · simp at hr

/-! ## Encoding length and `hfit` -/

/-- An extrinsic the Rust decoder accepts encodes (jam-lean's $\mathcal{E}$ of its bridge) to exactly as
many octets as the input: the decoders are canonical (`Spec.Decode.encLen_extrinsic`). -/
theorem decode_extrinsic_encode_length (p : JAM.Params) (bs : Slice U8) (c : Usize)
    (hp : p.coreCount = c.val) (x : Extrinsic) (hd : decode_extrinsic bs c = ok (some x)) :
    (extrinsic x).encode.length = bs.val.length := by
  have hs := decode_extrinsic_spec p bs c hp
  rw [hd, WP.spec_ok, run_toOption] at hs
  obtain ⟨hs, -⟩ := hs
  split at hs
  · rename_i y q hat
    split at hs
    · rename_i hq
      simp only [Option.map_some, Option.filter_some] at hs
      split at hs
      · simp only [Option.some.injEq] at hs
        have := encLen_extrinsic p (blob bs) 0 y q hat
        rw [hs]; rw [hq, blob_size] at this; omega
      · simp at hs
    · simp at hs
  · simp at hs

/-- **Extrinsic `hfit` from decoding.** For an extrinsic the Rust decoder accepts from at most
`usize::MAX / 9` octets, the extrinsic hash's parts and the encoding together fit in a `usize`: the `hfit`
hypothesis of `Refines.JamBlock.extrinsic_hash_spec`.

Derivation: the parts total at most eight times the encoding (`Spec.Decode.hashParts_length_le`, since
$\mathbf{p}$ and $\mathbf{g}$ replace terms of at least 5 octets by 36-octet ones), and the encoding is
exactly the input (`decode_extrinsic_encode_length`), so parts plus encoding are at most nine times the
input's length. The bound `hcap` is physical: an input of more than `usize::MAX / 9` octets (about
$2^{61}$ on a 64-bit target) cannot be held in memory. -/
theorem decode_extrinsic_hfit (p : JAM.Params) (bs : Slice U8) (c : Usize) (hp : p.coreCount = c.val)
    (hcap : 9 * bs.val.length ≤ Usize.max) (x : Extrinsic) (hd : decode_extrinsic bs c = ok (some x)) :
    ((extrinsic x).hashParts.map List.length).sum + (extrinsic x).encode.length ≤ Usize.max := by
  have h1 := decode_extrinsic_encode_length p bs c hp x hd
  have h2 := hashParts_length_le (extrinsic x)
  omega

end Refines.JamCodec
