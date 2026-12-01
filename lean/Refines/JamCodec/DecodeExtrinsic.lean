import Refines.JamCodec.Decode
import Spec.DecodeExtrinsic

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

end Refines.JamCodec
