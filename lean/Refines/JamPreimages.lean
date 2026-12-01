import Generated.JamPreimages.Funs
import Bridge.JamPreimages
import Bridge.JamCodec
import Bridge.Hash
import Refines.JamAccount
import Refines.JamCollections
import Spec.Preimages

/-! # Preimages (`crates/jam-preimages`): `preimages` refines jam-lean's `JAM.preimages`

The proofs use jam-lean only through `lean/Spec/Preimages.lean` and jam-account's spec layer. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPreimages

open jam_preimages Bridge Bridge.Account Bridge.JamCollections Refines.JamCollections

/-- Aeneas octets as `UInt8`s. -/
def u8l (l : List U8) : List UInt8 := l.map fun b => UInt8.ofNat b.val

theorem u8_ofNat_lt (x y : U8) : UInt8.ofNat x.val < UInt8.ofNat y.val ↔ x.val < y.val := by
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' hx, UInt8.toNat_ofNat_of_lt' hy]

theorem u8_ofNat_inj (x y : U8) : UInt8.ofNat x.val = UInt8.ofNat y.val ↔ x.val = y.val := by
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rwa [UInt8.toNat_ofNat_of_lt' hx, UInt8.toNat_ofNat_of_lt' hy] at this
  · intro h; rw [h]

theorem bytes_lt_loop_spec (a b : Slice U8) (i : Usize) (ha : i.val ≤ a.length) (hb : i.val ≤ b.length) :
    bytes_lt_loop a b i ⦃ r => r = decide (u8l (a.val.drop i.val) < u8l (b.val.drop i.val)) ⦄ := by
  unfold bytes_lt_loop
  simp only
  split
  · rename_i hla
    split
    · rename_i hlb
      have hla' : i.val < a.val.length := by scalar_tac
      have hlb' : i.val < b.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [List.drop_eq_getElem_cons hla', List.drop_eq_getElem_cons hlb', ← hx, ← hy]
      simp only [u8l, List.map_cons]
      split
      · rename_i hxy
        have : UInt8.ofNat x.val < UInt8.ofNat y.val := (u8_ofNat_lt x y).mpr (by scalar_tac)
        simp only [WP.spec_ok]
        exact (decide_eq_true (List.cons_lt_cons_iff.mpr (Or.inl this))).symm
      · rename_i hxy
        split
        · rename_i hgt
          simp only [WP.spec_ok]
          refine (decide_eq_false ?_).symm
          rw [List.cons_lt_cons_iff]
          rintro (h | ⟨h, _⟩)
          · have := (u8_ofNat_lt x y).mp h; scalar_tac
          · have := (u8_ofNat_inj x y).mp h; scalar_tac
        · rename_i hgt
          have heq : x.val = y.val := by scalar_tac
          step as ⟨i5, hi5⟩
          step with bytes_lt_loop_spec a b i5 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
          rw [hr, hi5]
          congr 1
          apply propext
          rw [List.cons_lt_cons_iff, (u8_ofNat_inj x y).mpr heq]
          constructor
          · intro h; exact Or.inr ⟨rfl, h⟩
          · rintro (h | ⟨_, h⟩)
            · have h' : UInt8.ofNat x.val < UInt8.ofNat y.val := by rwa [(u8_ofNat_inj x y).mpr heq]
              exact absurd ((u8_ofNat_lt x y).mp h') (by omega)
            · exact h
    · rename_i hlb
      have hbi : b.val.length = i.val := by scalar_tac
      have hd : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp only [WP.spec_ok, hd, u8l, List.map_nil]
      have : ¬ (a.val.drop i.val).map (fun b => UInt8.ofNat b.val) < [] := List.not_lt_nil _
      simp only [this, decide_false]
      simp only [decide_eq_false_iff_not, not_lt]
      scalar_tac
  · rename_i hla
    have hai : a.val.length = i.val := by scalar_tac
    have hd : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [WP.spec_ok, hd, u8l, List.map_nil]
    by_cases hbi : i.val < b.val.length
    · rw [List.drop_eq_getElem_cons hbi, List.map_cons]
      have : ([] : List UInt8) < UInt8.ofNat (b.val[i.val]).val ::
          (b.val.drop (i.val + 1)).map (fun b => UInt8.ofNat b.val) := List.nil_lt_cons _ _
      simp only [this, decide_true, decide_eq_true_eq]
      scalar_tac
    · have hd' : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd', List.map_nil]
      simp only [List.not_lt_nil, decide_false, decide_eq_false_iff_not, not_lt]
      scalar_tac
termination_by a.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem bytes_lt_spec (a b : Slice U8) :
    bytes_lt a b ⦃ r => r = decide (u8l a.val < u8l b.val) ⦄ := by
  unfold bytes_lt
  simpa using bytes_lt_loop_spec a b 0#usize (by simp) (by simp)

theorem preimage_bytes (p : jam_codec.Preimage) : (preimage p).2 = u8l p.blob.val := by
  simp [preimage, u8l, bytes_def]

@[step] theorem preimage_lt_spec (a b : jam_codec.Preimage) :
    preimage_lt a b ⦃ r => r = JAM.preimageLt (preimage a) (preimage b) ⦄ := by
  unfold preimage_lt
  rw [Spec.Preimages.preimageLt_eq, preimage_bytes, preimage_bytes]
  simp only [preimage]
  split
  · rename_i h
    have : a.requester.val < b.requester.val := by scalar_tac
    simp [this]
  · rename_i h
    split
    · rename_i he
      have he' : a.requester.val = b.requester.val := by rw [he]
      step with bytes_lt_spec (alloc.vec.Vec.deref a.blob) (alloc.vec.Vec.deref b.blob) as ⟨r, hr⟩
      simp only [alloc.vec.Vec.deref] at hr
      simp [hr, he']
    · rename_i he
      have : ¬ a.requester.val < b.requester.val := by scalar_tac
      have he' : a.requester.val ≠ b.requester.val := fun h' => he (UScalar.eq_of_val_eq h')
      simp [this, he']

theorem drop_pred_cons {α : Type} (l : List α) (i : Nat) (h1 : 1 ≤ i) (h2 : i < l.length) :
    l.drop (i - 1) = l[i - 1] :: l[i] :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by omega)]
  have : i - 1 + 1 = i := by omega
  rw [this, List.drop_eq_getElem_cons h2]

theorem ordered_loop_spec (xs : Slice jam_codec.Preimage) (i : Usize) (h1 : 1 ≤ i.val)
    (h2 : i.val ≤ xs.length + 1) :
    ordered_loop xs i ⦃ r => r = JAM.preimagesOrdered ((xs.val.drop (i.val - 1)).map preimage) ⦄ := by
  unfold ordered_loop
  simp only
  split
  · rename_i hlt
    have hlt' : i.val < xs.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    rw [drop_pred_cons _ _ h1 hlt', List.map_cons, List.map_cons,
      Spec.Preimages.preimagesOrdered_cons_cons]
    have hp' : xs.val[i.val - 1] = p := by rw [hp]; congr 1; scalar_tac
    have hq' : xs.val[i.val] = q := by rw [hq]
    rw [hp', hq']
    step as ⟨b, hb⟩
    rw [← hb]
    split
    · rename_i hbt
      step as ⟨i3, hi3⟩
      step with ordered_loop_spec xs i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hbt, Bool.true_and]
      have hi3' : i3.val - 1 = i.val := by scalar_tac
      rw [hi3', List.drop_eq_getElem_cons hlt', hq', List.map_cons]
    · rename_i hbt
      simp only [WP.spec_ok]
      simp at hbt; simp [hbt]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [Spec.Preimages.preimagesOrdered_short]
    rw [List.length_map, List.length_drop]; scalar_tac
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem ordered_spec (xs : Slice jam_codec.Preimage) :
    ordered xs ⦃ r => r = JAM.preimagesOrdered (xs.val.map preimage) ⦄ := by
  unfold ordered
  simpa using ordered_loop_spec xs 1#usize (by simp) (by simp)

theorem cast_usize_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.U64_numBits_eq] <;> rw [UScalarTy.Usize_numBits_eq, h] at this <;> omega

/-- The data lengths of the pairs. -/
def lens (xs : List jam_codec.Preimage) : Nat := (xs.map fun p => p.blob.val.length).sum

theorem data_fits_loop_spec (xs : Slice jam_codec.Preimage) (s : U64) (i : Usize)
    (hs : s.val ≤ 33554432) :
    data_fits_loop xs s i ⦃ r => r = decide (s.val + lens (xs.val.drop i.val) ≤ 33554432) ⦄ := by
  unfold data_fits_loop
  simp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    step as ⟨p, hp⟩
    step as ⟨l, hl⟩
    have hl' : l.val = p.blob.val.length := by
      rw [hl, cast_usize_u64]; simp
    rw [List.drop_eq_getElem_cons hi, ← hp]
    simp only [MAX_DATA]
    step as ⟨i3, hi3⟩
    split
    · rename_i hgt
      simp only [WP.spec_ok, lens, List.map_cons, List.sum_cons]
      refine (decide_eq_false ?_).symm
      scalar_tac
    · rename_i hgt
      step as ⟨s1, hs1⟩
      step as ⟨i4, hi4⟩
      step with data_fits_loop_spec xs s1 i4 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi4, hs1, hl']
      simp only [lens, List.map_cons, List.sum_cons]
      congr 1; apply propext; omega
  · have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, lens, hs]
termination_by xs.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem data_fits_spec (xs : Slice jam_codec.Preimage) :
    data_fits xs ⦃ r => r = decide (((xs.val.map preimage).map (·.2.length)).sum ≤ 33554432) ⦄ := by
  unfold data_fits
  apply WP.spec_mono (data_fits_loop_spec xs 0#u64 0#usize (by simp))
  intro r hr
  rw [hr]
  have : ((xs.val.map preimage).map (·.2.length)).sum = lens xs.val := by
    simp [lens, preimage, bytes_def, Function.comp_def]
  rw [this]; simp

/-- `SortedMap::get` returns one of the map's values. -/
theorem sortedMap_get_mem {K K' V : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]
    (inst : jam_collections.Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (m : jam_collections.SortedMap K V) (k : K) (h : MapInv bk m) :
    jam_collections.SortedMap.get inst m k ⦃ r => ∀ v, r = some v → ∃ e ∈ m.val, e.value = v ⦄ := by
  unfold jam_collections.SortedMap.get
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · simp only [↓reduceIte, *] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    intro v hv
    simp only [Option.some.injEq] at hv
    exact ⟨m.val[i.val], List.getElem_mem _, by rw [← hv, e_post]⟩
  · simp only [WP.spec_ok]
    intro v hv; cases hv

theorem get_account_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (s : U32)
    (hd : AccountsInv d) :
    jam_collections.SortedMap.get jam_collections.U32.Insts.Jam_collectionsKey d s ⦃ r =>
      r.map accountOf = (accountsOf d)[s.val]? ∧ ∀ a, r = some a → AcctInv a ⦄ := by
  apply WP.spec_mono (WP.spec_and (sortedMap_get_spec _ u32Nat accountOf u32_keyRefines d s hd.1)
    (sortedMap_get_mem _ u32Nat u32_keyRefines d s hd.1))
  rintro r ⟨h1, h2⟩
  refine ⟨h1, fun a ha => ?_⟩
  obtain ⟨e, he, rfl⟩ := h2 a ha
  exact hd.2 e he

theorem request_empty_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : jam_account.ServiceAccount) (ha : AcctInv a) (h : Std.Array U8 32#usize) (z : U64) :
    request_empty inst a h z ⦃ b => b = ((accountOf a).requestGet (octets32 h) z.val == some []) ⦄ := by
  unfold request_empty
  step with Refines.JamAccount.request_get_spec inst hH a h z ha as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some t =>
    simp only [alloc.vec.Vec.is_empty, Option.map_some, WP.spec_ok]
    by_cases h0 : t.val = [] <;> simp [slotsOf, h0, alloc.vec.Vec.len]

/-- $Y(\mathbf{d}, s, \mathbf{i})$. -/
@[step] theorem providable_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv d) (s : U32)
    (i : Slice U8) :
    providable inst d s i ⦃ b => b = JAM.providable (accountsOf d) s.val (sbytes i) ⦄ := by
  unfold providable
  rw [Spec.Preimages.providable_eq, Std.ExtTreeMap.get?_eq_getElem?]
  step with get_account_spec d s hd as ⟨o, ho, hinv⟩
  rw [← ho]
  cases o with
  | none => simp
  | some a =>
    simp only [Option.map_some]
    obtain ⟨hh, hhe, hho⟩ := Refines.JamAccount.hash_sbytes hH i
    simp only [hhe, bind_tc_ok, bind_ok]
    step as ⟨i2, hi2⟩
    have hz : i2.val = (sbytes i).length := by rw [hi2, cast_usize_u64]; simp [sbytes]
    step with request_empty_spec inst hH a (hinv a rfl) hh i2 as ⟨b, hb⟩
    rw [hb, hz]
    have : octets32 hh = (JAM.Blake2b.hash256 ⟨(sbytes i).toArray⟩).toList := hho
    rw [this]

theorem all_providable_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv d)
    (xs : Slice jam_codec.Preimage) (i : Usize) :
    all_providable_loop inst d xs i ⦃ b =>
      b = ((xs.val.drop i.val).map preimage).all fun p => JAM.providable (accountsOf d) p.1 p.2 ⦄ := by
  unfold all_providable_loop
  simp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    step as ⟨p, hp⟩
    rw [List.drop_eq_getElem_cons hi, ← hp, List.map_cons, List.all_cons]
    step with providable_spec inst hH d hd p.requester (alloc.vec.Vec.deref p.blob) as ⟨b, hb⟩
    have hpb : (preimage p).2 = sbytes (alloc.vec.Vec.deref p.blob) := by
      simp [preimage, bytes_def, sbytes, alloc.vec.Vec.deref]
    rw [show (preimage p).1 = p.requester.val from rfl, hpb, ← hb]
    split
    · rename_i hbt
      step as ⟨i2, hi2⟩
      step with all_providable_loop_spec inst hH d hd xs i2 as ⟨r, hr⟩
      rw [hr, hi2, hbt, Bool.true_and]
    · rename_i hbt
      simp at hbt; simp [hbt]
  · have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

/-! ## Integration -/

/-- Room in every account for `n` more preimages (and the request entries' map below `usize::MAX`). -/
def Cap (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (n : Nat) : Prop :=
  ∀ e ∈ d.val, e.value.entries.val.length < Usize.max ∧ e.value.preimages.val.length + n ≤ Usize.max

theorem Cap.mono {d : jam_collections.SortedMap U32 jam_account.ServiceAccount} {n m : Nat}
    (h : Cap d n) (hm : m ≤ n) : Cap d m :=
  fun e he => ⟨(h e he).1, by have := (h e he).2; omega⟩

theorem length_eq_size {K K' V V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]
    (bk : K → K') (bv : V → V') (m : jam_collections.SortedMap K V) (h : MapInv bk m) :
    m.val.length = (sortedMap bk bv m).size := by
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList bk bv m h, List.length_map]

/-- The account after integrating: $\mathbf{l}[h, z] = [\tau']$ and $\mathbf{p}[h] = \mathbf{i}$. -/
def integAcc (a : JAM.ServiceAccount) (h : List UInt8) (i : List UInt8) (slot : Nat) : JAM.ServiceAccount :=
  { a.requestSet h i.length [slot] with preimages := a.preimages.insert h i }

theorem clone_blob (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  have := cloneId_vec cloneId_u8 v
  simpa [core.clone.CloneallocvecVec] using this

/-- One step of $I$: `integrate_one` is `Spec.Preimages.integStep`, keeping the invariants. -/
theorem integrate_one_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv d) (n : Nat)
    (hc : Cap d (n + 1)) (slot : U32) (p : jam_codec.Preimage) :
    integrate_one inst d slot p ⦃ d' => AccountsInv d' ∧ Cap d' n ∧
      accountsOf d' = Spec.Preimages.integStep slot.val (accountsOf d) (preimage p) ⦄ := by
  unfold integrate_one
  obtain ⟨hh, hhe, hho⟩ := Refines.JamAccount.hash_sbytes hH (alloc.vec.Vec.deref p.blob)
  have hpb : (preimage p).2 = sbytes (alloc.vec.Vec.deref p.blob) := by
    simp [preimage, bytes_def, sbytes, alloc.vec.Vec.deref]
  have hhash : octets32 hh = (JAM.Blake2b.hash256 ⟨(preimage p).2.toArray⟩).toList := by
    rw [hpb]; exact hho
  simp only [hhe, bind_tc_ok, bind_ok]
  step as ⟨z, hz⟩
  have hzv : z.val = (preimage p).2.length := by
    rw [hz, cast_usize_u64, hpb]; simp [sbytes, alloc.vec.Vec.deref]
  step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines d p.requester hd.1 as
    ⟨o, back, h1, h2, h3, h4⟩
  unfold Spec.Preimages.integStep
  simp only
  rw [show (preimage p).1 = p.requester.val from rfl, Std.ExtTreeMap.get?_eq_getElem?]
  change o.map accountOf = (accountsOf d)[p.requester.val]? at h1
  rw [← h1, ← hhash]
  cases o with
  | none =>
    simp only [Option.map_none, WP.spec_ok]
    rw [h4 rfl none]
    exact ⟨hd, hc.mono (by omega), rfl⟩
  | some a =>
    simp only [Option.map_some]
    obtain ⟨ea, hea, hav⟩ := h2 a rfl
    have hinv : AcctInv a := by rw [← hav]; exact hd.2 ea hea
    have hca := hc ea hea
    rw [hav] at hca
    step with request_empty_spec inst hH a hinv hh z as ⟨b, hb⟩
    rw [hzv] at hb
    rw [← hb]
    split
    · rename_i hbt
      -- the request is `[]`: z is below the request-length bound, and the key is present
      have hreq : (accountOf a).requestGet (octets32 hh) (preimage p).2.length = some [] := by
        rw [hbt] at hb; simpa using hb.symm
      have hzb : (preimage p).2.length < 2 ^ 32 - 2 := by
        by_contra hc'
        rw [Spec.Account.requestGet_eq, if_neg hc'] at hreq; cases hreq
      try simp only [hbt, ↓reduceIte]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = (preimage p).2.length := by
        rw [hi1]; simp [UScalar.cast_val_eq]; omega
      step as ⟨s1, hs1⟩
      have hs1l : s1.val.length = 1 := by rw [hs1]; simp [Array.to_slice, Std.Array.make]
      have hs1v : slotsOf s1.val = [slot.val] := by rw [hs1]; simp [Array.to_slice, Std.Array.make, slotsOf]
      step with Refines.JamAccount.request_set_spec inst hH a hh i1 s1 hinv hca.1 (by rw [hs1l]; scalar_tac) as
        ⟨fl, a1, hr⟩
      have hset : (accountOf a).requestSet (octets32 hh) i1.val (slotsOf s1.val) =
          (accountOf a).requestSet (octets32 hh) (preimage p).2.length [slot.val] := by
        rw [hi1v, hs1v]
      rcases hr with ⟨_, ha1, hinv1⟩ | ⟨_, ha1, hfail⟩
      swap
      · exfalso
        rw [hset, Spec.Account.requestSet_eq, hreq] at hfail
        simp only [Option.isSome_some, ↓reduceIte] at hfail
        rcases hfail with h | h
        · have : (accountOf a).items < 2 ^ 32 := by simp only [accountOf]; scalar_tac
          omega
        · have : (accountOf a).octets < 2 ^ 64 := by simp only [accountOf]; scalar_tac
          omega
      rw [hset] at ha1
      rw [clone_blob]
      simp only [bind_tc_ok, bind_ok]
      have hpre1 : (accountOf a1).preimages = (accountOf a).preimages := by
        rw [ha1, Spec.Account.requestSet_eq]
      have hlen1 : a1.preimages.val.length = a.preimages.val.length := by
        rw [length_eq_size octets32 bytes _ hinv1.2, length_eq_size octets32 bytes _ hinv.2]
        exact congrArg Std.ExtTreeMap.size hpre1
      step with sortedMap_insert_spec _ octets32 bytes octets32_keyRefines a1.preimages hh p.blob hinv1.2
        (by omega) as ⟨sm, hsm1, hsm2⟩
      have hb1 := (h3 { a1 with preimages := sm } rfl).1
      have hb2 := (h3 { a1 with preimages := sm } rfl).2.1
      have hb3 := (h3 { a1 with preimages := sm } rfl).2.2
      have hacc : accountOf { a1 with preimages := sm } =
          { (accountOf a).requestSet (octets32 hh) (preimage p).2.length [slot.val] with
            preimages := (accountOf a).preimages.insert (octets32 hh) (preimage p).2 } := by
        have : accountOf { a1 with preimages := sm } =
            { accountOf a1 with preimages := sortedMap octets32 bytes sm } := rfl
        rw [this, hsm1, ← ha1]
        have hpre1' : sortedMap octets32 bytes a1.preimages = (accountOf a).preimages := hpre1
        rw [hpre1']; rfl
      try simp only [WP.spec_ok]
      refine ⟨⟨hb2, fun e he => ?_⟩, fun e he => ?_, ?_⟩
      · rcases hb3 e he with he' | he'
        · exact hd.2 e he'
        · rw [he']; exact ⟨hinv1.1, hsm2⟩
      · rcases hb3 e he with he' | he'
        · exact ⟨(hc e he').1, by have := (hc e he').2; omega⟩
        · rw [he']
          refine ⟨?_, ?_⟩
          · -- the request key was present, so the entries keep their length
            have hent1 : (accountOf a1).entries = (accountOf a).entries.insert
                (JAM.ServiceAccount.requestKey (octets32 hh) (preimage p).2.length)
                (JAM.ServiceAccount.encodeSlots [slot.val]) := by
              rw [ha1, Spec.Account.requestSet_eq]
            have hmem : (accountOf a).entries.contains
                (JAM.ServiceAccount.requestKey (octets32 hh) (preimage p).2.length) = true := by
              have hreq' := hreq
              rw [Spec.Account.requestGet_eq, if_pos hzb, Std.ExtTreeMap.get?_eq_getElem?] at hreq'
              rw [Std.ExtTreeMap.contains_eq_isSome_getElem?]
              cases hg : (accountOf a).entries[(JAM.ServiceAccount.requestKey (octets32 hh)
                  (preimage p).2.length)]? with
              | none => rw [hg] at hreq'; cases hreq'
              | some v => rfl
            have : a1.entries.val.length = a.entries.val.length := by
              rw [length_eq_size key27 bytes _ hinv1.1, length_eq_size key27 bytes _ hinv.1]
              have e1 : sortedMap key27 bytes a1.entries = (accountOf a1).entries := rfl
              have e2 : sortedMap key27 bytes a.entries = (accountOf a).entries := rfl
              rw [e1, e2, hent1, Std.ExtTreeMap.size_insert, if_pos hmem]
            simp only; rw [this]; exact hca.1
          · simp only
            have : sm.val.length ≤ a1.preimages.val.length + 1 := by
              rw [length_eq_size octets32 bytes _ hsm2, length_eq_size octets32 bytes _ hinv1.2, hsm1]
              exact Std.ExtTreeMap.size_insert_le
            omega
      · show sortedMap u32Nat accountOf _ = _
        rw [hb1, hacc]
        simp only [hreq, beq_self_eq_true, ↓reduceIte]
        rfl
    · rename_i hbt
      simp only [WP.spec_ok]
      have hb1 := (h3 a rfl).1
      have hb2 := (h3 a rfl).2.1
      have hb3 := (h3 a rfl).2.2
      refine ⟨⟨hb2, fun e he => ?_⟩, fun e he => ?_, ?_⟩
      · rcases hb3 e he with he' | he'
        · exact hd.2 e he'
        · rw [he']; exact hinv
      · rcases hb3 e he with he' | he'
        · exact ⟨(hc e he').1, by have := (hc e he').2; omega⟩
        · rw [he']; exact ⟨hca.1, by omega⟩
      · show sortedMap u32Nat accountOf _ = sortedMap u32Nat accountOf d
        rw [hb1]
        apply Std.ExtTreeMap.ext_getElem?
        intro k
        rw [Std.ExtTreeMap.getElem?_insert]
        split
        · rename_i hk
          have hk' : p.requester.val = k := Std.LawfulEqCmp.eq_of_compare hk
          subst hk'
          exact h1
        · rfl

theorem preimages_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (xs : Slice jam_codec.Preimage) (slot : U32)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (i : Usize) (hd : AccountsInv d)
    (hc : Cap d (xs.length - i.val)) :
    preimages_loop inst xs slot d i ⦃ d' => AccountsInv d' ∧
      accountsOf d' = ((xs.val.drop i.val).map preimage).foldl (Spec.Preimages.integStep slot.val)
        (accountsOf d) ⦄ := by
  unfold preimages_loop
  simp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    step as ⟨p, hp⟩
    have hn : xs.length - i.val = (xs.length - (i.val + 1)) + 1 := by scalar_tac
    rw [hn] at hc
    step with integrate_one_spec inst hH d hd _ hc slot p as ⟨d1, h1, h2, h3⟩
    step as ⟨i2, hi2⟩
    step with preimages_loop_spec inst hH xs slot d1 i2 h1 (by rw [hi2]; exact h2) as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2, hi2, h3, List.drop_eq_getElem_cons hi, ← hp, List.map_cons, List.foldl_cons]
  · have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, hd]
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

/-- **The preimage transition** (jam-lean `JAM.preimages`, GP v0.8.1 §12.4): the Rust `preimages`
    returns, without panicking, jam-lean's result on the bridged inputs (the same error, in
    jam-lean's check order, or the same accounts), and keeps the accounts' invariant. -/
theorem preimages_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (prior post : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hprior : AccountsInv prior) (hpost : AccountsInv post) (hcap : Cap post 256)
    (xs : Slice jam_codec.Preimage) (slot : U32) :
    jam_preimages.preimages inst prior post xs slot ⦃ r =>
      preimagesResult r = JAM.preimages (accountsOf prior) (accountsOf post) (xs.val.map preimage) slot.val ∧
      ∀ d, r = .Ok d → AccountsInv d ⦄ := by
  unfold jam_preimages.preimages
  rw [Spec.Preimages.preimages_eq]
  simp only [List.length_map, MAX_PREIMAGES]
  split
  · rename_i h
    have : xs.val.length > 256 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, fun d hd => by cases hd⟩
  rename_i h
  have h' : ¬ xs.val.length > 256 := by scalar_tac
  simp only [h', ↓reduceIte]
  step with data_fits_spec xs as ⟨b, hb⟩
  by_cases hdat : ((xs.val.map preimage).map (·.2.length)).sum > 33554432
  · have : b = false := by rw [hb]; exact decide_eq_false (by omega)
    simp only [this, hdat, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, fun d hd => by cases hd⟩
  have hbt : b = true := by rw [hb]; exact decide_eq_true (by omega)
  simp only [hbt, hdat, ↓reduceIte]
  step with ordered_spec xs as ⟨b1, hb1⟩
  rw [← hb1]
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, fun d hd => by cases hd⟩
  simp only [↓reduceIte, Bool.true_eq_false]
  step with all_providable_loop_spec inst hH prior hprior xs 0#usize as ⟨b2, hb2⟩
  simp only [List.drop_zero] at hb2
  rw [← hb2]
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, fun d hd => by cases hd⟩
  simp only [↓reduceIte, Bool.true_eq_false]
  step with preimages_loop_spec inst hH xs slot post 0#usize hpost (hcap.mono (by scalar_tac)) as
    ⟨d, hd1, hd2⟩
  simp only [List.drop_zero] at hd2
  refine ⟨by simp only [preimagesResult]; rw [hd2], fun d' hd' => ?_⟩
  cases hd'; exact hd1

/-- **The hypotheses are satisfiable**: at jam-lean's Blake2b (`Bridge.model`), for any accounts built
    through the API. -/
theorem preimages_model (prior post : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hprior : AccountsInv prior) (hpost : AccountsInv post) (hcap : Cap post 256)
    (xs : Slice jam_codec.Preimage) (slot : U32) :
    jam_preimages.preimages Refines.JamAccount.modelHasher prior post xs slot ⦃ r =>
      preimagesResult r = JAM.preimages (accountsOf prior) (accountsOf post) (xs.val.map preimage) slot.val ∧
      ∀ d, r = .Ok d → AccountsInv d ⦄ :=
  preimages_spec _ Bridge.hashRefines_model prior post hprior hpost hcap xs slot

/-- The value hypotheses are satisfiable: the empty accounts dictionary. -/
theorem empty_inv : AccountsInv (alloc.vec.Vec.new _) ∧ Cap (alloc.vec.Vec.new _) 256 := by
  refine ⟨⟨by simp [MapInv, Spec.Collections.Asc], fun e he => by simp at he⟩, fun e he => by simp at he⟩

end Refines.JamPreimages
