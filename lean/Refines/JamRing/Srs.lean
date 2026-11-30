import Refines.JamRing.Ntt
import Refines.JamBls12381.Codec

/-! # The SRS parser (`crates/jam-ring/src/srs.rs`) against jam-lean's `Ring.Srs.parse`

`SrsRepr S s`: the Rust SRS represents jam-lean's: the G1 points entry by entry (`AffRepr`), the G2
encodings octet for octet (`Bridge.byteArr`), and no selector cache. `srs_parse_spec`: the Rust
parser returns `some S` with `SrsRepr S s` exactly when jam-lean's returns `.ok s`, and `none`
exactly when it throws. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Refines.JamBls12381 Spec.Ring Bridge

/-- The Rust SRS represents jam-lean's (a relation built from `AffRepr` and `Bridge.byteArr`). -/
def SrsRepr (S : srs.Srs) (s : JamCrypto.Ring.Srs) : Prop :=
  List.Forall₂ AffRepr S.g1.val s.g1.toList ∧ s.g2Raw.toList = S.g2.val.map (fun e => byteArr e.val) ∧
    s.selectors = []

/-- Little-endian value of `n` octets of a `ByteArray` from `off`, as `u64At` reads them. -/
theorem le_fold (bs : Slice U8) (off n : Nat) (h : off + n ≤ bs.length) :
    (List.range' 0 n).foldl (fun v i => v + ((byteArr bs.val).get! (off + i)).toNat * 256 ^ i) 0 =
      leU8 ((bs.val.drop off).take n) := by
  induction n with
  | zero => simp [leU8]
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by simp [Slice.length] at h; omega)]
    simp only [Option.toList_some]
    rw [leU8_append, byteArr_get _ _ (by simp [Slice.length] at h; omega)]
    have hl : ((bs.val.drop off).take n).length = n := by simp [Slice.length] at h ⊢; omega
    rw [hl, UInt8.toNat_ofNat_of_lt' (show (bs.val[off + n]).val < 256 by scalar_tac)]
    simp [leU8]; ring

theorem beU8_lt (l : List U8) : beU8 l < 256 ^ l.length := by
  induction l with
  | nil => simp [beU8]
  | cons x l ih =>
    rw [beU8_cons, List.length_cons, pow_succ]
    have : x.val < 256 := by scalar_tac
    have : x.val * 256 ^ l.length + beU8 l < (x.val + 1) * 256 ^ l.length := by rw [Nat.add_mul]; omega
    calc x.val * 256 ^ l.length + beU8 l < (x.val + 1) * 256 ^ l.length := this
      _ ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = 256 ^ l.length * 256 := by ring

theorem beU8_take_succ (L : List U8) (i : Nat) (h : i < L.length) :
    beU8 (L.take (i + 1)) = beU8 (L.take i) * 256 + (L[i]).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, beU8_append]; simp [beU8]

theorem u64_loop_spec (bs : Slice U8) (off : Usize) (v : U64) (i : Usize) (hi : i.val ≤ 8)
    (hb : off.val + 8 ≤ bs.length)
    (hv : v.val = beU8 (((bs.val.drop off.val).take 8).reverse.take i.val)) :
    srs.u64_le_loop bs off v i ⦃ r => r.val = leU8 ((bs.val.drop off.val).take 8) ⦄ := by
  unfold srs.u64_le_loop
  have hl8 : ((bs.val.drop off.val).take 8).length = 8 := by simp [Slice.length] at hb ⊢; omega
  split
  · have hi8 : i.val < 8 := by scalar_tac
    have hvb : v.val < 256 ^ i.val := by
      rw [hv]
      have := beU8_lt (((bs.val.drop off.val).take 8).reverse.take i.val)
      simpa [hl8, show i.val ≤ 8 by omega] using this
    have hp : (256 : Nat) ^ i.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi3b : i3.val < bs.length := by rw [hi3, hi2]; omega
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = i4.val := by
      rw [hi5, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have : i4.val < 256 := by scalar_tac
      simp [UScalarTy.numBits]; omega
    step as ⟨v1, hv1⟩
    step as ⟨i6, hi6⟩
    apply u64_loop_spec bs off v1 i6 (by scalar_tac) hb
    have hLl : ((bs.val.drop off.val).take 8).reverse.length = 8 := by simp [hl8]
    rw [hv1, hi1, hi5v, hi6, hv, beU8_take_succ _ i.val (by rw [hLl]; omega), hi4]
    congr 1
    simp only [List.getElem_reverse, List.getElem_take, List.getElem_drop, hl8]
    congr 2
    rw [hi3, hi2]; omega
  · simp only [WP.spec_ok]
    have : i.val = 8 := by scalar_tac
    rw [hv, this, List.take_of_length_le (by simp [hl8]), beU8_reverse]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

theorem u64_le_spec (bs : Slice U8) (off : Usize) (hb : off.val + 8 ≤ bs.length) :
    srs.u64_le bs off ⦃ r => r.val = u64At (byteArr bs.val) off.val ⦄ := by
  unfold srs.u64_le
  rw [u64At_eq, le_fold bs off.val 8 hb]
  exact u64_loop_spec bs off 0#u64 0#usize (by simp) hb (by simp [beU8])

theorem decodeAll_succ (B : ByteArray) (i : Nat) :
    decodeAll B (i + 1) = (decodeAll B i).bind fun g => (JamCrypto.G1.decodeUncompressed B (8 + 96 * i)).map g.push := by
  unfold decodeAll
  rw [List.range'_1_concat, List.foldlM_append]
  simp only [Nat.zero_add, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.bind_eq_bind]

theorem decodeAll_none (B : ByteArray) (i j : Nat) (h : decodeAll B i = none) (hij : i ≤ j) : decodeAll B j = none := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact h
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h1 | h1
    · rw [← h1]; exact h
    · rw [decodeAll_succ, ih (by omega)]; rfl

theorem decodeAll_size (B : ByteArray) (i : Nat) (A : Array JamCrypto.G1.Aff) (h : decodeAll B i = some A) :
    A.size = i := by
  induction i generalizing A with
  | zero =>
    have : decodeAll B 0 = some #[] := rfl
    rw [this] at h; cases h; rfl
  | succ i ih =>
    rw [decodeAll_succ] at h
    cases h1 : decodeAll B i with
    | none => rw [h1] at h; simp at h
    | some g =>
      rw [h1] at h
      cases h2 : JamCrypto.G1.decodeUncompressed B (8 + 96 * i) with
      | none => simp [h2] at h
      | some p => simp [h2] at h; rw [← h]; simp [ih g h1]

theorem vrel_forall₂ {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : Array β} (h : VRel R l v) :
    List.Forall₂ R l v.toList := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 i h1
  rw [getElem!_pos v i (by rw [← h.1]; exact h1)] at this
  simpa using this

theorem g1_loop_spec (bs : Slice U8) (cnt : Usize) (hcnt : 8 + 96 * cnt.val ≤ bs.length)
    (pts : alloc.vec.Vec jam_bls12381.g1.Aff) (ok1 : Bool) (i : Usize) (hi : i.val ≤ cnt.val)
    (hst : if ok1 then ∃ A, decodeAll (byteArr bs.val) i.val = some A ∧ VRel AffRepr pts.val A
           else decodeAll (byteArr bs.val) i.val = none) :
    srs.parse_loop0 bs cnt pts ok1 i ⦃ r =>
      if r.2 then ∃ A, decodeAll (byteArr bs.val) cnt.val = some A ∧ VRel AffRepr r.1.val A
      else decodeAll (byteArr bs.val) cnt.val = none ⦄ := by
  unfold srs.parse_loop0
  split
  · have hic : i.val < cnt.val := by scalar_tac
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] at hst ⊢
      exact decodeAll_none _ _ _ hst (by omega)
    | true =>
      simp only [↓reduceIte] at hst ⊢
      obtain ⟨A, hA, hpA⟩ := hst
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with decode_uncompressed_spec bs i2 as ⟨o, ho⟩
      have hd := decodeAll_succ (byteArr bs.val) i.val
      rw [hA] at hd
      simp only [Option.bind_some] at hd
      rw [show 8 + 96 * i.val = i2.val by rw [hi2, hi1]] at hd
      generalize JamCrypto.G1.decodeUncompressed (byteArr bs.val) i2.val = D at ho hd
      cases o with
      | none =>
        cases D with
        | some _ => simp [OptAff] at ho
        | none =>
          simp only [Std.bind_ok]
          step as ⟨i3, hi3⟩
          apply g1_loop_spec bs cnt hcnt pts false i3 (by scalar_tac)
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hi3, hd]; rfl
      | some P =>
        cases D with
        | none => simp [OptAff] at ho
        | some p =>
          simp only [OptAff] at ho
          have hpl : pts.length < Usize.max := by
            simp only [alloc.vec.Vec.length]; rw [hpA.1, decodeAll_size _ _ _ hA]; scalar_tac
          step with alloc.vec.Vec.push_spec pts P hpl as ⟨pts2, hpts2⟩
          step as ⟨i3, hi3⟩
          apply g1_loop_spec bs cnt hcnt pts2 true i3 (by scalar_tac)
          simp only [↓reduceIte]
          refine ⟨A.push p, by rw [hi3, hd]; rfl, ?_⟩
          rw [hpts2]; exact vrel_push hpA ho
  · simp only [WP.spec_ok]
    have : i.val = cnt.val := by scalar_tac
    rw [this] at hst; exact hst
termination_by cnt.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem byteArr_extract (l : List U8) (o n : Nat) :
    byteArr ((l.drop o).take n) = (byteArr l).extract o (o + n) := by
  apply ByteArray.ext
  simp only [byteArr, ByteArray.data_extract]
  apply Array.ext'
  simp [Array.toList_extract, List.extract, List.map_take, List.map_drop]

theorem e_loop_spec (bs : Slice U8) (o : Usize) (e : Std.Array U8 192#usize) (k : Usize) (hk : k.val ≤ 192)
    (hb : o.val + 192 ≤ bs.length) (he : ∀ j < k.val, e.val[j]! = bs.val[o.val + j]!) :
    srs.parse_loop1_loop0 bs o e k ⦃ r => r.val = (bs.val.drop o.val).take 192 ⦄ := by
  unfold srs.parse_loop1_loop0
  split
  · step as ⟨i, hi⟩
    step as ⟨b, hb'⟩
    step as ⟨e1, he1⟩
    step as ⟨k1, hk1⟩
    apply e_loop_spec bs o e1 k1 (by scalar_tac) hb
    intro j hj
    rw [he1, Std.Array.set_val_eq]
    by_cases hjk : j = k.val
    · subst hjk
      have : k.val < 192 := by scalar_tac
      have h2 : o.val + k.val < bs.val.length := by simp [Slice.length] at hb ⊢; omega
      simp [hb', hi, this]
      rw [List.getElem?_eq_getElem h2]; rfl
    · have := he j (by scalar_tac)
      simpa [List.getElem?_set, Ne.symm hjk] using this
  · simp only [WP.spec_ok]
    apply List.ext_getElem (by simp [Slice.length] at hb ⊢; omega)
    intro j h1 h2
    have := he j (by simp at h1; scalar_tac)
    rw [getElem!_pos e.val j h1, getElem!_pos bs.val _ (by simp at h2 ⊢; omega)] at this
    rw [this, List.getElem_take, List.getElem_drop]
termination_by 192 - k.val
decreasing_by scalar_decr_tac

theorem g2_loop_spec (bs : Slice U8) (off2 : Usize) (n2 : U64)
    (hfit : off2.val + 8 + 192 * n2.val ≤ bs.length) (g2 : alloc.vec.Vec (Std.Array U8 192#usize)) (j : Usize)
    (hj : j.val ≤ n2.val)
    (hg : g2.val.map (fun e => byteArr e.val) =
      ((List.range' 0 j.val).foldl (fun g i => g.push ((byteArr bs.val).extract (off2.val + 8 + 192 * i)
        (off2.val + 8 + 192 * i + 192))) #[]).toList) :
    srs.parse_loop1 bs off2 n2 g2 j ⦃ r => r.val.map (fun e => byteArr e.val) =
      (g2Blocks (byteArr bs.val) (off2.val + 8) n2.val).toList ⦄ := by
  unfold srs.parse_loop1
  have hm := umax
  have hn2 : n2.val ≤ bs.length := by omega
  have hbl : bs.length ≤ Usize.max := by scalar_tac
  step as ⟨i, hi⟩
  have hiv : i.val = n2.val := by
    rw [hi, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
    omega
  split
  · have hjn : j.val < n2.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨o, ho⟩
    step with e_loop_spec bs o (Std.Array.repeat 192#usize 0#u8) 0#usize (by simp)
      (by rw [ho, hi1, hi2]; have : 192 * (j.val + 1) ≤ 192 * n2.val := by omega
          rw [Nat.mul_add] at this; omega) (fun j hj => absurd hj (by simp)) as ⟨e1, he1⟩
    have hgl : g2.length < Usize.max := by
      simp only [alloc.vec.Vec.length]
      have := congrArg List.length hg
      simp only [List.length_map, Array.length_toList] at this
      have hsz : ∀ (m : Nat), ((List.range' 0 m).foldl (fun g i => g.push ((byteArr bs.val).extract
          (off2.val + 8 + 192 * i) (off2.val + 8 + 192 * i + 192))) (#[] : Array ByteArray)).size = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [List.range'_1_concat, List.foldl_append]; simp [ih]
      rw [hsz] at this; omega
    step with alloc.vec.Vec.push_spec g2 e1 hgl as ⟨g21, hg21⟩
    step as ⟨j1, hj1⟩
    apply g2_loop_spec bs off2 n2 hfit g21 j1 (by scalar_tac)
    rw [hg21, hj1, List.range'_1_concat, List.foldl_append, List.map_append, hg]
    simp only [List.map_cons, List.map_nil, Nat.zero_add, List.foldl_cons, List.foldl_nil, Array.toList_push]
    congr 2
    rw [he1, byteArr_extract, ho, hi2, hi1]
  · simp only [WP.spec_ok]
    have : j.val = n2.val := by scalar_tac
    rw [hg, this]; rfl
termination_by n2.val - j.val
decreasing_by scalar_decr_tac

theorem usize_lt (x : Nat) (h : x ≤ Usize.max) : x < 2 ^ UScalarTy.Usize.numBits := by
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  omega

/-- Rust and jam-lean optional SRS agree. -/
def OptSrs : Option srs.Srs → Option JamCrypto.Ring.Srs → Prop
  | some S, some s => SrsRepr S s
  | none, none => True
  | _, _ => False

theorem parse_opt_spec (bs : Slice U8) :
    srs.parse bs ⦃ r => OptSrs r (parseOpt (byteArr bs.val) 6145) ⦄ := by
  unfold srs.parse parseOpt
  have hB : (byteArr bs.val).size = bs.length := byteArr_size _
  have hbl : bs.length ≤ Usize.max := by scalar_tac
  have hsl : (Slice.len bs).val = bs.length := by simp
  have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  rw [hB]
  by_cases h8 : bs.length < 8
  · have : Slice.len bs < 8#usize := by scalar_tac
    simp only [this, h8, ↓reduceIte, WP.spec_ok, OptSrs]
  · have : ¬ Slice.len bs < 8#usize := by scalar_tac
    simp only [this, h8, ↓reduceIte]
    step with u64_le_spec bs 0#usize (by rw [show (0#usize : Usize).val = 0 from rfl]; omega) as ⟨n1, hn1⟩
    rw [← hn1]
    unfold parseTail
    rw [hB]
    by_cases h16' : bs.length < 16
    · have : Slice.len bs < 16#usize := by scalar_tac
      simp only [this, show bs.length < 8 + 96 * n1.val + 8 by omega, ↓reduceIte, WP.spec_ok, OptSrs]
    · have : ¬ Slice.len bs < 16#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      have h16 : 16 ≤ bs.length := by omega
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (bs.length - 16) / 96 := by
        rw [hi2, UScalar.cast_val_eq, hi1, hi]; apply Nat.mod_eq_of_lt
        simp only [UScalarTy.numBits]; have := Nat.div_le_self (bs.length - 16) 96; omega
      by_cases hgt : n1 > i2
      · have : bs.length < 8 + 96 * n1.val + 8 := by
          have : n1.val > (bs.length - 16) / 96 := by rw [← hi2v]; exact hgt
          omega
        simp only [hgt, this, ↓reduceIte, WP.spec_ok, OptSrs]
      · simp only [hgt, ↓reduceIte]
        have hn1le : n1.val ≤ (bs.length - 16) / 96 := by
          have : ¬ n1.val > i2.val := hgt; rw [hi2v] at this; omega
        have hfit1 : 8 + 96 * n1.val + 8 ≤ bs.length := by omega
        simp only [show ¬ bs.length < 8 + 96 * n1.val + 8 by omega, ↓reduceIte]
        step as ⟨i3, hi3⟩
        have hi3v : i3.val = n1.val := by
          rw [hi3, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; apply usize_lt; omega
        step as ⟨i4, hi4⟩
        step as ⟨off2, hoff2⟩
        have hoff : off2.val = 8 + 96 * n1.val := by rw [hoff2, hi4, hi3v]
        have hcnt : (if n1 < srs.MAX_G1 then ok (UScalar.cast .Usize n1) else ok (UScalar.cast .Usize srs.MAX_G1))
            ⦃ c => c.val = min n1.val 6145 ⦄ := by
          have hmx : srs.MAX_G1.val = 6145 := by unfold srs.MAX_G1; rfl
          split
          · rename_i h; have : n1.val < 6145 := by rw [← hmx]; exact h
            simp only [WP.spec_ok, UScalar.cast_val_eq]
            rw [Nat.mod_eq_of_lt (usize_lt _ (by omega))]; omega
          · rename_i h; have : ¬ n1.val < 6145 := by rw [← hmx]; exact h
            simp only [WP.spec_ok, UScalar.cast_val_eq, hmx]
            rw [Nat.mod_eq_of_lt (usize_lt _ (by omega))]; omega
        step with hcnt as ⟨cnt, hcntv⟩
        step with g1_loop_spec bs cnt (by rw [hcntv]; omega) (alloc.vec.Vec.new jam_bls12381.g1.Aff) true 0#usize
          (by simp) (by simp only [↓reduceIte]; exact ⟨#[], rfl, by simpa using vrel_nil AffRepr⟩) as ⟨pts, ok1, hpo⟩
        rw [hcntv] at hpo
        cases ok1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hpo ⊢
          generalize hD : decodeAll (byteArr bs.val) (min n1.val 6145) = D at hpo ⊢
          subst hpo
          simp only [Option.bind_none, WP.spec_ok, OptSrs]
        | true =>
          simp only [↓reduceIte] at hpo ⊢
          obtain ⟨A, hA, hpA⟩ := hpo
          generalize hD : decodeAll (byteArr bs.val) (min n1.val 6145) = D at hA ⊢
          subst hA
          rw [Option.bind_some]
          unfold parseG2
          rw [hB]
          step with u64_le_spec bs off2 (by omega) as ⟨n2, hn2⟩
          rw [hoff] at hn2
          rw [← hn2]
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6⟩
          step as ⟨i7, hi7⟩
          step as ⟨i8, hi8⟩
          have hi8v : i8.val = (bs.length - (8 + 96 * n1.val) - 8) / 192 := by
            rw [hi8, UScalar.cast_val_eq, hi7, hi6, hi5, hoff]; apply Nat.mod_eq_of_lt
            simp only [UScalarTy.numBits]; have := Nat.div_le_self (bs.length - (8 + 96 * n1.val) - 8) 192; omega
          by_cases hgt2 : n2 > i8
          · have : bs.length < 8 + 96 * n1.val + 8 + 192 * n2.val := by
              have : n2.val > (bs.length - (8 + 96 * n1.val) - 8) / 192 := by rw [← hi8v]; exact hgt2
              omega
            simp only [hgt2, this, ↓reduceIte, WP.spec_ok, OptSrs]
          · simp only [hgt2, ↓reduceIte]
            have hn2le : n2.val ≤ (bs.length - (8 + 96 * n1.val) - 8) / 192 := by
              have : ¬ n2.val > i8.val := hgt2; rw [hi8v] at this; omega
            simp only [show ¬ bs.length < 8 + 96 * n1.val + 8 + 192 * n2.val by omega, ↓reduceIte]
            step with g2_loop_spec bs off2 n2 (by rw [hoff]; omega) (alloc.vec.Vec.new (Std.Array U8 192#usize))
              0#usize (by simp) (by simp) as ⟨g2, hg2⟩
            simp only [WP.spec_ok, OptSrs]
            rw [hoff] at hg2
            exact ⟨vrel_forall₂ hpA, hg2.symm, rfl⟩

/-- **The SRS parser**: the Rust parser returns `some S` representing jam-lean's SRS exactly when
    jam-lean's `Ring.Srs.parse` returns `.ok s`, and `none` exactly when it throws. -/
theorem srs_parse_spec (bs : Slice U8) :
    srs.parse bs ⦃ r => match r, JamCrypto.Ring.Srs.parse (byteArr bs.val) with
      | some S, .ok s => SrsRepr S s
      | none, .error _ => True
      | _, _ => False ⦄ := by
  have h := parse_toOption (byteArr bs.val) 6145
  have := parse_opt_spec bs
  rw [← h] at this
  generalize JamCrypto.Ring.Srs.parse (byteArr bs.val) 6145 = E at this
  apply WP.spec_mono this
  intro r hr
  cases E with
  | error e =>
    cases r with
    | none => trivial
    | some S => exact absurd hr (by simp only [Except.toOption, OptSrs]; exact id)
  | ok s =>
    cases r with
    | none => exact absurd hr (by simp only [Except.toOption, OptSrs]; exact id)
    | some S => exact hr

end Refines.JamRing
