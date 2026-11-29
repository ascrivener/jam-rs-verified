import Generated.JamPvm.Funs
import Refines.JamCodec
import Bridge.Bytes
import Bridge.JamPvm.Program
import Spec.JamCodec
import Spec.JamPvm.Operands
import Refines.JamPvm.Operands
import Refines.JamPvm.Decode
import Refines.JamPvm.Terminator
import Spec.JamPvm.Blob
import Bridge.JamPvm.Blob
import Refines.JamPvm.Program

/-! # Program blobs: the Rust deblob refines jam-lean's (GP v0.8.1 §A.1)

The octet decoding is jam-codec's `decode_le` and `decode_nat`, which the extraction imports
(`Generated/JamPvm/FunsExternal.lean`); their theorems are `Refines.JamCodec.decode_le_spec` and
`Refines.JamCodec.decode_nat_spec`, used here as they are. The proofs use jam-lean only through
`Spec/JamCodec.lean` and `Spec/JamPvm/`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvmBlob

open jam_pvm jam_pvm.blob Bridge
open Refines.JamCodec (decode_le_spec decode_nat_spec)

/-! ## The loops of `parse` -/

/-- The jump table: entry `t` is $\mathcal{E}_z^{-1}$ of the `z` octets at `pos + t z`. -/
theorem parse_loop0_spec (p : Slice U8) (z pos jl : Usize) (jt : alloc.vec.Vec U32) (i : Usize)
    (hz : z.val ≤ 4) (hb : pos.val + jl.val * z.val ≤ p.val.length) (hi : i.val ≤ jl.val)
    (hfit : jt.length + (jl.val - i.val) ≤ Usize.max) :
    parse_loop0 p z pos jl jt i ⦃ r => r.val.map (·.val) = jt.val.map (·.val) ++
      (List.range' i.val (jl.val - i.val)).map
        (fun t => PVM.Num.decodeLE (((sbytes p).drop (pos.val + t * z.val)).take z.val)) ⦄ := by
  unfold parse_loop0
  split
  · have hiz : (i.val + 1) * z.val ≤ jl.val * z.val := Nat.mul_le_mul_right _ (by scalar_tac)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with decode_le_spec p i2 z (by omega) (by rw [hi2, hi1]; rw [Nat.add_mul] at hiz; scalar_tac)
      as ⟨i3, hi3⟩
    have hlt : i3.val < 2 ^ 32 := by
      rw [hi3]
      have := Spec.Codec.decodeLE_lt (((sbytes p).drop i2.val).take z.val)
      have hlen : (((sbytes p).drop i2.val).take z.val).length ≤ 4 := by simp; omega
      calc _ < 256 ^ (((sbytes p).drop i2.val).take z.val).length := this
        _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) hlen
        _ = 2 ^ 32 := by norm_num
    step as ⟨i4, i4_post⟩
    step with alloc.vec.Vec.push_spec jt i4 (by scalar_tac) as ⟨jump_table1, jump_table1_post⟩
    step as ⟨i5, i5_post⟩
    step with parse_loop0_spec p z pos jl jump_table1 i5 hz hb (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, jump_table1_post]
    have hrange : List.range' i.val (jl.val - i.val) = i.val :: List.range' i5.val (jl.val - i5.val) := by
      rw [show jl.val - i.val = (jl.val - i5.val) + 1 by scalar_tac, List.range'_succ, i5_post]
    have hcast : i4.val = i3.val := by
      rw [i4_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    simp [hrange, hcast, hi3, hi2, hi1]
  · simp only [WP.spec_ok]
    have : jl.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by jl.val - i.val
decreasing_by scalar_decr_tac

/-- The instruction data: the `c` octets from `pos`. -/
theorem parse_loop1_spec (p : Slice U8) (c pos : Usize) (code : alloc.vec.Vec U8) (i : Usize)
    (hb : pos.val + c.val ≤ p.val.length) (hi : i.val ≤ c.val)
    (hfit : code.length + (c.val - i.val) ≤ Usize.max) :
    parse_loop1 p c pos code i ⦃ r => r.val = code.val ++ ((p.val.drop (pos.val + i.val)).take (c.val - i.val)) ⦄ := by
  unfold parse_loop1
  split
  · step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step with alloc.vec.Vec.push_spec code i2 (by scalar_tac) as ⟨code1, code1_post⟩
    step as ⟨i3, i3_post⟩
    step with parse_loop1_spec p c pos code1 i3 hb (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, code1_post]
    have hlen : pos.val + i.val < p.val.length := by scalar_tac
    rw [show c.val - i.val = (c.val - i3.val) + 1 by scalar_tac, List.drop_eq_getElem_cons hlen,
      List.take_succ_cons, i3_post, show pos.val + (i.val + 1) = pos.val + i.val + 1 by omega]
    simp_all
  · simp only [WP.spec_ok]
    have : c.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by c.val - i.val
decreasing_by scalar_decr_tac

/-- Bit `t` of the octets from `pos`, as the Rust computes it: `(p[pos + t/8] >> (t % 8)) & 1 == 1`. -/
theorem bitAt_drop (p : Slice U8) (pos t : Nat) (h : pos + t / 8 < p.val.length) :
    Spec.Pvm.bitAt ((sbytes p).drop pos) t =
      decide ((p.val[pos + t / 8]'h).val / 2 ^ (t % 8) % 2 = 1) := by
  unfold Spec.Pvm.bitAt
  rw [Spec.Codec.bit_eq]
  have hl : t / 8 < ((sbytes p).drop pos).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hl]
  have hx : (UInt8.ofNat (p.val[pos + t / 8]'h).val).toNat = (p.val[pos + t / 8]'h).val := by
    simp only [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [List.getElem_drop, sbytes, List.getElem_map]
  rw [hx]

theorem bit_u8 (x i5 i6 : U8) (k : Usize)
    (h5 : i5.val = x.val >>> k.val) (h6 : i6.val = (i5 &&& 1#u8).val) :
    decide (i6 = 1#u8) = decide (x.val / 2 ^ k.val % 2 = 1) := by
  have hv : i6.val = x.val / 2 ^ k.val % 2 := by
    rw [h6, UScalar.val_and, h5, Nat.shiftRight_eq_div_pow]; simp [Nat.and_one_is_mod]
  have hiff : i6 = 1#u8 ↔ x.val / 2 ^ k.val % 2 = 1 := by
    constructor
    · intro h; rw [h] at hv; simp at hv; omega
    · intro h; apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
  simp only [hiff]

/-- The bitmask: bits `i, …, c − 1` of the octets from `pos`; it returns the next index, `c`. -/
theorem parse_loop2_spec (p : Slice U8) (c pos : Usize) (mask : alloc.vec.Vec Bool) (i : Usize)
    (hb : pos.val + (c.val + 7) / 8 ≤ p.val.length) (hi : i.val ≤ c.val)
    (hfit : mask.length + (c.val - i.val) ≤ Usize.max) :
    parse_loop2 p c pos mask i ⦃ r => r.2.val = c.val ∧ r.1.val = mask.val ++
      (List.range' i.val (c.val - i.val)).map (Spec.Pvm.bitAt ((sbytes p).drop pos.val)) ⦄ := by
  unfold parse_loop2
  split
  · have hix : pos.val + i.val / 8 < p.val.length := by
      have : i.val / 8 < (c.val + 7) / 8 := by scalar_tac
      omega
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨i4, i4_post⟩
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step with alloc.vec.Vec.push_spec mask (i6 = 1#u8) (by scalar_tac) as ⟨mask1, mask1_post⟩
    step as ⟨i7, i7_post⟩
    step with parse_loop2_spec p c pos mask1 i7 hb (by scalar_tac) (by scalar_tac) as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2, mask1_post]
    have hrange : List.range' i.val (c.val - i.val) = i.val :: List.range' i7.val (c.val - i7.val) := by
      rw [show c.val - i.val = (c.val - i7.val) + 1 by scalar_tac, List.range'_succ, i7_post]
    have hbit : decide (i6 = 1#u8) = Spec.Pvm.bitAt ((sbytes p).drop pos.val) i.val := by
      rw [bitAt_drop p pos.val i.val hix, bit_u8 i3 i5 i6 i4 (by simpa using i5_post) i6_post]
      have hi4 : i4.val = i.val % 8 := by scalar_tac
      have hi3 : i3 = p.val[pos.val + i.val / 8]'hix := by
        rw [i3_post]; congr 1; scalar_tac
      rw [hi4, hi3]
    simp [hrange, hbit]
  · simp only [WP.spec_ok]
    have : c.val - i.val = 0 := by scalar_tac
    refine ⟨by scalar_tac, by simp [this]⟩
termination_by c.val - i.val
decreasing_by scalar_decr_tac

/-- The padding: bits `i, …, 8 rest − 1` must all be zero; then the program is returned. -/
theorem parse_loop3_spec (p : Slice U8) (jt : alloc.vec.Vec U32) (code : alloc.vec.Vec U8)
    (pos rest : Usize) (mask : alloc.vec.Vec Bool) (i : Usize)
    (hb : pos.val + rest.val ≤ p.val.length) (hi : i.val ≤ 8 * rest.val) (h8 : 8 * rest.val ≤ Usize.max) :
    parse_loop3 p jt code pos rest mask i ⦃ r => r =
      if ((List.range' i.val (8 * rest.val - i.val)).map (Spec.Pvm.bitAt ((sbytes p).drop pos.val))).all
          (· == false) then some { code, mask, jump_table := jt } else none ⦄ := by
  unfold parse_loop3
  step as ⟨i1, i1_post⟩
  split
  · have hix : pos.val + i.val / 8 < p.val.length := by
      have : i.val / 8 < rest.val := by scalar_tac
      omega
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨i4, i4_post⟩
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step as ⟨i7, i7_post⟩
    have hrange : List.range' i.val (8 * rest.val - i.val) =
        i.val :: List.range' (i.val + 1) (8 * rest.val - (i.val + 1)) := by
      rw [show 8 * rest.val - i.val = (8 * rest.val - (i.val + 1)) + 1 by scalar_tac, List.range'_succ]
    have hbit : decide (i7 = 1#u8) = Spec.Pvm.bitAt ((sbytes p).drop pos.val) i.val := by
      rw [bitAt_drop p pos.val i.val hix, bit_u8 i4 i6 i7 i5 (by simpa using i6_post) i7_post]
      have hi5 : i5.val = i.val % 8 := by scalar_tac
      have hi4 : i4 = p.val[pos.val + i.val / 8]'hix := by
        rw [i4_post]; congr 1; scalar_tac
      rw [hi5, hi4]
    split
    · rename_i h1
      simp only [WP.spec_ok, hrange, List.map_cons, List.all_cons]
      have : Spec.Pvm.bitAt ((sbytes p).drop pos.val) i.val = true := by rw [← hbit]; simp [h1]
      rw [this]; simp
    · rename_i h1
      step as ⟨i8, i8_post⟩
      step with parse_loop3_spec p jt code pos rest mask i8 hb (by scalar_tac) h8 as ⟨r, hr⟩
      have : Spec.Pvm.bitAt ((sbytes p).drop pos.val) i.val = false := by
        rw [← hbit]; simp [h1]
      rw [hr, hrange, i8_post, List.map_cons, List.all_cons, this]
      simp only [beq_self_eq_true, Bool.true_and]
  · simp only [WP.spec_ok]
    have : 8 * rest.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by 8 * rest.val - i.val
decreasing_by scalar_decr_tac

/-! ## `parse` -/

theorem usize_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]

theorem byteArray_eq (p : Slice U8) : Bridge.Pvm.byteArray p = ⟨(sbytes p).toArray⟩ := rfl
theorem blob_eq (p : Slice U8) : blob p = ⟨(sbytes p).toArray⟩ := rfl

/-- $\text{deblob}$'s decoding (GP v0.8.1 eq. `deblob`): `parse p` is jam-lean's `parse?` of the octets,
    read through `programBufOf`. Every bound and check of the encoding is inside the equality. -/
theorem parse_spec (p : Slice U8) :
    parse p ⦃ r => r.map Bridge.Pvm.programBufOf = PVM.Blob.parse? (Bridge.Pvm.byteArray p) ⦄ := by
  unfold parse
  rw [byteArray_eq, Spec.Pvm.parse?_ofList]
  step with decode_nat_spec p 0#usize as ⟨o, ho⟩
  rw [blob_eq] at ho
  rcases o with _ | ⟨jl, pos⟩
  · simp only [Option.map_none] at ho
    rw [← ho]; simp
  · simp only [Option.map_some] at ho
    rw [← ho]
    have hpos : pos.val ≤ p.val.length := by
      have := Spec.Pvm.decodeNat?_le ho.symm; simpa [sbytes] using this
    have hU := usize_ge
    simp only [MAX_JUMP_TABLE_ENTRIES]
    step as ⟨mj, hmj⟩
    have hmjv : mj.val = 2 ^ 24 := by rw [hmj]; simp [U64.size, U64.numBits]
    by_cases hj : jl > mj
    · simp only [hj, ite_true, WP.spec_ok, Option.map_none]
      rw [if_pos (show jl.val > 2 ^ 24 by scalar_tac)]
    · simp only [hj, ite_false]
      rw [if_neg (show ¬ jl.val > 2 ^ 24 by scalar_tac)]
      by_cases hge : pos ≥ Slice.len p
      · simp only [hge, ite_true, WP.spec_ok, Option.map_none]
        rw [show (sbytes p)[pos.val]? = none from List.getElem?_eq_none (by simp; scalar_tac)]
      · simp only [hge, ite_false]
        step as ⟨b, hb⟩
        have hpl : pos.val < p.val.length := by scalar_tac
        rw [show (sbytes p)[pos.val]? = some (UInt8.ofNat b.val) by
          simp [sbytes, List.getElem?_eq_getElem hpl, hb]]
        simp only []
        step as ⟨z, hz⟩
        have hzv : z.val = b.val := by
          rw [hz, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
            have := b.hBounds; rcases Usize.bounds_eq with h | h <;> simp_all [UScalarTy.numBits] <;> scalar_tac)
        have hzb : (UInt8.ofNat b.val).toNat = b.val := by
          simp only [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
        rw [hzb]
        by_cases hz4 : z > 4#usize
        · simp only [hz4, ite_true, WP.spec_ok, Option.map_none]
          rw [if_pos (show b.val > 4 by scalar_tac)]
        · simp only [hz4, ite_false]
          rw [if_neg (show ¬ b.val > 4 by scalar_tac)]
          step as ⟨pos1, hpos1⟩
          step with decode_nat_spec p pos1 as ⟨o1, ho1⟩
          rw [blob_eq, hpos1] at ho1
          rcases o1 with _ | ⟨cl, pos2⟩
          · simp only [Option.map_none] at ho1
            rw [← ho1]; simp
          · simp only [Option.map_some] at ho1
            rw [← ho1]
            have hpos2 : pos2.val ≤ p.val.length := by
              have := Spec.Pvm.decodeNat?_le ho1.symm; simpa [sbytes] using this
            simp only [MAX_CODE_SIZE]
            step as ⟨mc, hmc⟩
            have hmcv : mc.val = 2 ^ 25 := by rw [hmc]; simp [U64.size, U64.numBits]
            by_cases hc : cl > mc
            · simp only [hc, ite_true, WP.spec_ok, Option.map_none]
              rw [if_pos (show cl.val > 2 ^ 25 by scalar_tac)]
            · simp only [hc, ite_false]
              rw [if_neg (show ¬ cl.val > 2 ^ 25 by scalar_tac)]
              have hcast : ∀ x : U64, x.val ≤ 2 ^ 25 → (UScalar.cast .Usize x).val = x.val := by
                intro x hx; rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
                have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
                  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
                omega
              step as ⟨jl1, hjl1⟩
              step as ⟨cl1, hcl1⟩
              have hjl1v : jl1.val = jl.val := by rw [hjl1]; exact hcast jl (by scalar_tac)
              have hcl1v : cl1.val = cl.val := by rw [hcl1]; exact hcast cl (by scalar_tac)
              step as ⟨i5, hi5⟩
              step as ⟨i6, hi6⟩
              have hslen : (sbytes p).length = p.val.length := by simp [sbytes]
              by_cases hlt : i5 < i6
              · simp only [hlt, ite_true, WP.spec_ok, Option.map_none]
                rw [if_pos (show (sbytes p).length < pos2.val + jl.val * b.val by
                  rw [hslen]; have := hlt; scalar_tac)]
              · simp only [hlt, ite_false]
                rw [if_neg (show ¬ (sbytes p).length < pos2.val + jl.val * b.val by
                  rw [hslen]; have := hlt; scalar_tac)]
                step with parse_loop0_spec p z pos2 jl1 (alloc.vec.Vec.new U32) 0#usize (by scalar_tac)
                  (by scalar_tac) (by simp) (by simp; scalar_tac) as ⟨jt, hjt⟩
                step as ⟨i7, hi7⟩
                step as ⟨pos3, hpos3⟩
                step as ⟨i9, hi9⟩
                by_cases hlt2 : i9 < cl1
                · simp only [hlt2, ite_true, WP.spec_ok, Option.map_none]
                  rw [if_neg (show ¬ (pos2.val + jl.val * b.val + cl.val ≤ (sbytes p).length) by
                    rw [hslen]; have := hlt2; scalar_tac)]
                · simp only [hlt2, ite_false]
                  rw [if_pos (show pos2.val + jl.val * b.val + cl.val ≤ (sbytes p).length by
                    rw [hslen]; have := hlt2; scalar_tac)]
                  step with parse_loop1_spec p cl1 pos3 (alloc.vec.Vec.new U8) 0#usize (by scalar_tac)
                    (by simp) (by simp; scalar_tac) as ⟨code, hcode⟩
                  step as ⟨pos4, hpos4⟩
                  step as ⟨rest, hrest⟩
                  step as ⟨i11, hi11⟩
                  step as ⟨i12, hi12⟩
                  have hp4 : pos4.val = pos2.val + jl.val * b.val + cl.val := by scalar_tac
                  rw [Spec.Pvm.decodeBits?_eq, ← hp4]
                  have hdl : ((sbytes p).drop pos4.val).length = rest.val := by simp [sbytes]; scalar_tac
                  rw [hdl]
                  by_cases hne : rest ≠ i12
                  · simp only [hne, ite_true, bne_iff_ne, ne_eq, not_false_eq_true, WP.spec_ok, Option.map_none]
                    rw [if_pos (show rest.val ≠ (cl.val + 7) / 8 by scalar_tac)]
                    rfl
                  · have hre : rest.val = (cl.val + 7) / 8 := by scalar_tac
                    have heq : rest = i12 := UScalar.eq_of_val_eq (by simpa using hne)
                    rw [show (rest != i12) = false by simp [heq]]
                    simp only [Bool.false_eq_true, ite_false]
                    rw [if_neg (show ¬ rest.val ≠ (cl.val + 7) / 8 by omega)]
                    step with parse_loop2_spec p cl1 pos4 (alloc.vec.Vec.new Bool) 0#usize (by scalar_tac)
                      (by simp) (by simp; scalar_tac) as ⟨mask, i13, hi13, hmask⟩
                    step with parse_loop3_spec p jt code pos4 rest mask i13 (by scalar_tac)
                      (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
                    rw [hr, hi13, hcl1v]
                    split
                    · simp only [Option.map_some, Bridge.Pvm.programBufOf, Option.some.injEq,
                        PVM.Program.mk.injEq]
                      refine ⟨?_, ?_, ?_⟩
                      · rw [Bridge.Pvm.byteArray]
                        congr 1
                        simp only [alloc.vec.Vec.deref, hcode]
                        simp [sbytes, List.map_take, List.map_drop, hcl1v, hpos3, hi7, hjl1v, hzv]
                      · simp [hmask, List.range_eq_range', hcl1v]
                      · rw [hjt]
                        simp [Spec.Pvm.jumpEntries, hjl1v, hzv, List.range_eq_range']
                    · rfl

/-! ## Validity -/

/-- $\mathfrak{v}_{\text{inst}}(\mathbf{c}, \mathbf{k}, \imath)$ (GP §A.1): `v_inst code mask i` is `P.vInst i` for the
    program `P` whose $\mathbf{c}$ and $\mathbf{k}$ these slices hold. -/
theorem v_inst_spec (P : PVM.Program) (code : Slice U8) (mask : Slice Bool)
    (hc : P.code = Bridge.Pvm.byteArray code) (hk : P.mask = mask.val.toArray) (i : Usize) :
    v_inst code mask i ⦃ b => b = P.vInst i.val ⦄ := by
  unfold v_inst
  rw [Spec.Pvm.vInst_eq, hc, hk]
  simp only [Bridge.Pvm.byteArray_size, List.size_toArray]
  by_cases hl : Slice.len mask != Slice.len code
  · simp only [hl, ite_true, WP.spec_ok]
    have : mask.val.length ≠ code.length := by
      intro h; apply (bne_iff_ne.mp hl); apply UScalar.eq_of_val_eq; simpa [Slice.length] using h
    simp [this, Slice.length]
  · have hlen : mask.val.length = code.length := by
      have := (Bool.not_eq_true _ ▸ hl : (Slice.len mask != Slice.len code) = false)
      simp at this; simpa [Slice.length] using congrArg UScalar.val this
    simp only [Bool.not_eq_true] at hl
    simp only [hl, Bool.false_eq_true, ite_false]
    by_cases hi : i ≥ Slice.len mask
    · simp only [hi, ite_true, WP.spec_ok]
      have : ¬ i.val < mask.val.length := by scalar_tac
      simp [this]
    · simp only [hi, ite_false]
      have hil : i.val < mask.val.length := by scalar_tac
      step as ⟨b, hb⟩
      have hmb : mask.val.toArray.getD i.val false = b := by
        simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hil, hb]
      rw [hmb]
      split
      · rename_i hbt
        step with Refines.JamPvm.zeta_spec P code hc i 0#usize as ⟨z, hz⟩
        step with Refines.JamPvm.format_of_spec z as ⟨o, ho⟩
        have hz' : P.zeta i.val = z.val := by simpa using hz.symm
        rw [hz', ← ho]
        have hic : i.val < code.val.length := by have := hlen; simp only [Slice.length] at this; omega
        cases o <;> simp [hlen, hil, hic, hbt, Slice.length]
      · rename_i hbt
        simp [hbt]

/-- The walk of $\mathfrak{v}_{\text{blob}}$ from instruction `i ≤ |k|` is jam-lean's recursion from `i`, with the
    fuel left for the rest of the program. -/
theorem v_blob_loop_spec (P : PVM.Program) (code : Slice U8) (mask : Slice Bool)
    (hc : P.code = Bridge.Pvm.byteArray code) (hk : P.mask = mask.val.toArray) (i : Usize)
    (hi : i.val ≤ mask.val.length) :
    v_blob_loop code mask i ⦃ b => b = P.vBlobAux (P.mask.size + 1 - i.val) i.val ⦄ := by
  have hsz : P.mask.size = mask.val.length := by rw [hk]; simp
  have hU : 1 ≤ Usize.max := by have := usize_ge; omega
  have hml : mask.val.length ≤ Usize.max := mask.property
  unfold v_blob_loop
  split
  · dsimp only
    split
    · simp only [WP.spec_ok]
      rw [show P.mask.size + 1 - i.val = 0 + 1 by scalar_tac, Spec.Pvm.vBlobAux_succ]
      rw [if_pos (by simp; scalar_tac)]
    · rw [show P.mask.size + 1 - i.val = (P.mask.size - i.val) + 1 by scalar_tac, Spec.Pvm.vBlobAux_succ]
      rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rw [hsz]; scalar_tac)]
      step as ⟨i2, hi2⟩
      step with Refines.JamPvm.skip_spec P mask hk i as ⟨i3, hi3⟩
      have hbound : i.val + 1 + P.skip i.val ≤ max mask.val.length (i.val + 1) := by
        by_cases hlt : i.val < mask.val.length
        · have := Spec.Pvm.next_le_size P i.val (by omega); omega
        · rw [Spec.Pvm.skip_of_ge P i.val (by omega)]; omega
      have hmax : i2.val + i3.val ≤ Usize.max := by scalar_tac
      step as ⟨nx, hnx⟩
      have hnxv : nx.val = P.next i.val := by rw [Spec.Pvm.next_eq]; scalar_tac
      rw [← hnxv]
      have hrec : P.vInst i.val = true →
          v_blob_loop code mask nx ⦃ b => b = P.vBlobAux (P.mask.size - i.val) nx.val ⦄ := by
        intro hv
        have hil : i.val < mask.val.length := by
          rw [Spec.Pvm.vInst_eq] at hv; simp at hv; omega
        have hnl : nx.val ≤ mask.val.length := by have := Spec.Pvm.next_le_size P i.val (by omega); omega
        rw [show P.mask.size - i.val = (P.mask.size + 1 - nx.val) + (nx.val - i.val - 1) by omega,
          Spec.Pvm.vBlobAux_fuel' P _ _ _ (by omega) (by omega)]
        exact v_blob_loop_spec P code mask hc hk nx hnl
      by_cases heq : nx = Slice.len mask
      · rw [if_pos heq]
        have hnl : nx.val = P.mask.size := by rw [heq, hsz]; simp
        step with Refines.JamPvm.zeta_spec P code hc i 0#usize as ⟨z, hz⟩
        step with Refines.JamPvm.is_terminator_spec z as ⟨t, ht⟩
        have hz' : P.zeta i.val = z.val := by simpa using hz.symm
        simp only [hnl, beq_self_eq_true, Bool.true_and, hz', ← ht]
        split
        · rename_i htt
          rw [if_neg (by simp [htt])]
          step with v_inst_spec P code mask hc hk i as ⟨v, hv⟩
          rw [← hv]
          split
          · rename_i hvt; have := hrec (hv ▸ hvt); first | exact this | (rw [hnl] at this; exact this)
          · simp
        · rename_i htt
          simp only [WP.spec_ok]
          rw [if_pos (by simp [htt])]
      · rw [if_neg heq]
        have hnl : ¬ nx.val = P.mask.size := by
          intro h; apply heq; apply UScalar.eq_of_val_eq; rw [h, hsz]; simp
        simp only [show (nx.val == P.mask.size) = false by simp [hnl], Bool.false_and, Bool.false_eq_true, ite_false]
        step with v_inst_spec P code mask hc hk i as ⟨v, hv⟩
        rw [← hv]
        split
        · rename_i hvt; have := hrec (hv ▸ hvt); first | exact this | (rw [hnl] at this; exact this)
        · simp
  · rw [show P.mask.size + 1 - i.val = (P.mask.size - i.val) + 1 by scalar_tac, Spec.Pvm.vBlobAux_succ]
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rw [hsz]; scalar_tac)]
    step as ⟨i2, hi2⟩
    step with Refines.JamPvm.skip_spec P mask hk i as ⟨i3, hi3⟩
    have hbound : i.val + 1 + P.skip i.val ≤ max mask.val.length (i.val + 1) := by
      by_cases hlt : i.val < mask.val.length
      · have := Spec.Pvm.next_le_size P i.val (by omega); omega
      · rw [Spec.Pvm.skip_of_ge P i.val (by omega)]; omega
    have hmax : i2.val + i3.val ≤ Usize.max := by scalar_tac
    step as ⟨nx, hnx⟩
    have hnxv : nx.val = P.next i.val := by rw [Spec.Pvm.next_eq]; scalar_tac
    rw [← hnxv]
    have hrec : P.vInst i.val = true →
        v_blob_loop code mask nx ⦃ b => b = P.vBlobAux (P.mask.size - i.val) nx.val ⦄ := by
      intro hv
      have hil : i.val < mask.val.length := by
        rw [Spec.Pvm.vInst_eq] at hv; simp at hv; omega
      have hnl : nx.val ≤ mask.val.length := by have := Spec.Pvm.next_le_size P i.val (by omega); omega
      rw [show P.mask.size - i.val = (P.mask.size + 1 - nx.val) + (nx.val - i.val - 1) by omega,
        Spec.Pvm.vBlobAux_fuel' P _ _ _ (by omega) (by omega)]
      exact v_blob_loop_spec P code mask hc hk nx hnl
    by_cases heq : nx = Slice.len mask
    · rw [if_pos heq]
      have hnl : nx.val = P.mask.size := by rw [heq, hsz]; simp
      step with Refines.JamPvm.zeta_spec P code hc i 0#usize as ⟨z, hz⟩
      step with Refines.JamPvm.is_terminator_spec z as ⟨t, ht⟩
      have hz' : P.zeta i.val = z.val := by simpa using hz.symm
      simp only [hnl, beq_self_eq_true, Bool.true_and, hz', ← ht]
      split
      · rename_i htt
        rw [if_neg (by simp [htt])]
        step with v_inst_spec P code mask hc hk i as ⟨v, hv⟩
        rw [← hv]
        split
        · rename_i hvt; have := hrec (hv ▸ hvt); first | exact this | (rw [hnl] at this; exact this)
        · simp
      · rename_i htt
        simp only [WP.spec_ok]
        rw [if_pos (by simp [htt])]
    · rw [if_neg heq]
      have hnl : ¬ nx.val = P.mask.size := by
        intro h; apply heq; apply UScalar.eq_of_val_eq; rw [h, hsz]; simp
      simp only [show (nx.val == P.mask.size) = false by simp [hnl], Bool.false_and, Bool.false_eq_true, ite_false]
      step with v_inst_spec P code mask hc hk i as ⟨v, hv⟩
      rw [← hv]
      split
      · rename_i hvt; have := hrec (hv ▸ hvt); first | exact this | (rw [hnl] at this; exact this)
      · simp
termination_by mask.val.length + 1 - i.val
decreasing_by all_goals scalar_decr_tac

/-- $\mathfrak{v}_{\text{blob}}(\mathbf{c}, \mathbf{k}, 0)$ (GP §A.1): `v_blob code mask` is `P.vBlob` for the program `P`
    whose $\mathbf{c}$ and $\mathbf{k}$ these slices hold. Total: the walk returns. -/
theorem v_blob_spec (P : PVM.Program) (code : Slice U8) (mask : Slice Bool)
    (hc : P.code = Bridge.Pvm.byteArray code) (hk : P.mask = mask.val.toArray) :
    v_blob code mask ⦃ b => b = P.vBlob ⦄ := by
  unfold v_blob
  rw [Spec.Pvm.vBlob_eq']
  exact v_blob_loop_spec P code mask hc hk 0#usize (by simp)

/-- $\text{deblob}(p, \imath)$ (GP v0.8.1 eq. `deblob`): `deblob p i` is jam-lean's `Program.deblob` of the octets,
    read through `programBufOf`. -/
theorem deblob_spec (p : Slice U8) (i : Usize) :
    deblob p i ⦃ r => r.map Bridge.Pvm.programBufOf = PVM.deblob (Bridge.Pvm.byteArray p) i.val ⦄ := by
  unfold deblob
  rw [Spec.Pvm.deblob_eq]
  step with parse_spec p as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | b
  · simp
  · simp only [Option.map_some]
    have hc : (Bridge.Pvm.programBufOf b).code = Bridge.Pvm.byteArray (alloc.vec.Vec.deref b.code) := rfl
    have hk : (Bridge.Pvm.programBufOf b).mask = (alloc.vec.Vec.deref b.mask).val.toArray := by
      simp [Bridge.Pvm.programBufOf, alloc.vec.Vec.deref]
    step with v_blob_spec _ _ _ hc hk as ⟨vb, hvb⟩
    rw [← hvb]
    split
    · rename_i hvbt
      step with v_inst_spec _ _ _ hc hk i as ⟨vi, hvi⟩
      rw [← hvi]
      split <;> simp_all
    · rename_i hvbt
      simp [hvbt]

/-- `programBufOf` is the lead's `programOf` of the borrowed program. -/
theorem programBufOf_eq (b : program.ProgramBuf) :
    program.ProgramBuf.as_program b ⦃ p => Bridge.Pvm.programOf p = Bridge.Pvm.programBufOf b ⦄ := by
  have h := Refines.JamPvm.as_program_spec b
  unfold program.ProgramBuf.as_program at h ⊢
  simp only [WP.spec_ok] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Bridge.Pvm.programOf, Bridge.Pvm.programBufOf, h2, h3]

end Refines.JamPvmBlob
