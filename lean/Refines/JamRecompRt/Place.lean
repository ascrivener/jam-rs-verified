import Bridge.JamRecompRt

/-! # `place` is the checked constructor (piece 4, part 1)

`place_spec`: the Rust `place` accepts the bases exactly when `BasesOK` holds of the Lean
placement, and then computes the Lean `place`'s djump table, entries, panic stub and entry stub.
-/

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Recomp Bridge.RecompRt RecompilerCore
open Refines.JamRecompArm64

theorem region_eq : place.REGION_SIZE = ok 4294967296#u64 := by
  simp [place.REGION_SIZE]; rfl

theorem pages_eq : place.PAGE_TABLE_SIZE = ok 1048576#u64 := by
  simp [place.PAGE_TABLE_SIZE]; rfl

@[step]
theorem fits_spec (base : U64) (size : U128) (hs : size.val ≤ 2 ^ 70) :
    place.fits base size ⦃ r => r = decide (base.val + size.val ≤ 2 ^ 64) ⦄ := by
  unfold place.fits
  step*

@[step]
theorem apart_spec (a b : U64) (n m : U128) (hn : n.val ≤ 2 ^ 70) (hm : m.val ≤ 2 ^ 70) :
    place.apart a n b m ⦃ r => r = decide (a.val + n.val ≤ b.val ∨ b.val + m.val ≤ a.val) ⦄ := by
  unfold place.apart
  step*
  all_goals simp_all <;> omega

/-- What `bases_ok` checks, in `Nat`, in its order. -/
def BasesProp (cl dl : Nat) (b : place.Bases) : Prop :=
  b.mem.val + 2 ^ 32 ≤ 2 ^ 64 ∧ b.perm.val + 2 ^ 20 ≤ 2 ^ 64 ∧ b.ctx.val + 176 ≤ 2 ^ 64 ∧
  b.djump.val + 8 * dl ≤ 2 ^ 64 ∧ b.code.val + cl ≤ 2 ^ 64 ∧
  (b.mem.val + 2 ^ 32 ≤ b.perm.val ∨ b.perm.val + 2 ^ 20 ≤ b.mem.val) ∧
  (b.mem.val + 2 ^ 32 ≤ b.ctx.val ∨ b.ctx.val + 176 ≤ b.mem.val) ∧
  (b.mem.val + 2 ^ 32 ≤ b.djump.val ∨ b.djump.val + 8 * dl ≤ b.mem.val) ∧
  (b.mem.val + 2 ^ 32 ≤ b.code.val ∨ b.code.val + cl ≤ b.mem.val) ∧
  (b.perm.val + 2 ^ 20 ≤ b.ctx.val ∨ b.ctx.val + 176 ≤ b.perm.val) ∧
  (b.perm.val + 2 ^ 20 ≤ b.djump.val ∨ b.djump.val + 8 * dl ≤ b.perm.val) ∧
  (b.perm.val + 2 ^ 20 ≤ b.code.val ∨ b.code.val + cl ≤ b.perm.val) ∧
  (b.ctx.val + 176 ≤ b.djump.val ∨ b.djump.val + 8 * dl ≤ b.ctx.val) ∧
  (b.ctx.val + 176 ≤ b.code.val ∨ b.code.val + cl ≤ b.ctx.val) ∧
  (b.djump.val + 8 * dl ≤ b.code.val ∨ b.code.val + cl ≤ b.djump.val) ∧
  cl ≤ (b.exit.val + (2 ^ 64 - b.code.val)) % 2 ^ 64 ∧ b.code.val % 4 = 0

theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem bases_ok_spec (cl dl : U64) (b : place.Bases) :
    place.bases_ok cl dl b ⦃ r => (r = true ↔ BasesProp cl.val dl.val b) ⦄ := by
  unfold place.bases_ok
  simp only [region_eq, pages_eq, bind_ok]
  step*
  simp only [BasesProp, Bool.and_eq_true, decide_eq_true_eq, *, cast128, place.CTX_BLOCK_WORDS,
    core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, ge_iff_le]
  have e1 : (4294967296#u64).val = 2 ^ 32 := rfl
  have e2 : (1048576#u64).val = 2 ^ 20 := rfl
  have e3 : (22#u64).val = 22 := rfl
  have e4 : cl ≤ core.num.U64.wrapping_sub b.exit b.code ↔
      cl.val ≤ (b.exit.val + (2 ^ 64 - b.code.val)) % 2 ^ 64 := by
    rw [UScalar.le_equiv, core.num.U64.wrapping_sub_val_eq]; simp [UScalar.size, UScalarTy.numBits, U64.size, U64.numBits]
  have e5 : i5 = 0#u64 ↔ b.code.val % 4 = 0 := by
    rw [← i5_post]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [e1, e2, e3, e4, e5, and_assoc, Nat.reduceMul]

end Refines.JamRecompRt

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Recomp Bridge.RecompRt RecompilerCore
open Refines.JamRecompArm64

theorem basesProp_iff (m : ModuleL) (b : place.Bases) :
    BasesProp m.code.length m.djump.length b ↔ BasesOK m (basesOf b) := by
  simp only [BasesProp, BasesOK, LayoutDisjoint, ExitOutsideCode, place, basesOf, numPages,
    ctxBlockWords, List.length_map, List.pairwise_cons, List.mem_cons, List.mem_singleton,
    forall_eq_or_imp, forall_eq, List.not_mem_nil, List.Pairwise.nil, BitVec.toNat_sub,
    UScalar.bv_toNat, IsEmpty.forall_iff, implies_true, and_true, Nat.not_lt]
  rw [show (8 : Nat) * 22 = 176 from rfl, Nat.add_comm (2 ^ 64 - _) _]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    exact ⟨⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩, ⟨h5, h16⟩, h17⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩, ⟨-, h16⟩, h17⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

theorem ofNat_val (x : U64) : BitVec.ofNat 64 x.val = x.bv := by
  rw [show x.val = x.bv.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem relocate_loop_spec (base : U64) (offs : Slice U64) (out : alloc.vec.Vec U64) (k : Usize)
    (hk : k.val ≤ offs.length) (hfit : out.length + (offs.length - k.val) ≤ Usize.max) :
    place.relocate_loop base offs out k ⦃ r => r.val.map (·.bv) = out.val.map (·.bv) ++
      (offs.val.drop k.val).map (fun x => base.bv + BitVec.ofNat 64 x.val) ⦄ := by
  unfold place.relocate_loop
  dsimp only
  split
  · step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec out i2 (by scalar_tac) as ⟨out1, hout1⟩
    step as ⟨k1, hk1⟩
    step with relocate_loop_spec base offs out1 k1 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hout1]
    have hlt : k.val < offs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt, hk1]
    have hi : i1 = offs.val[k.val] := by simpa using hi1
    simp only [hi2, hi, core.num.U64.wrapping_add_bv_eq, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append, BitVec.ofNat_toNat, UScalar.bv_toNat,
      BitVec.setWidth_eq, ofNat_val]
  · simp only [WP.spec_ok]
    have : offs.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by offs.length - k.val
decreasing_by scalar_decr_tac

theorem relocate_spec (base : U64) (offs : Slice U64) :
    place.relocate base offs ⦃ r =>
      r.val.map (·.bv) = offs.val.map (fun x => base.bv + BitVec.ofNat 64 x.val) ⦄ := by
  unfold place.relocate
  have hfit : offs.length ≤ Usize.max := by scalar_tac
  step with relocate_loop_spec base offs (alloc.vec.Vec.new U64) 0#usize (by simp)
    (by simpa using hfit) as ⟨r, hr⟩
  simpa using hr

/-- **`place_spec`**: `place` is the checked constructor. It returns `none` exactly when
    `BasesOK` fails for the Lean placement; otherwise its djump table, entry tables, panic stub and
    entry stub are the Lean `place`'s, address for address. -/
theorem place_spec (m : jam_recomp_arm64.module.Module) (b : place.Bases) :
    place.place m b ⦃ r => match r with
      | none => ¬ BasesOK (moduleOf m) (basesOf b)
      | some pl =>
        BasesOK (moduleOf m) (basesOf b) ∧
        (placedOf pl).djump = (place (moduleOf m) (basesOf b)).djumpTable ∧
        (placedOf pl).entryL = (moduleOf m).entryL.map (Refines.JamRecompArm64.abs (basesOf b)) ∧
        (placedOf pl).entryC = (moduleOf m).entryC.map (Refines.JamRecompArm64.abs (basesOf b)) ∧
        (placedOf pl).panic = Refines.JamRecompArm64.abs (basesOf b) (moduleOf m).stubs.panic ∧
        (placedOf pl).call = (place (moduleOf m) (basesOf b)).callAddr ⦄ := by
  unfold place.place
  step as ⟨cl, hcl⟩
  step as ⟨dl, hdl⟩
  step with bases_ok_spec cl dl b as ⟨ok', hok⟩
  have hiff : ok' = true ↔ BasesOK (moduleOf m) (basesOf b) := by
    rw [hok, ← basesProp_iff]
    simp [moduleOf, hcl, hdl]
  split
  · rename_i h
    step with relocate_spec b.code _ as ⟨v, hv⟩
    step with relocate_spec b.code _ as ⟨v1, hv1⟩
    step with relocate_spec b.code _ as ⟨v2, hv2⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    simp (failIfUnchanged := false) only [WP.spec_ok]
    refine ⟨hiff.mp h, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (failIfUnchanged := false) [ofNat_val, alloc.vec.Vec.deref, placedOf, place, Refines.JamRecompArm64.abs, moduleOf, basesOf, stubsOf, hv, hv1, hv2, hi4, hi5,
        List.map_map, Function.comp_def, core.num.U64.wrapping_add_bv_eq]
  · rename_i h
    simp (failIfUnchanged := false) only [WP.spec_ok]
    exact fun hb => h (hiff.mpr hb)

/-! ## The code-only placement (`place_code`)

The data bases (PVM region, page table, context block, djump table) enter the Lean layout only as
`memBase`, `permBase`, `ctxBase` and `djumpBase`; every address the Rust computes (entries,
relocated djump table, panic and entry stubs) is `abs` of the code base. `place_code` takes the
code base and the return address only; the data bases are the buffers' actual addresses, chosen
per call (`NativeCallAt`). -/

/-- Bases with code base `cb`, return address `ex` and data bases `mb pb xb db`. -/
def bAt (cb ex mb pb xb db : BitVec 64) : Refines.JamRecompArm64.Bases := ⟨cb, mb, pb, xb, db, ex⟩

/-- The code-only half of `BasesOK`: `ExitOutsideCode` and the code base 4-byte aligned, which
    read the code base and the return address only (the data bases here are placeholders and do not
    matter: `codeOK_iff`). -/
def CodeOK (m : ModuleL) (cb ex : BitVec 64) : Prop :=
  ExitOutsideCode (place m (bAt cb ex 0 0 0 0)) ∧ cb.toNat % 4 = 0

/-- `ExitOutsideCode` and alignment at any data bases is `CodeOK`. -/
theorem codeOK_iff (m : ModuleL) (cb ex mb pb xb db : BitVec 64) :
    (ExitOutsideCode (place m (bAt cb ex mb pb xb db)) ∧ cb.toNat % 4 = 0) ↔ CodeOK m cb ex :=
  Iff.rfl

/-- `abs` reads the code base only. -/
theorem abs_bAt (cb ex mb pb xb db : BitVec 64) :
    Refines.JamRecompArm64.abs (bAt cb ex mb pb xb db) = Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0) :=
  rfl

theorem code_ok_spec (cl code exit : U64) :
    place.code_ok cl code exit ⦃ r => (r = true ↔
      code.val + cl.val ≤ 2 ^ 64 ∧ cl.val ≤ (exit.val + (2 ^ 64 - code.val)) % 2 ^ 64 ∧
        code.val % 4 = 0) ⦄ := by
  unfold place.code_ok
  step*
  simp only [Bool.and_eq_true, decide_eq_true_eq, *, cast128]
  have e4 : cl ≤ core.num.U64.wrapping_sub exit code ↔
      cl.val ≤ (exit.val + (2 ^ 64 - code.val)) % 2 ^ 64 := by
    rw [UScalar.le_equiv, core.num.U64.wrapping_sub_val_eq]; simp [UScalar.size, UScalarTy.numBits, U64.size, U64.numBits]
  have e5 : i2 = 0#u64 ↔ code.val % 4 = 0 := by
    rw [← i2_post]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [ge_iff_le, e4, e5, and_assoc]

theorem codeProp_iff (m : ModuleL) (code exit : U64) :
    (code.val + m.code.length ≤ 2 ^ 64 ∧
      m.code.length ≤ (exit.val + (2 ^ 64 - code.val)) % 2 ^ 64 ∧ code.val % 4 = 0) ↔
      CodeOK m code.bv exit.bv := by
  simp only [CodeOK, ExitOutsideCode, place, bAt, BitVec.toNat_sub, UScalar.bv_toNat, Nat.not_lt]
  rw [Nat.add_comm (2 ^ 64 - _) _, and_assoc]

/-- **`place_code_spec`**: `place_code` returns `none` exactly when `CodeOK` fails; otherwise its
    djump table, entry tables, panic stub and entry stub are the Lean `place`'s at any bases with
    this code base (`abs_bAt`), address for address. -/
theorem place_code_spec (m : jam_recomp_arm64.module.Module) (code exit : U64) :
    place.place_code m code exit ⦃ r => match r with
      | none => ¬ CodeOK (moduleOf m) code.bv exit.bv
      | some pl =>
        CodeOK (moduleOf m) code.bv exit.bv ∧
        (placedOf pl).djump = (moduleOf m).djump.map (Refines.JamRecompArm64.abs (bAt code.bv exit.bv 0 0 0 0)) ∧
        (placedOf pl).entryL = (moduleOf m).entryL.map (Refines.JamRecompArm64.abs (bAt code.bv exit.bv 0 0 0 0)) ∧
        (placedOf pl).entryC = (moduleOf m).entryC.map (Refines.JamRecompArm64.abs (bAt code.bv exit.bv 0 0 0 0)) ∧
        (placedOf pl).panic = Refines.JamRecompArm64.abs (bAt code.bv exit.bv 0 0 0 0) (moduleOf m).stubs.panic ∧
        (placedOf pl).call = Refines.JamRecompArm64.abs (bAt code.bv exit.bv 0 0 0 0) (moduleOf m).stubs.call ⦄ := by
  unfold place.place_code
  step as ⟨cl, hcl⟩
  step with code_ok_spec cl code exit as ⟨ok', hok⟩
  have hiff : ok' = true ↔ CodeOK (moduleOf m) code.bv exit.bv := by
    rw [hok, ← codeProp_iff]
    simp [moduleOf, hcl]
  split
  · rename_i h
    step with relocate_spec code _ as ⟨v, hv⟩
    step with relocate_spec code _ as ⟨v1, hv1⟩
    step with relocate_spec code _ as ⟨v2, hv2⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    simp (failIfUnchanged := false) only [WP.spec_ok]
    refine ⟨hiff.mp h, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (failIfUnchanged := false) [ofNat_val, alloc.vec.Vec.deref, placedOf, bAt, Refines.JamRecompArm64.abs, moduleOf, stubsOf, hv, hv1, hv2, hi4, hi5,
        List.map_map, Function.comp_def, core.num.U64.wrapping_add_bv_eq]
  · rename_i h
    simp (failIfUnchanged := false) only [WP.spec_ok]
    exact fun hb => h (hiff.mpr hb)

/-- Concrete bases above 2^40 (as in the Rust test `place_accepts_and_relocates`). -/
def bases₀ : place.Bases :=
  ⟨1168231104512#u64, 1099511627776#u64, 1108101562368#u64, 1116691496960#u64,
    1133871366144#u64, 549755813888#u64⟩

/-- **H3 is satisfiable**: every module whose code is under 2^30 bytes and whose djump table has
    under 2^28 entries is accepted at `bases₀`, so `place` returns `some`. -/
theorem place_ok_example (m : ModuleL) (hc : m.code.length < 2 ^ 30)
    (hd : m.djump.length < 2 ^ 28) : BasesOK m (basesOf bases₀) := by
  rw [← basesProp_iff]
  have e1 : (1168231104512#u64).val = 1168231104512 := rfl
  have e2 : (1099511627776#u64).val = 1099511627776 := rfl
  have e3 : (1108101562368#u64).val = 1108101562368 := rfl
  have e4 : (1116691496960#u64).val = 1116691496960 := rfl
  have e5 : (1133871366144#u64).val = 1133871366144 := rfl
  have e6 : (549755813888#u64).val = 549755813888 := rfl
  simp only [BasesProp, bases₀, e1, e2, e3, e4, e5, e6, and_true]
  omega

end Refines.JamRecompRt
