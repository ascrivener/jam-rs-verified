import Refines.JamRecompRt.NativeMem
import Refines.JamRecompRt.Place
import Refines.JamPvm.PsiH
import Recomp.Core.Core

/-! # The native host loop refines jam-lean's Ψ*_H (piece 4, part 2)

`psi_h_native_spec`: for a module compiled from blob `p` and placed by `place`, under the trusted
`NativeCall′` about the native call and the module's `CallSimulation`, `psi_h_native` returns
jam-lean's `psiHStar`, and the native memory represents Ψ*_H's memory (`nativeRel`).

**Why the existential `NativeCall′` is enough.** It asks only that *some* model state agrees with
the buffers at the call. Every such state is a `Called` state: `Fixed` and the call address are in
the clause, `BufsAt` puts the context words the loop wrote and the memory `nativeRel` describes
where `Called` and `MemRel` read them. So `CallSimulation` gives that state's first return, and the
clause's implication applies: it cannot hold vacuously. -/

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Pvm Bridge.Recomp Bridge.RecompRt
open RecompilerCore Refines.JamRecompArm64

variable (T : Target) (L : Layout)

/-- The Rust buffers are what the machine state holds at the layout's addresses. -/
def BufsAt (s : T.isa.State) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) : Prop :=
  mem.region.length = 2 ^ 32 ∧ mem.perms.length = 2 ^ 20 ∧
  (∀ a, a < 2 ^ 32 → T.isa.readByte s (L.memBase + BitVec.ofNat 64 a) = (mem.region.val[a]!).bv) ∧
  (∀ k, k < 2 ^ 20 → T.isa.readByte s (L.permBase + BitVec.ofNat 64 k) = (mem.perms.val[k]!).bv) ∧
  (∀ w, w < 20 → T.isa.readWord s (L.ctxWord w) = (ctx.w.val[w]!).bv)

/-- **`NativeCall′`** (H6, trusted): for the buffers at call time there is a model state agreeing
    with them, with the code, the djump table, the base registers X20–X23 and the return address in
    X24 (`Fixed`, set up by the trampoline) and the pc at the entry stub. If the model returns from
    that state, the call returns with the buffers equal to the model's at its first return. -/
def NativeCall' {C : Type} (inst : host_loop.Call C) : Prop :=
  ∀ (c : C) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx), ∃ s, Fixed T L s ∧
    T.isa.pc s = L.callAddr ∧ BufsAt T L s mem ctx ∧
    ((∃ k, T.isa.pc (T.isa.run k s) = L.exitAddr) →
      inst.call c mem ctx ⦃ r => ∃ k, (∀ j, j < k → T.isa.pc (T.isa.run j s) ≠ L.exitAddr) ∧
        T.isa.pc (T.isa.run k s) = L.exitAddr ∧ BufsAt T L (T.isa.run k s) r.2.1 r.2.2 ⦄)

/-! ## Machine-word facts -/

theorem u64_toBitVec (x : U64) : (UInt64.ofNat x.val).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, Refines.JamPvm.uint64_ofNat_toNat]; rfl

theorem byte_toBitVec (b : U8) : (byte b).toBitVec = b.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, byte_toNat]; rfl

theorem regsOf_get' (regs : Std.Array U64 13#usize) (k : Fin 13) :
    ((regsOf regs).get k).toBitVec = (regs.val[k.val]!).bv := by
  have hk : k.val < regs.val.length := by simp
  rw [getElem!_pos regs.val k.val hk, ← u64_toBitVec]
  rw [Spec.Pvm.regs_get_eq]
  simp [regsOf]

theorem pages_get (μ : PVM.Memory) (k : Nat) : μ.pages.get? k = μ.pages[k]? := rfl

/-! ## The buffers and the relations -/

theorem region_byte {mem : native_mem.NativeMem} {μ : PVM.Memory} (hμ : nativeRel mem μ) {a : Nat}
    (ha : a < 2 ^ 32) : (mem.region.val[a]!).bv = (μ.read a).toBitVec := by
  have hl : a < mem.region.val.length := by have : mem.region.val.length = 2 ^ 32 := hμ.1; omega
  have h := hμ.2.2.1 a ha
  rw [List.getElem?_eq_getElem hl] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [getElem!_pos mem.region.val a hl, ← h, byte_toBitVec]

theorem perm_bv {mem : native_mem.NativeMem} {μ : PVM.Memory} (hμ : nativeRel mem μ) {k : Nat}
    (hk : k < 2 ^ 20) : (mem.perms.val[k]!).bv = permByte (μ.pages.get? k) := by
  have hl : k < mem.perms.val.length := by have : mem.perms.val.length = 2 ^ 20 := hμ.2.1; omega
  have h := hμ.2.2.2 k hk
  rw [List.getElem?_eq_getElem hl] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [getElem!_pos mem.perms.val k hl, h, pages_get]

/-- The buffers at a state, with `nativeRel`, give `MemRel`. -/
theorem memRel_of_bufs {s : T.isa.State} {mem : native_mem.NativeMem} {ctx : host_loop.Ctx}
    {μ : PVM.Memory} (hB : BufsAt T L s mem ctx) (hμ : nativeRel mem μ) : MemRel T L s μ :=
  ⟨fun a ha => by rw [hB.2.2.1 a ha, region_byte hμ ha],
   fun k hk => by rw [hB.2.2.2.1 k hk, perm_bv hμ hk]⟩

/-- A state agreeing with buffers in which the loop wrote (ı, ϱ, ϱ̃, φ) and the entry is a
    `Called` state. -/
theorem called_of_bufs {s : T.isa.State} {mem : native_mem.NativeMem} {ctx : host_loop.Ctx}
    {μ : PVM.Memory} {i gas : U64} {ch : Bool} {regs : Std.Array U64 13#usize}
    (hF : Fixed T L s) (hpc : T.isa.pc s = L.callAddr) (hB : BufsAt T L s mem ctx)
    (hμ : nativeRel mem μ) (h2 : ctx.w.val[2]! = i) (h3 : ctx.w.val[3]! = gas)
    (h4 : (ctx.w.val[4]!).bv = if ch then 1 else 0)
    (hφ : ∀ k : Fin 13, ctx.w.val[5 + k.val]! = regs.val[k.val]!)
    (h18 : (ctx.w.val[18]!).bv = L.entry ch i.val) :
    Called T L s (UInt64.ofNat i.val) (UInt64.ofNat gas.val) ch (regsOf regs) μ := by
  have hw := hB.2.2.2.2
  refine ⟨hF, hpc, ?_, ?_, ?_, fun k => ?_, ?_, memRel_of_bufs T L hB hμ⟩
  · rw [hw 2 (by omega), h2, u64_toBitVec]
  · rw [hw 3 (by omega), h3, u64_toBitVec]
  · rw [hw 4 (by omega), h4]
  · rw [hw (5 + k.val) (by omega), hφ k, regsOf_get']
  · rw [hw 18 (by omega), h18, Refines.JamPvm.uint64_ofNat_toNat]

/-- At the first return, buffers agreeing with the state represent Ψ's memory. -/
theorem nativeRel_of_exit {s : T.isa.State} {mem : native_mem.NativeMem} {ctx : host_loop.Ctx}
    {μ : PVM.Memory} (hB : BufsAt T L s mem ctx) (hM : MemRel T L s μ) : nativeRel mem μ := by
  refine ⟨hB.1, hB.2.1, fun a ha => ?_, fun k hk => ?_⟩
  · have hl : a < mem.region.val.length := by have : mem.region.val.length = 2 ^ 32 := hB.1; omega
    have h : (mem.region.val[a]!).bv = (μ.read a).toBitVec := by rw [← hB.2.2.1 a ha, hM.1 a ha]
    rw [List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq]
    rw [getElem!_pos mem.region.val a hl, ← byte_toBitVec] at h
    exact UInt8.toBitVec_inj.mp h
  · have hl : k < mem.perms.val.length := by have : mem.perms.val.length = 2 ^ 20 := hB.2.1; omega
    have h : (mem.perms.val[k]!).bv = permByte (μ.pages.get? k) := by
      rw [← hB.2.2.2.1 k hk, hM.2 k hk]
    rw [List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq]
    rw [getElem!_pos mem.perms.val k hl, pages_get] at h
    exact h

/-! ## The pieces of `call_once` -/

theorem loop0_spec (a : Std.Array U64 20#usize) (regs : Std.Array U64 13#usize) (k : Usize)
    (hk : k.val ≤ 13) :
    host_loop.call_once_loop0 a regs k ⦃ a' => ∀ w, a'.val[w]? =
      if 5 + k.val ≤ w ∧ w < 18 then regs.val[w - 5]? else a.val[w]? ⦄ := by
  unfold host_loop.call_once_loop0
  split
  · step as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    step as ⟨a1, ha1⟩
    step as ⟨k1, hk1⟩
    step with loop0_spec a1 regs k1 (by scalar_tac) as ⟨r, hr⟩
    rename_i w
    rw [hr w, ha1, hk1]
    by_cases h1 : 5 + (k.val + 1) ≤ w ∧ w < 18
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, Std.Array.set_val_eq, List.getElem?_set]
      by_cases h2 : w = 5 + k.val
      · subst h2
        have hk13 : k.val < 13 := by scalar_tac
        have hl : 5 + k.val < a.val.length := by simp; omega
        have hr13 : k.val < regs.val.length := by simp; omega
        simp [hi1, hx, hl, hk13, List.getElem?_eq_getElem hr13]
        rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by rw [hi1]; omega)]
        by_cases h3 : 5 + k.val ≤ w ∧ w < 18
        · omega
        · rw [if_neg h3]
  · simp only [WP.spec_ok]
    intro w
    rw [if_neg (by scalar_tac)]
termination_by 13 - k.val
decreasing_by scalar_decr_tac

theorem loop1_spec (ctx : host_loop.Ctx) (regs : Std.Array U64 13#usize) (k : Usize)
    (hk : k.val ≤ 13) :
    host_loop.call_once_loop1 ctx regs k ⦃ r => r.1 = ctx ∧ ∀ j, r.2.val[j]? =
      if k.val ≤ j ∧ j < 13 then ctx.w.val[5 + j]? else regs.val[j]? ⦄ := by
  unfold host_loop.call_once_loop1
  split
  · step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨k1, hk1⟩
    step with loop1_spec ctx a k1 (by scalar_tac) as ⟨r, hr1, hr⟩
    refine ⟨hr1, fun j => ?_⟩
    rw [hr j, ha, hk1]
    by_cases h1 : k.val + 1 ≤ j ∧ j < 13
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, Std.Array.set_val_eq, List.getElem?_set]
      by_cases h2 : j = k.val
      · subst h2
        have hk13 : k.val < 13 := by scalar_tac
        have hl : k.val < regs.val.length := by simp; omega
        have hc : 5 + k.val < ctx.w.val.length := by simp; omega
        simp [hl, hk13, hx, hi, List.getElem?_eq_getElem hc]
      · rw [if_neg (Ne.symm h2)]
        by_cases h3 : k.val ≤ j ∧ j < 13
        · omega
        · rw [if_neg h3]
  · simp only [WP.spec_ok]
    refine ⟨trivial, fun j => ?_⟩
    rw [if_neg (by scalar_tac)]
termination_by 13 - k.val
decreasing_by scalar_decr_tac

theorem u64_of_bv {w : U64} {v : BitVec 64} (h : w.bv = v) : w = ⟨v⟩ := by
  cases w; simp_all

theorem decode_status_spec (w0 w1 : U64) (st : PVM.Status) (h0 : w0.bv = (statusWords st).1)
    (h1 : w1.bv = (statusWords st).2) :
    host_loop.decode_status w0 w1 ⦃ r => statusOf r = st ⦄ := by
  have e0 := u64_of_bv h0
  subst e0
  unfold host_loop.decode_status
  cases st with
  | cont => simp [statusWords, statusOf]
  | halt => simp [statusWords, statusOf]
  | panic => simp [statusWords, statusOf]
  | oog => simp [statusWords, statusOf]
  | fault a =>
    simp only [statusWords] at h1 ⊢
    simp [statusOf]
    exact UInt64.toBitVec_inj.mp (by rw [u64_toBitVec, h1])
  | host h =>
    simp only [statusWords] at h1 ⊢
    simp [statusOf]
    exact UInt64.toBitVec_inj.mp (by rw [u64_toBitVec, h1])

theorem entry_tab (tab : alloc.vec.Vec U64) (offs : List Nat) (B : Refines.JamRecompArm64.Bases)
    (pan : Nat) (ht : tab.val.map (·.bv) = offs.map (Refines.JamRecompArm64.abs B)) (i : U64)
    (pv : U64) (hp : pv.bv = Refines.JamRecompArm64.abs B pan) :
    (do
      let i2 ← lift (UScalar.cast .U64 (alloc.vec.Vec.len tab))
      if i < i2 then do
        let i3 ← lift (UScalar.cast .Usize i)
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) tab i3
      else ok pv : Result U64) ⦃ e => e.bv = Refines.JamRecompArm64.abs B (offs.getD i.val pan) ⦄ := by
  simp only [lift, bind_ok]
  have hlen : tab.val.length = offs.length := by simpa using congrArg List.length ht
  split
  · rename_i h
    have hb : tab.val.length < 2 ^ 64 := by
      have : tab.val.length ≤ Usize.max := by scalar_tac
      have : Usize.max < 2 ^ 64 := by
        rcases Usize.bounds_eq with h' | h' <;> rw [h'] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
      omega
    have hi : i.val < tab.val.length := by
      have := (UScalar.lt_equiv _ _).mp h
      simp [UScalar.cast_val_eq] at this
      rwa [Nat.mod_eq_of_lt (by simpa using hb)] at this
    have hi3 : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have : i.val < Usize.max := by scalar_tac
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      omega
    have hb3 : (UScalar.cast .Usize i).val < tab.length := by rw [hi3]; simpa using hi
    step as ⟨e, e_post⟩
    have := congrArg (fun l => l[i.val]?) ht
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i.val < offs.length)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [e_post]; simp only [hi3]
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < offs.length)]
    rfl
  · rename_i h
    simp only [WP.spec_ok]
    have hn : ¬ i.val < offs.length := by
      intro hlt; apply h; apply (UScalar.lt_equiv _ _).mpr
      have hb : tab.val.length < 2 ^ 64 := by
        have : tab.val.length ≤ Usize.max := by scalar_tac
        have : Usize.max < 2 ^ 64 := by
          rcases Usize.bounds_eq with h' | h' <;> rw [h'] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
        omega
      simp only [UScalar.cast_val_eq, alloc.vec.Vec.len_val, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by simpa using hb)]
      have : tab.length = tab.val.length := rfl
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact hp

/-- The entry the loop writes to word 18 is the placed layout's `entry`. -/
theorem entry_spec (pl : place.Placed) (m : jam_recomp_arm64.module.Module) (b : place.Bases)
    (hL : (placedOf pl).entryL = (moduleOf m).entryL.map (Refines.JamRecompArm64.abs (basesOf b)))
    (hC : (placedOf pl).entryC = (moduleOf m).entryC.map (Refines.JamRecompArm64.abs (basesOf b)))
    (hP : (placedOf pl).panic = Refines.JamRecompArm64.abs (basesOf b) (moduleOf m).stubs.panic)
    (ch : Bool) (i : U64) :
    host_loop.entry pl ch i ⦃ e => e.bv = (place (moduleOf m) (basesOf b)).entry ch i.val ⦄ := by
  unfold host_loop.entry
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte, Layout.entry, place]
    exact entry_tab pl.entry_c _ _ _ (by simpa [placedOf] using hC) i pl.panic (by simpa [placedOf] using hP)
  · simp only [↓reduceIte, Layout.entry, place]
    exact entry_tab pl.entry_l _ _ _ (by simpa [placedOf] using hL) i pl.panic (by simpa [placedOf] using hP)

/-! ## One native call -/

/-- **One native call** returns Ψ's result for (ı, ϱ, ϱ̃, φ, μ): status, index (mod 2^64, the
    context word), gas, charged flag and registers, with the memory representing Ψ's. -/
theorem bang_of_some {l : List U64} {w : Nat} {x : U64} (h : l[w]? = some x) : l[w]! = x := by
  have hw : w < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_eq_getElem hw] at h
  rw [getElem!_pos l w hw]; simpa using h

theorem idx_bang (l : List U64) (w : Nat) (h : w < l.length) : l[w] = l[w]! :=
  (getElem!_pos l w h).symm

theorem call_once_spec {C : Type} (CallI : host_loop.Call C) (hcall : NativeCall' T L CallI)
    (p : ByteArray) (hsim : CallSimulation T L p) (pl : place.Placed)
    (hent : ∀ ch i, host_loop.entry pl ch i ⦃ e => e.bv = L.entry ch i.val ⦄)
    (c : C) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (hμ : nativeRel mem μ) :
    host_loop.call_once CallI pl c ctx mem i gas ch regs ⦃ r =>
      statusOf r.1.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).status ∧
      r.1.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).pc % 2 ^ 64 ∧
      r.1.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).charged ∧
      regsOf r.2.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).regs ∧
      nativeRel r.2.2.2.1 (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).mem ⦄ := by
  unfold host_loop.call_once
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  have hi1s : (if ch then ok 1#u64 else ok 0#u64 : Result U64) ⦃ x =>
      x.bv = if ch then 1 else 0 ⦄ := by
    cases ch <;> simp <;> rfl
  step with hi1s as ⟨i1, hi1⟩
  step as ⟨a2, ha2⟩
  step with loop0_spec a2 regs 0#usize (by simp) as ⟨a3, ha3⟩
  step with hent ch i as ⟨i2, hi2⟩
  step as ⟨a4, ha4⟩
  have hlen : ∀ (x : Std.Array U64 20#usize), x.val.length = 20 := fun x => by simp
  have hw2 : a4.val[2]! = i := bang_of_some (by
    rw [ha4, Std.Array.set_val_eq, List.getElem?_set_ne (by simp), ha3]
    simp [ha2, ha1, ha, List.getElem?_set])
  have hw3 : a4.val[3]! = gas := bang_of_some (by
    rw [ha4, Std.Array.set_val_eq, List.getElem?_set_ne (by simp), ha3]
    simp [ha2, ha1, ha, List.getElem?_set])
  have hw4 : a4.val[4]! = i1 := bang_of_some (by
    rw [ha4, Std.Array.set_val_eq, List.getElem?_set_ne (by simp), ha3]
    simp [ha2, ha1, ha, List.getElem?_set])
  have hw18 : a4.val[18]! = i2 := bang_of_some (by simp [ha4, ha3, ha2, ha1, ha, List.getElem?_set])
  have hwφ : ∀ k : Fin 13, a4.val[5 + k.val]! = regs.val[k.val]! := fun k => by
    have hk : k.val < regs.val.length := by simp
    rw [getElem!_pos regs.val k.val hk]
    apply bang_of_some
    have hk13 := k.isLt
    rw [ha4, Std.Array.set_val_eq, List.getElem?_set_ne (by simp; omega), ha3, if_pos (by omega),
      show 5 + k.val - 5 = k.val by omega, List.getElem?_eq_getElem hk]
  obtain ⟨s, hF, hpc, hB, himp⟩ := hcall c mem { w := a4 }
  have hC : Called T L s (UInt64.ofNat i.val) (UInt64.ofNat gas.val) ch (regsOf regs) μ :=
    called_of_bufs T L hF hpc hB hμ hw2 hw3 (by rw [hw4, hi1]) hwφ (by rw [hw18, hi2])
  obtain ⟨n, hseg, hex⟩ := hsim s _ _ ch _ μ hC
  rw [Refines.JamPvm.uint64_ofNat_toNat] at hex
  step with himp ⟨n, hex.2.1⟩ as ⟨c1, mem1, ctx1, k, hfirst, hpck, hBk⟩
  have hkn : k = n := by
    rcases Nat.lt_trichotomy k n with h | h | h
    · exact absurd hpck (hseg.1 k h)
    · exact h
    · exact absurd hex.2.1 (hfirst n h)
  subst hkn
  generalize hR : PVM.psi p (↑i) (UInt64.ofNat ↑gas) ch (regsOf regs) μ = R at hex ⊢
  have hw : ∀ w, w < 20 → (ctx1.w.val[w]!).bv = T.isa.readWord (T.isa.run k s) (L.ctxWord w) :=
    fun w h => (hBk.2.2.2.2 w h).symm
  obtain ⟨-, -, e0, e1, e2, e3, e4, eφ, eM⟩ := hex
  step with loop1_spec ctx1 regs 0#usize (by simp) as ⟨ctx2, regs1, hc2, hr1⟩
  subst hc2
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with decode_status_spec i3 i4 R.status (by rw [hi3, idx_bang, hw 0 (by decide), e0])
    (by rw [hi4, idx_bang, hw 1 (by decide), e1]) as ⟨st, hst⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have h5 : i5.bv = BitVec.ofNat 64 R.pc := by rw [hi5, idx_bang, hw 2 (by decide), e2]
  have h6 : i6.bv = R.gas.toBitVec := by rw [hi6, idx_bang, hw 3 (by decide), e3]
  have h7 : i7.bv = (if R.charged then 1 else 0) := by rw [hi7, idx_bang, hw 4 (by decide), e4]
  refine ⟨hst, ?_, ?_, ?_, ?_, nativeRel_of_exit T L hBk eM⟩
  · show i5.bv.toNat = _; rw [h5, BitVec.toNat_ofNat]
  · show i6.bv.toNat = _; rw [h6, UInt64.toNat_toBitVec]
  · cases hc : R.charged <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at h7 <;>
      (have e := u64_of_bv h7; subst e; rfl)
  · apply Vector.ext; intro j hj
    have hreg : regs1.val[j]! = ctx2.w.val[5 + j]! := by
      have hc : 5 + j < ctx2.w.val.length := by simp; omega
      apply bang_of_some
      rw [hr1 j, if_pos ⟨Nat.zero_le _, hj⟩, List.getElem?_eq_getElem hc, getElem!_pos ctx2.w.val (5 + j) hc]
    have e1 := regsOf_get' regs1 ⟨j, hj⟩
    have e2 := eφ ⟨j, hj⟩
    rw [Spec.Pvm.regs_get_eq] at e1 e2
    apply UInt64.toBitVec_inj.mp
    rw [show (regsOf regs1)[j] = (regsOf regs1)[(⟨j, hj⟩ : Fin 13)] from rfl,
      show R.regs[j] = R.regs[(⟨j, hj⟩ : Fin 13)] from rfl, e1, ← e2, hreg, hw (5 + j) (by omega)]

end Refines.JamRecompRt
