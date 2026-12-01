import Refines.JamRecompRt.NativeMem
import Refines.JamRecompRt.Place
import Refines.JamPvm.PsiH
import Recomp.Core.Core

/-! # The native host loop refines jam-lean's Ψ*_H (piece 4, part 2)

`psi_h_native_spec`: for a module compiled from blob `p`, its code installed at a code base and
return address (`place_code`), under the trusted `NativeCallAt` about the native call and the
module's `CallSimulation` at every accepted placement, `psi_h_native` returns jam-lean's
`psiHStar`, and the native memory represents Ψ*_H's memory (`nativeRel`).

**The data bases are per call.** The native code reaches the PVM region, the page table, the
context block and the djump table only through X20–X23, which the trusted call loads from the
buffers' actual addresses. The proved Rust cannot see those addresses, so `NativeCallAt` quantifies
them existentially at each call, under `BasesOK` (the operating system keeps live allocations
apart). Everything the proved Rust computes depends on the code base alone (`abs_bAt`).

**Why the existential state is enough.** `NativeCallAt` asks only that *some* model state agrees
with the buffers at the call. Every such state is a `Called` state: `Fixed` and the call address
are in the clause, `BufsAt` puts the context words the loop wrote and the memory `nativeRel`
describes where `Called` and `MemRel` read them. So `CallSimulation` gives that state's first
return, and the clause's implication applies: it cannot hold vacuously. -/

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

/-- The call's context block is as the host loop writes it: the memory buffers represent some μ,
    word 4 is a charged flag and word 18 is the module's entry for (word 4, word 2). Exactly what
    makes a state agreeing with the buffers a `Called` state (`called_of_bufs`); the host loop
    always calls in this shape, so the premise only narrows `NativeCallAt`. -/
def CalledCtx (M : ModuleL) (cb ex : BitVec 64) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) :
    Prop :=
  (∃ μ, nativeRel mem μ) ∧ ∃ ch : Bool, (ctx.w.val[4]!).bv = (if ch then 1 else 0) ∧
    (ctx.w.val[18]!).bv = (place M (bAt cb ex 0 0 0 0)).entry ch (ctx.w.val[2]!).val

/-- **`NativeCallAt`** (H6, trusted): the native calls into module `M` installed at code base `cb`
    with return address `ex`, from runtime states satisfying the invariant `P`. For buffers of the
    runtime's shape (a 2^32-octet region, a 2^20-byte page table), the relocated djump table `dj`,
    the entry stub's address `ca`, and a context block as the host loop writes it (`CalledCtx`,
    discharged by `called_of_bufs`):
    - there are data bases (the buffers' actual addresses, chosen per call, not by `install`) that
      `BasesOK` accepts together with `cb` and `ex` (the operating system keeps live mappings
      apart), and a model state agreeing with the buffers at them, with the code, the djump table,
      the base registers X20–X23 and the return address in X24 (`Fixed`, set up by the trampoline)
      and the pc at the entry stub;
    - if the model returns from that state, the call returns with the buffers equal to the model's
      at its first return, in a runtime state satisfying `P` again. -/
def NativeCallAt {C : Type} (M : ModuleL) (cb ex : BitVec 64) (inst : host_loop.Call C)
    (P : C → Prop) : Prop :=
  ∀ (c : C) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (dj : Slice U64) (ca : U64), P c →
    mem.region.length = 2 ^ 32 → mem.perms.length = 2 ^ 20 →
    dj.val.map (·.bv) = M.djump.map (Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0)) →
    ca.bv = Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0) M.stubs.call →
    CalledCtx M cb ex mem ctx →
    ∃ mb pb xb db, BasesOK M (bAt cb ex mb pb xb db) ∧
      ∃ s, Fixed T (place M (bAt cb ex mb pb xb db)) s ∧
        T.isa.pc s = (place M (bAt cb ex mb pb xb db)).callAddr ∧
        BufsAt T (place M (bAt cb ex mb pb xb db)) s mem ctx ∧
        ((∃ k, T.isa.pc (T.isa.run k s) = ex) →
          inst.call c mem ctx dj ca ⦃ r => P r.1 ∧
            ∃ k, (∀ j, j < k → T.isa.pc (T.isa.run j s) ≠ ex) ∧ T.isa.pc (T.isa.run k s) = ex ∧
              BufsAt T (place M (bAt cb ex mb pb xb db)) (T.isa.run k s) r.2.1 r.2.2 ⦄)

/-- #122's clause `NativeCall′`, at one fixed layout `L`, with today's call signature (the djump
    buffer and the entry stub's address). It is no longer a hypothesis of any theorem: it is
    kept to show `NativeCallAt` is no stronger (`nativeCallAt_of_nativeCall'`). -/
def NativeCall' {C : Type} (inst : host_loop.Call C) : Prop :=
  ∀ (c : C) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (dj : Slice U64) (ca : U64),
    mem.region.length = 2 ^ 32 → mem.perms.length = 2 ^ 20 → dj.val.map (·.bv) = L.djumpTable →
    ca.bv = L.callAddr →
    ∃ s, Fixed T L s ∧ T.isa.pc s = L.callAddr ∧ BufsAt T L s mem ctx ∧
    ((∃ k, T.isa.pc (T.isa.run k s) = L.exitAddr) →
      inst.call c mem ctx dj ca ⦃ r => ∃ k, (∀ j, j < k → T.isa.pc (T.isa.run j s) ≠ L.exitAddr) ∧
        T.isa.pc (T.isa.run k s) = L.exitAddr ∧ BufsAt T L (T.isa.run k s) r.2.1 r.2.2 ⦄)

/-- **`NativeCallAt` is no stronger than #122's `NativeCall′`**: a call meeting `NativeCall′` at
    one placement of `M` that `BasesOK` accepts meets `NativeCallAt` for `M` at that code base and
    return address, with the trivial invariant. -/
theorem nativeCallAt_of_nativeCall' {C : Type} (inst : host_loop.Call C) (M : ModuleL)
    (cb ex mb pb xb db : BitVec 64) (hb : BasesOK M (bAt cb ex mb pb xb db))
    (h : NativeCall' T (place M (bAt cb ex mb pb xb db)) inst) :
    NativeCallAt T M cb ex inst (fun _ => True) := by
  intro c mem ctx dj ca _ hl hp hdj hca _
  have hdj' : dj.val.map (·.bv) = (place M (bAt cb ex mb pb xb db)).djumpTable := by
    rw [hdj]; simp only [place, abs_bAt cb ex mb pb xb db]
  have hca' : ca.bv = (place M (bAt cb ex mb pb xb db)).callAddr := by
    rw [hca]; simp only [place, abs_bAt cb ex mb pb xb db]
  obtain ⟨s, hF, hpc, hB, himp⟩ := h c mem ctx dj ca hl hp hdj' hca'
  exact ⟨mb, pb, xb, db, hb, s, hF, hpc, hB, fun hr =>
    WP.spec_mono (himp hr) fun r ⟨k, h1, h2, h3⟩ => ⟨trivial, k, h1, h2, h3⟩⟩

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

theorem loop0_spec (a : Std.Array U64 22#usize) (regs : Std.Array U64 13#usize) (k : Usize)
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
theorem entry_spec (pl : place.Placed) (m : jam_recomp_arm64.module.Module)
    (b : Refines.JamRecompArm64.Bases)
    (hL : (placedOf pl).entryL = (moduleOf m).entryL.map (Refines.JamRecompArm64.abs b))
    (hC : (placedOf pl).entryC = (moduleOf m).entryC.map (Refines.JamRecompArm64.abs b))
    (hP : (placedOf pl).panic = Refines.JamRecompArm64.abs b (moduleOf m).stubs.panic)
    (ch : Bool) (i : U64) :
    host_loop.entry pl ch i ⦃ e => e.bv = (place (moduleOf m) b).entry ch i.val ⦄ := by
  unfold host_loop.entry
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte, Layout.entry, place]
    exact entry_tab pl.entry_c _ _ _ (by simpa [placedOf] using hC) i pl.panic (by simpa [placedOf] using hP)
  · simp only [↓reduceIte, Layout.entry, place]
    exact entry_tab pl.entry_l _ _ _ (by simpa [placedOf] using hL) i pl.panic (by simpa [placedOf] using hP)

/-! ## One native call -/

/-- **One native call** returns Ψ's result for (ı, ϱ, ϱ̃, φ, μ): status, index (Ψ's ı is at
    most 2^25, `Spec.Pvm.PsiH.psi_pc_le`, so the context word holds it exactly), gas, charged flag
    and registers, with the memory representing Ψ's. -/
theorem bang_of_some {l : List U64} {w : Nat} {x : U64} (h : l[w]? = some x) : l[w]! = x := by
  have hw : w < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_eq_getElem hw] at h
  rw [getElem!_pos l w hw]; simpa using h

theorem idx_bang (l : List U64) (w : Nat) (h : w < l.length) : l[w] = l[w]! :=
  (getElem!_pos l w h).symm

theorem call_once_spec {C : Type} (CallI : host_loop.Call C) (M : ModuleL) (cb ex : BitVec 64)
    (P : C → Prop) (hcall : NativeCallAt T M cb ex CallI P)
    (p : ByteArray)
    (hsim : ∀ mb pb xb db, BasesOK M (bAt cb ex mb pb xb db) →
      CallSimulation T (place M (bAt cb ex mb pb xb db)) p)
    (pl : place.Placed)
    (hent : ∀ ch i, host_loop.entry pl ch i ⦃ e => e.bv = (place M (bAt cb ex 0 0 0 0)).entry ch i.val ⦄)
    (hdj : (placedOf pl).djump = M.djump.map (Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0)))
    (hca : (placedOf pl).call = Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0) M.stubs.call)
    (c : C) (hP : P c) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (hμ : nativeRel mem μ) :
    host_loop.call_once CallI pl c ctx mem i gas ch regs ⦃ r =>
      statusOf r.1.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).status ∧
      r.1.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).pc ∧
      r.1.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).charged ∧
      regsOf r.2.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).regs ∧
      nativeRel r.2.2.2.1 (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).mem ∧
      P r.2.1 ⦄ := by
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
  obtain ⟨mb, pb, xb, db, hbok, s, hF, hpc, hB, himp⟩ := hcall c mem { w := a4 }
    (alloc.vec.Vec.deref pl.djump) pl.call hP hμ.1 hμ.2.1
    (by simpa [placedOf, alloc.vec.Vec.deref] using hdj) (by simpa [placedOf] using hca)
    ⟨⟨μ, hμ⟩, ch, by rw [hw4, hi1], by rw [hw18, hi2, hw2]⟩
  generalize hLdef : place M (bAt cb ex mb pb xb db) = L at hF hpc hB himp
  have hLe : ∀ ch' (j : Nat), L.entry ch' j = (place M (bAt cb ex 0 0 0 0)).entry ch' j := by
    subst hLdef; intro ch' j; rfl
  have hLx : L.exitAddr = ex := by subst hLdef; rfl
  have hC : Called T L s (UInt64.ofNat i.val) (UInt64.ofNat gas.val) ch (regsOf regs) μ :=
    called_of_bufs T L hF hpc hB hμ hw2 hw3 (by rw [hw4, hi1]) hwφ (by rw [hw18, hi2, hLe])
  obtain ⟨n, hseg, hex⟩ := (hLdef ▸ hsim mb pb xb db hbok) s _ _ ch _ μ hC
  rw [Refines.JamPvm.uint64_ofNat_toNat] at hex
  have hseg1 : ∀ k, k < n → T.isa.pc (T.isa.run k s) ≠ ex := fun k h => hLx ▸ hseg.1 k h
  have hexe : T.isa.pc (T.isa.run n s) = ex := hLx ▸ hex.2.1
  step with himp ⟨n, hexe⟩ as ⟨c1, mem1, ctx1, hP1, k, hfirst, hpck, hBk⟩
  have hkn : k = n := by
    rcases Nat.lt_trichotomy k n with h | h | h
    · exact absurd hpck (hseg1 k h)
    · exact h
    · exact absurd hexe (hfirst n h)
  subst hkn
  have hpcb := Spec.Pvm.PsiH.psi_pc_le p (↑i) (UInt64.ofNat ↑gas) ch (regsOf regs) μ
  generalize hR : PVM.psi p (↑i) (UInt64.ofNat ↑gas) ch (regsOf regs) μ = R at hex hpcb ⊢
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
  refine ⟨hst, ?_, ?_, ?_, ?_, nativeRel_of_exit T L hBk eM, hP1⟩
  · show i5.bv.toNat = _; rw [h5, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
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

/-! ## The loop -/

/-- `host_loop.run` (a loop in the Rust) unfolded once, in its recursive form: one `call_once`, then
    on a host call that continues, `run` again from the next instruction. -/
theorem run_unfold {C H : Type} (CallI : host_loop.Call C)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (prog : Option jam_pvm.program.Program)
    (pl : place.Placed) (c : C) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (i gas : U64)
    (ch : Bool) (regs : Std.Array U64 13#usize) (host : H) :
    host_loop.run CallI hi prog pl c ctx mem i gas ch regs host = (do
      let ((s, pc, g, ch2), c1, ctx1, mem1, regs1) ← host_loop.call_once CallI pl c ctx mem i gas ch regs
      match s with
      | jam_pvm.exec.Status.Host h =>
        match prog with
        | none => ok ((jam_pvm.exec.Status.Panic, pc, g, ch2), c1, ctx1, mem1, regs1, host)
        | some p =>
          let ((hs, g2), host1, regs2, mem2) ← hi.call host h g regs1 mem1
          match hs with
          | jam_pvm.psi_h.HostStatus.Cont =>
            let i1 ← lift (UScalar.cast .Usize pc)
            let i2 ← jam_pvm.control.next p i1
            let i3 ← lift (UScalar.cast .U64 i2)
            host_loop.run CallI hi prog pl c1 ctx1 mem2 i3 g2 ch2 regs2 host1
          | jam_pvm.psi_h.HostStatus.Panic =>
            ok ((jam_pvm.exec.Status.Panic, pc, g2, ch2), c1, ctx1, mem2, regs2, host1)
          | jam_pvm.psi_h.HostStatus.Oog =>
            ok ((jam_pvm.exec.Status.Oog, pc, g2, ch2), c1, ctx1, mem2, regs2, host1)
      | _ => ok ((s, pc, g, ch2), c1, ctx1, mem1, regs1, host)) := by
  simp only [host_loop.run]
  rw [host_loop.run_loop]
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨⟨s, pc, g, ch2⟩, c1, ctx1, mem1, regs1⟩ := r
  cases s with
  | Host h =>
    cases prog with
    | none => simp
    | some p =>
      show Std.bind (Std.bind (hi.call host h g regs1 mem1) _) _ =
        Std.bind (hi.call host h g regs1 mem1) _
      rw [Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun r2 => ?_)
      obtain ⟨⟨hs, g2⟩, host1, regs2, mem2⟩ := r2
      cases hs <;> simp
  | _ => simp

theorem run_aux {C H : Type} (CallI : host_loop.Call C) (M : ModuleL) (cb ex : BitVec 64)
    (P : C → Prop) (hcall : NativeCallAt T M cb ex CallI P)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (Inv : H → Nat → Prop) (hhost : HostRefinesWithInv hi nativeRel Inv f) (blob : Slice U8)
    (hsim : ∀ mb pb xb db, BasesOK M (bAt cb ex mb pb xb db) →
      CallSimulation T (place M (bAt cb ex mb pb xb db)) (byteArray blob))
    (pl : place.Placed)
    (hent : ∀ ch i, host_loop.entry pl ch i ⦃ e => e.bv = (place M (bAt cb ex 0 0 0 0)).entry ch i.val ⦄)
    (hdj : (placedOf pl).djump = M.djump.map (Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0)))
    (hca : (placedOf pl).call = Refines.JamRecompArm64.abs (bAt cb ex 0 0 0 0) M.stubs.call)
    (prog : Option jam_pvm.program.Program)
    (hprog : ∀ P, prog = some P →
      PVM.Blob.parse? (byteArray blob) = some (programOf P) ∧ (programOf P).vBlob = true)
    (hnone : prog = none → ∀ i g ch ω μ h,
      (PVM.psi (byteArray blob) i g ch ω μ).status ≠ .host h)
    (h64 : 2 ^ 32 < Usize.max) :
    ∀ (n : Nat) (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (c : C)
      (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory) (x : H),
      P c → InvBelow Inv x gas.val → nativeRel mem μ →
      PVM.runMeasure (byteArray blob) i.val (UInt64.ofNat gas.val) ch < n →
      host_loop.run CallI hi prog pl c ctx mem i gas ch regs x ⦃ r =>
        statusOf r.1.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).status ∧
        r.1.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).pc ∧
        r.1.2.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).gas.toNat ∧
        r.1.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).charged ∧
        regsOf r.2.2.2.2.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).regs ∧
        r.2.2.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).ctx ∧
        nativeRel r.2.2.2.1 (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
          (regsOf regs) μ f x).mem ∧ InvBelow Inv r.2.2.2.2.2 r.1.2.2.1.val ⦄ := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i gas ch regs c ctx mem μ x hPc hx hμ hm
    rw [run_unfold]
    rw [Spec.Pvm.PsiH.psiHStar_eq _ _ _ _ _ _ f hf x]
    step with call_once_spec T CallI M cb ex P hcall _ hsim pl hent hdj hca c hPc ctx mem μ i gas ch
      regs hμ as ⟨res, c1, ctx1, mem1, regs1, hs, hpc, hg, hch, hregs, hmem, hP1⟩
    obtain ⟨st, pc, g, ch'⟩ := res
    simp only [Aeneas.Std.uncurry] at *
    have hmeasR := hm
    have hgle := Spec.Pvm.PsiH.psi_gas_le (byteArray blob) i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ
    rw [Refines.JamPvm.uint64_ofNat_toNat] at hgle
    generalize hR : PVM.psi (byteArray blob) i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ = R
      at hs hpc hg hch hregs hmem hgle ⊢
    subst hch
    cases st with
    | Host h =>
      have hRs : R.status = .host (UInt64.ofNat h.val) := by rw [← hs]; rfl
      have hpsi : (PVM.psi (byteArray blob) i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ).status =
          .host (UInt64.ofNat h.val) := by rw [hR]; exact hRs
      rw [hRs]
      simp only []
      rw [Refines.JamPvm.uint64_ofNat_toNat h]
      cases prog with
      | none => exact absurd hpsi (hnone rfl _ _ _ _ _ _)
      | some P =>
        obtain ⟨hparse, hvb⟩ := hprog P rfl
        simp only []
        have hRg : R.gas = UInt64.ofNat g.val := (Refines.JamPvm.uint64_eq_ofNat hg).symm
        rw [hRg, ← hregs]
        have hxg : Inv x g.val := hx g.val (by rw [hg]; exact hgle)
        step with hhost x h g regs1 mem1 R.mem hxg hmem as ⟨res2, host1, regs2, mem2, hY1, hY2, hY3, hY4, hY5, hY6⟩
        obtain ⟨hs2, g2⟩ := res2
        simp only [Aeneas.Std.uncurry] at *
        generalize hY : f h.val (UInt64.ofNat g.val) (regsOf regs1) R.mem x = Y at *
        cases hs2 with
        | Cont =>
          have hYs : Y.status = .cont := by rw [← hY1]; rfl
          rw [hYs]
          simp only []
          have hpcR : R.pc < (programOf P).code.size := by
            have := Spec.Pvm.PsiH.psi_host_pc_lt hparse _ _ _ _ _ _ _ (Nat.lt_succ_self _) hpsi
            rw [hR] at this; exact this
          have hsz := Spec.Pvm.PsiH.parse_code_le hparse
          have hlen : P.code.length = (programOf P).code.size := by simp
          have hpcv : pc.val = R.pc := hpc
          have hNb : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
            rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.Usize_numBits_eq, h']
          step as ⟨i1, hi1⟩
          have hi1v : i1.val = R.pc := by
            rw [hi1, UScalar.cast_val_eq, hpcv]; exact Nat.mod_eq_of_lt (by omega)
          have hb := (Refines.JamPvm.psi_bounds_of_size P (by omega) h64).2.2 i1 (by omega)
          step with Refines.JamPvm.next_spec P i1 hb as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          have hi2lt : i2.val < 2 ^ 64 := by
            have h1 := i2.hBounds
            have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
              rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.Usize_numBits_eq, h']
            exact Nat.lt_of_lt_of_le h1 h2
          have hi3v : i3.val = PVM.blobNext (byteArray blob) R.pc := by
            rw [hi3, UScalar.cast_val_eq, Spec.Pvm.PsiH.blobNext_of_parse hparse, ← hi1v, ← hi2,
              show UScalarTy.U64.numBits = 64 from rfl]
            exact Nat.mod_eq_of_lt hi2lt
          have hg2 : UInt64.ofNat g2.val = Y.gas := Refines.JamPvm.uint64_eq_ofNat hY2
          have hmeas : PVM.runMeasure (byteArray blob) i3.val (UInt64.ofNat g2.val) R.charged < n := by
            have hYg : Y.gas.toNat ≤ R.gas.toNat := by rw [← hY, hRg]; exact hf _ _ _ _ _
            have := Spec.Pvm.PsiH.host_measure_lt hpsi (g' := Y.gas) (by rw [hR]; exact hYg)
            rw [hR] at this
            rw [hi3v, hg2]
            omega
          subst hY3
          have key := ih i3 g2 R.charged regs2 c1 ctx1 mem2 Y.mem Y.ctx hP1 hY6 hY5 hmeas
          rw [hi3v, hg2, hY4] at key
          exact key
        | Panic =>
          have hYs : Y.status = .panic := by rw [← hY1]; rfl
          rw [hYs]
          simp only [WP.spec_ok, statusOf, Spec.Pvm.PsiH.toStatus_panic]
          exact ⟨trivial, hpc, hY2, trivial, hY4, hY3, hY5, hY6⟩
        | Oog =>
          have hYs : Y.status = .oog := by rw [← hY1]; rfl
          rw [hYs]
          simp only [WP.spec_ok, statusOf, Spec.Pvm.PsiH.toStatus_oog]
          exact ⟨trivial, hpc, hY2, trivial, hY4, hY3, hY5, hY6⟩
    | _ =>
      rw [← hs]
      simp only [WP.spec_ok, statusOf]
      exact ⟨trivial, hpc, hg, trivial, hregs, trivial, hmem, hx.mono (by rw [hg]; exact hgle)⟩

/-! ## The theorem -/

/-- **`psi_h_native_spec_inv`**: `psi_h_native_spec` for a handler refining `f` only on states
    satisfying `Inv` at the call's gas and keeping it (`HostRefinesWithInv`), from a state satisfying
    `Inv` at the initial gas and below; the final handler state satisfies `Inv` at its remaining gas
    and below. -/
theorem psi_h_native_spec_inv {C H : Type} (callI : host_loop.Call C)
    (m : jam_recomp_arm64.module.Module) (cb ex : U64) (pl : place.Placed)
    (hpl : place.place_code m cb ex = ok (some pl)) (P : C → Prop)
    (hcall : NativeCallAt T (moduleOf m) cb.bv ex.bv callI P)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (Inv : H → Nat → Prop) (hhost : HostRefinesWithInv hi nativeRel Inv f) (blob : Slice U8)
    (hsim : ∀ mb pb xb db, BasesOK (moduleOf m) (bAt cb.bv ex.bv mb pb xb db) →
      CallSimulation T (Refines.JamRecompArm64.place (moduleOf m) (bAt cb.bv ex.bv mb pb xb db))
        (byteArray blob))
    (c : C) (hP : P c) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory) (hμ : nativeRel mem μ)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (x : H) (hx : InvBelow Inv x gas.val)
    (h64 : 2 ^ 32 < Usize.max) :
    host_loop.psi_h_native callI hi blob pl c ctx mem i gas ch regs x ⦃ r =>
      statusOf r.1.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).status ∧
      r.1.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).pc ∧
      r.1.2.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).gas.toNat ∧
      r.1.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).charged ∧
      regsOf r.2.2.2.2.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).regs ∧
      r.2.2.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).ctx ∧
      nativeRel r.2.2.2.1 (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).mem ∧ InvBelow Inv r.2.2.2.2.2 r.1.2.2.1.val ⦄ := by
  have hps := place_code_spec m cb ex
  rw [hpl, WP.spec_ok] at hps
  obtain ⟨-, hdj, hL, hC, hPn, hca⟩ := hps
  have hent := entry_spec pl m _ hL hC hPn
  unfold host_loop.psi_h_native
  step with Refines.JamPvmBlob.parse_spec blob as ⟨o, ho⟩
  have noHost : (∀ P, PVM.Blob.parse? (byteArray blob) = some P → P.vBlob = false) →
      ∀ i g ch ω μ h, (PVM.psi (byteArray blob) i g ch ω μ).status ≠ .host h := by
    intro hno i g ch ω μ h hs
    obtain ⟨P, hP, hv⟩ := Spec.Pvm.PsiH.psi_host_parse _ _ _ _ _ _ h (Nat.lt_succ_self _) hs
    rw [hno P hP] at hv; cases hv
  cases o with
  | none =>
    simp only []
    exact run_aux T callI (moduleOf m) cb.bv ex.bv P hcall hi f hf Inv hhost blob hsim pl hent hdj hca none (fun _ h => by cases h)
      (fun _ => noHost (fun P hP => by rw [← ho] at hP; cases hP)) h64 _ i gas ch regs c ctx mem μ x hP hx hμ
      (Nat.lt_succ_self _)
  | some pb =>
    dsimp only
    step with Refines.JamPvm.as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP' := Refines.JamPvm.programOf_as_program prog pb h1 h2 h3
    have hparse : PVM.Blob.parse? (byteArray blob) = some (programOf prog) := by
      rw [← ho, hP']; rfl
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · rename_i hvb1
      exact run_aux T callI (moduleOf m) cb.bv ex.bv P hcall hi f hf Inv hhost blob hsim pl hent hdj hca (some prog)
        (fun P h => by cases h; exact ⟨hparse, by rw [← hvb, hvb1]⟩) (fun h => by cases h) h64 _
        i gas ch regs c ctx mem μ x hP hx hμ (Nat.lt_succ_self _)
    · rename_i hvb1
      exact run_aux T callI (moduleOf m) cb.bv ex.bv P hcall hi f hf Inv hhost blob hsim pl hent hdj hca none (fun _ h => by cases h)
        (fun _ => noHost (fun P hP' => by
          rw [hparse] at hP'; cases hP'; rw [← hvb]; simpa using hvb1)) h64 _ i gas ch regs c ctx mem
        μ x hP hx hμ (Nat.lt_succ_self _)

/-- **`psi_h_native_spec`** (target-generic). For a module whose code is installed at code base
    `cb` with return address `ex`, which `place_code` accepts (`hpl`), whose placement at every
    data bases `BasesOK` accepts simulates Ψ (`hsim`, from `arm64_compile_correct'` on ARM64), any
    native call meeting the trusted `NativeCallAt` (H6) from a runtime state in its invariant, any
    host-call handler refining a jam-lean handler `f` over the native memory (`HostRefinesWith`, H7)
    that never adds gas, and native memory representing μ: `psi_h_native` returns jam-lean's
    Ψ*_H. Status, index, gas, charged flag, registers and handler context are equal (the index fits
    the context block's word: Ψ*_H's ı is at most 2^25, `Spec.Pvm.PsiH.psiHStar_pc_le`). The native memory represents Ψ*_H's memory
    (`nativeRel`, GP's equality of RAM on 2^32). -/
theorem psi_h_native_spec {C H : Type} (callI : host_loop.Call C)
    (m : jam_recomp_arm64.module.Module) (cb ex : U64) (pl : place.Placed)
    (hpl : place.place_code m cb ex = ok (some pl)) (P : C → Prop)
    (hcall : NativeCallAt T (moduleOf m) cb.bv ex.bv callI P)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (hhost : HostRefinesWith hi nativeRel f) (blob : Slice U8)
    (hsim : ∀ mb pb xb db, BasesOK (moduleOf m) (bAt cb.bv ex.bv mb pb xb db) →
      CallSimulation T (Refines.JamRecompArm64.place (moduleOf m) (bAt cb.bv ex.bv mb pb xb db))
        (byteArray blob))
    (c : C) (hP : P c) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory) (hμ : nativeRel mem μ)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (x : H) (h64 : 2 ^ 32 < Usize.max) :
    host_loop.psi_h_native callI hi blob pl c ctx mem i gas ch regs x ⦃ r =>
      statusOf r.1.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).status ∧
      r.1.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).pc ∧
      r.1.2.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).gas.toNat ∧
      r.1.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).charged ∧
      regsOf r.2.2.2.2.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).regs ∧
      r.2.2.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).ctx ∧
      nativeRel r.2.2.2.1 (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).mem ⦄ :=
  WP.spec_mono (psi_h_native_spec_inv T callI m cb ex pl hpl P hcall hi f hf (fun _ _ => True)
    (hostRefinesWithInv_true hhost) blob hsim c hP ctx mem μ hμ i gas ch regs x (fun _ _ => trivial) h64)
    fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1⟩

end Refines.JamRecompRt
