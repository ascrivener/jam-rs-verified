import Refines.JamRecompRt.HostLoop
import Refines.JamPvm.PsiM

/-! # Ψ_M on the native runtime refines jam-lean's $\Psi_M$ (piece 4, part 3)

`psi_m_native_spec`: `crates/jam-recomp-rt/src/psi_m.rs` against jam-lean's `PVM.psiM`. Standard
program initialization $Y$ writes μ into fresh native buffers (`standard_init_into_spec` with
`native_memOK`), the blob is compiled, the trusted runtime installs the code (`NativeRuntime′`),
`place_code` computes the absolute addresses, and the native host loop runs from ϱ̃ = ⊥
(`psi_h_native_spec`). The result $R$ reads the native memory through the `Mem` trait.

Hypotheses: the trusted `NativeRuntime′` (H6) about the runtime, the compiler's guarantee
(`hcomp`: module sizes and `CallSimulation` at every accepted placement; on ARM64 from
`arm64_compile_correct'`, `compile_code4` and `compile_size`), a handler refining a jam-lean
handler over the native memory that never adds gas (H7), and `h64`. -/

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Pvm Bridge.Recomp Bridge.RecompRt
open RecompilerCore Refines.JamRecompArm64 Refines.JamPvm

variable (T : Target)

/-- The modules `NativeRuntime′` speaks about: code a whole number of 4-byte words, under 2^62
    bytes, and a djump table under 2^58 entries. Every compiled module meets it (`compile_code4`,
    `compile_size`: under 2^51 bytes and 2^24 entries). It only narrows the trusted clause: no
    bases fit a module whose code and tables together exceed the 64-bit address space. -/
def ModOK (M : ModuleL) : Prop :=
  M.code.length % 4 = 0 ∧ M.code.length < 2 ^ 62 ∧ M.djump.length < 2 ^ 58

/-- **`NativeRuntime′`** (H6, trusted): for every runtime state and every module `m` that the
    proved compiler returned for some blob (`compile blob = ok m`) and that meets `ModOK`,
    installing `m`'s code returns a code base and a return address that pass the code-only
    checks (`CodeOK`: the code does not wrap around 2^64 and the return address, the trampoline's
    label, lies outside it), and a runtime state in some invariant `P` under which the native calls
    into `m` at that code base behave as the model (`NativeCallAt`). `install` chooses the code
    base and return address only; the data bases are the buffers' actual addresses at each call. -/
def NativeRuntime' {R : Type} (rt : psi_m.Runtime R) : Prop :=
  ∀ (c : R) (code : Slice U8) (m : jam_recomp_arm64.module.Module) (blob : Slice U8),
    jam_recomp_arm64.compile.compile blob = ok m →
    code.val.map (·.bv) = (moduleOf m).code → ModOK (moduleOf m) →
    rt.install c code ⦃ r => CodeOK (moduleOf m) r.1.1.bv r.1.2.bv ∧
      ∃ P : R → Prop, P r.2 ∧ NativeCallAt T (moduleOf m) r.1.1.bv r.1.2.bv rt.host_loopCallInst P ⦄

/-- What the compiler guarantees for one target: every compiled module meets `ModOK` and, placed at
    any bases `BasesOK` accepts, simulates `PVM.psi` (`CallSimulation`). -/
def CompilerOK : Prop :=
  ∀ blob : Slice U8, jam_recomp_arm64.compile.compile blob ⦃ m => ModOK (moduleOf m) ∧
    ∀ b, BasesOK (moduleOf m) b → CallSimulation T (place (moduleOf m) b) (byteArray blob) ⦄

/-- **`psi_m_native_spec_inv`**: `psi_m_native_spec` for a handler refining `f` only on states
    satisfying `Inv` at the call's gas and keeping it (`HostRefinesWithInv`), from a state satisfying
    `Inv` at the initial gas and below; the final handler state satisfies `Inv` at the remaining gas
    (the initial gas less the gas used) and below. -/
theorem psi_m_native_spec_inv {R H : Type} (rtI : psi_m.Runtime R) (hrt : NativeRuntime' T rtI)
    (hcomp : CompilerOK T) (inst : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesWithInv inst nativeRel Inv f)
    (rt : R) (b a : Slice U8) (i : Usize) (gas : U64) (x : H) (hx : InvBelow Inv x gas.val)
    (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m_native rtI inst rt b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
      r.2.2 = (psiMOf f b i gas a x).2.2 ∧ InvBelow Inv r.2.2 (gas.val - r.1.1.val) ⦄ := by
  unfold psi_m.psi_m_native
  simp only [psiMOf]
  rw [Spec.Pvm.PsiM.psiM_eq]
  step with new_spec h64 as ⟨mem, hmem⟩
  step with Refines.JamPvmInit.standard_init_into_spec _ nativeRel native_memOK b a mem hmem
    as ⟨o, mem1, ho, hR⟩
  cases o with
  | none =>
    have hY : PVM.standardInit (byteArray b) (byteArray a) = none := by
      cases h : PVM.standardInit (byteArray b) (byteArray a) <;> simp_all
    rw [hY]
    simpa [invOutputOf] using hx
  | some t =>
    obtain ⟨p, regs⟩ := t
    obtain ⟨⟨p', ω, μ⟩, hY, hmap⟩ := Option.map_eq_some_iff.mp ho.symm
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hμ := hR _ (by rw [hY]; rfl)
    rw [hY]
    dsimp only
    have hc' : jam_recomp_arm64.compile.compile (alloc.vec.Vec.deref p) ⦃ m =>
        jam_recomp_arm64.compile.compile (alloc.vec.Vec.deref p) = ok m ∧ ModOK (moduleOf m) ∧
          ∀ b, BasesOK (moduleOf m) b →
            CallSimulation T (place (moduleOf m) b) (byteArray (alloc.vec.Vec.deref p)) ⦄ := by
      obtain ⟨m0, hm0, hpost⟩ := spec_eq_ok (hcomp (alloc.vec.Vec.deref p))
      rw [hm0, WP.spec_ok]
      exact ⟨rfl, hpost⟩
    step with hc' as ⟨m, hm, hmOK, hsim⟩
    obtain ⟨res1, hres1, hcode, P, hP, hcall⟩ := spec_eq_ok
      (hrt rt (alloc.vec.Vec.deref m.code) m (alloc.vec.Vec.deref p) hm
        (by simp [moduleOf, alloc.vec.Vec.deref]) hmOK)
    obtain ⟨⟨cb, ex⟩, rt1⟩ := res1
    rw [hres1]
    simp only [bind_ok, Aeneas.Std.uncurry] at *
    obtain ⟨o1, hpl, ho1⟩ := spec_eq_ok (place_code_spec m cb ex)
    rw [hpl]
    cases o1 with
    | none => exact absurd hcode ho1
    | some pl =>
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = i.val := by
        have hU := Refines.JamRecompArm64.Lay.usize_max_eq h64
        have hi : i.val ≤ Usize.max := by scalar_tac
        rw [hi1, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        apply Nat.mod_eq_of_lt; omega
      step with psi_h_native_spec_inv T rtI.host_loopCallInst m cb ex pl hpl P hcall inst f hf Inv hhost
          (alloc.vec.Vec.deref p) (fun mb pb xb db hb => hsim _ hb) rt1 hP _ mem1 μ hμ i1 gas false
          regs x hx h64
        as ⟨res2, rt2, ctx2, mem2, regs1, host1, hs, hpc2, hg, hch2, hregs, hctx, hmem2, hxi⟩
      obtain ⟨s1, pc, g, ch⟩ := res2
      simp only [Aeneas.Std.uncurry] at *
      rw [hi1v] at hs hg hregs hctx hmem2
      rw [Spec.Pvm.PsiH.psiH_eq]
      generalize hRr : PVM.psiHStar (byteArray (alloc.vec.Vec.deref p)) i.val (UInt64.ofNat gas.val)
        false (regsOf regs) μ f x = Rr at *
      have hu : (if gas ≥ g then gas - g else ok 0#u64 : Result U64) ⦃ u => u.val = gas.val - g.val ⦄ := by
        split
        · step*
        · simp only [WP.spec_ok]; scalar_tac
      step with hu as ⟨u, hu'⟩
      replace hxi : InvBelow Inv host1 (gas.val - u.val) := hxi.mono (by rw [hu']; omega)
      rw [Spec.Pvm.PsiM.invocationResult_eq]
      have hgas : (UInt64.ofNat gas.val).toNat - Rr.gas.toNat = u.val := by
        rw [uint64_ofNat_toNat, hu', hg]
      cases s1
      case Halt =>
        have hs' : Rr.status = .halt := by rw [← hs]; rfl
        simp only [hs']
        step as ⟨ad, had⟩
        step as ⟨n, hn⟩
        have hreg : ∀ k : Fin 13, ((regsOf regs1).get k).toNat = (regs1.val[k.val]'(by simp)).val := by
          intro k; rw [Spec.Pvm.regs_get_eq]; simp [regsOf]
        have had' : (Rr.regs.get 7).toNat = ad.val := by rw [← hregs, hreg 7, had]; rfl
        have hn' : (Rr.regs.get 8).toNat = n.val := by rw [← hregs, hreg 8, hn]; rfl
        rw [had', hn']
        step with range_readable_spec _ nativeRel native_memOK mem2 Rr.mem hmem2 ad n as ⟨b1, hb1⟩
        split
        · rename_i hb2
          have hrr : Rr.mem.rangeReadable ad.val n.val = true := by rw [← hb1, hb2]
          simp only [hrr, ite_true]
          have hrr' := hrr
          rw [Spec.Pvm.PsiM.rangeReadable_eq] at hrr'
          have hcase : n.val = 0 ∨ ad.val + n.val ≤ 2 ^ 32 := by
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hrr'
            rcases hrr' with h | ⟨h, _⟩ <;> [left; right] <;> assumption
          have hnU : n.val ≤ Usize.max := by rcases hcase with h | h <;> omega
          step as ⟨i2, hi2⟩
          step with UScalar.cast_inBounds_spec as ⟨i3, hi3⟩
          step with mem_read_n_spec _ nativeRel native_memOK mem2 Rr.mem hmem2 i2 i3
            (alloc.vec.Vec.new U8) (by simp; omega) as ⟨out, hout⟩
          refine ⟨hgas.symm, ?_, hctx, hxi⟩
          have hread : Rr.mem.readN i2.val i3.val = Rr.mem.readN ad.val n.val := by
            by_cases hn0 : n.val = 0
            · rw [hi3, hn0, Spec.Pvm.readN_zero, Spec.Pvm.readN_zero]
            · have h : ad.val + n.val ≤ 2 ^ 32 := hcase.resolve_left hn0
              have : i2.val = ad.val := by
                rw [hi2, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
                apply Nat.mod_eq_of_lt; omega
              rw [this, hi3]
          have hout' : out.val.map byte = Rr.mem.readN i2.val i3.val := by
            simpa [alloc.vec.Vec.new] using hout
          simp only [invOutputOf, byteArray, alloc.vec.Vec.deref, PVM.InvOutput.ok.injEq]
          rw [← hread, ← hout']
          simp [Slice.from_val, byte]
        · rename_i hb2
          have hrr : Rr.mem.rangeReadable ad.val n.val = false := by rw [← hb1]; simpa using hb2
          simp only [hrr, Bool.false_eq_true, ite_false, WP.spec_ok]
          refine ⟨hgas.symm, ?_, hctx, hxi⟩
          simp [invOutputOf, byteArray, alloc.vec.Vec.deref, alloc.vec.Vec.new]
          rfl
      case Oog =>
        have hs' : Rr.status = .oog := by rw [← hs]; rfl
        simp only [hs', WP.spec_ok]
        exact ⟨hgas.symm, rfl, hctx, hxi⟩
      all_goals
        rw [← hs]
        simp only [statusOf, WP.spec_ok]
        exact ⟨hgas.symm, rfl, hctx, hxi⟩

/-- **`psi_m_native_spec`** (target-generic): Ψ_M on the native runtime. For a runtime meeting the
    trusted `NativeRuntime′` (H6), a target whose compiler meets `CompilerOK`, and a Rust handler
    over the native memory refining a jam-lean handler `f` (`HostRefinesWith`, H7) that never adds
    gas, `psi_m_native` returns without panicking, and its gas used, output and final handler state
    are jam-lean's `psiM`. -/
theorem psi_m_native_spec {R H : Type} (rtI : psi_m.Runtime R) (hrt : NativeRuntime' T rtI)
    (hcomp : CompilerOK T) (inst : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (hhost : HostRefinesWith inst nativeRel f) (rt : R)
    (b a : Slice U8) (i : Usize) (gas : U64) (x : H) (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m_native rtI inst rt b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
      r.2.2 = (psiMOf f b i gas a x).2.2 ⦄ :=
  WP.spec_mono (psi_m_native_spec_inv T rtI hrt hcomp inst f hf (fun _ _ => True)
    (hostRefinesWithInv_true hhost) rt b a i gas x (fun _ _ => trivial) h64) fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩

end Refines.JamRecompRt
