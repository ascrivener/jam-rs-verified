import Refines.JamPvm.PsiH
import Refines.JamPvm.Init
import Bridge.JamPvm.PsiM
import Spec.JamPvm.PsiM

/-! # The Rust argument invocation refines jam-lean's $\Psi_M$ (GP v0.8.1 §A.8)

`crates/jam-pvm/src/psi_m.rs` against jam-lean's `PVM.psiM`, for every Rust host-call handler that
refines a jam-lean handler which does not add gas (the hypotheses of `psi_h_spec`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

theorem page_size_u64 : (UScalar.cast .U64 memory.PAGE_SIZE).val = 4096 := by
  simp [memory.PAGE_SIZE, UScalar.cast_val_eq]

/-- The page loop of `range_readable`: pages `k … last` are all readable. Over any memory meeting
    the `Mem` contract (`MemOK`) through `R`. -/
theorem range_readable_loop_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (page last k : U64)
    (hp : page.val = 4096) (hlast : last.val < 2 ^ 20) :
    psi_m.range_readable_loop inst m page last k ⦃ r =>
      r = (List.range (last.val + 1 - k.val)).all
        (fun j => μ.readable ((k.val + j) * 4096)) ⦄ := by
  unfold psi_m.range_readable_loop
  split
  · rename_i hk
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with hok.2.1 m μ i1 hR as ⟨b, hb⟩
    have hi1v : i1.val = k.val * 4096 := by
      rw [hi1, UScalar.cast_val_eq, hi, hp]; simp only [UScalarTy.numBits]
      apply Nat.mod_eq_of_lt; scalar_tac
    have hsplit : last.val + 1 - k.val = (last.val - k.val) + 1 := by scalar_tac
    rw [hsplit, List.range_succ_eq_map, List.all_cons, List.all_map]
    simp only [Nat.add_zero, Function.comp_def]
    split
    · rename_i hb1
      step as ⟨k1, hk1⟩
      have := range_readable_loop_spec inst R hok m μ hR page last k1 hp hlast
      have hread : μ.readable (k.val * 4096) = true := by rw [← hi1v, ← hb, hb1]
      rw [hread, Bool.true_and]
      refine WP.spec_mono this ?_
      intro r hr
      rw [hr]
      have : last.val + 1 - k1.val = last.val - k.val := by scalar_tac
      rw [this, hk1]
      apply congrArg (List.all _); funext j
      rw [show k.val + 1 + j = k.val + j.succ by omega]
    · rename_i hb1
      simp only [WP.spec_ok]
      have hread : μ.readable (k.val * 4096) = false := by
        rw [← hi1v, ← hb]; simpa using hb1
      rw [hread, Bool.false_and]
  · rename_i hk
    simp only [WP.spec_ok]
    have : last.val + 1 - k.val = 0 := by scalar_tac
    rw [this]; rfl
termination_by last.val + 1 - k.val
decreasing_by scalar_decr_tac

/-- $\mathbb{N}_{a \dots+n} \subseteq \mathbb{V}_\mu$, over any memory meeting `MemOK` through `R`. -/
theorem range_readable_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a n : U64) :
    psi_m.range_readable inst m a n ⦃ r => r = μ.rangeReadable a.val n.val ⦄ := by
  unfold psi_m.range_readable
  rw [Spec.Pvm.PsiM.rangeReadable_eq]
  split
  · rename_i h0
    have : n.val = 0 := by scalar_tac
    simp [this]
  · rename_i h0
    have hn0 : (n.val == 0) = false := by simp; scalar_tac
    rw [hn0, Bool.false_or]
    step as ⟨t, ht⟩
    have ht' : t.val = 2 ^ 32 := by rw [ht]; simp [U64.size, U64.numBits]
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      have : decide (a.val + n.val ≤ 2 ^ 32) = false := by simp only [decide_eq_false_iff_not]; scalar_tac
      rw [this, Bool.false_and]
    · rename_i hgt
      step as ⟨i1, hi1⟩
      split
      · rename_i hn
        simp only [WP.spec_ok]
        have : decide (a.val + n.val ≤ 2 ^ 32) = false := by
          simp only [decide_eq_false_iff_not]; scalar_tac
        rw [this, Bool.false_and]
      · rename_i hn
        have hfit : a.val + n.val ≤ 2 ^ 32 := by scalar_tac
        simp only [hfit, decide_true, Bool.true_and]
        step as ⟨page, hpage⟩
        have hp : page.val = 4096 := by rw [hpage]; exact page_size_u64
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨last, hlast⟩
        step as ⟨k, hk⟩
        have hl : last.val = (a.val + n.val - 1) / 4096 := by rw [hlast, hi3, hi2, hp]
        have hkv : k.val = a.val / 4096 := by rw [hk, hp]
        have hl20 : last.val < 2 ^ 20 := by rw [hl]; omega
        refine WP.spec_mono (range_readable_loop_spec inst R hok m μ hR page last k hp hl20) ?_
        intro r hr
        rw [hr, hl, hkv]

/-- jam-lean's $\Psi_M$ on the images of the Rust arguments. -/
abbrev psiMOf {H : Type} (f : PVM.HostFn H) (b : Slice U8) (i : Usize) (gas : U64) (a : Slice U8)
    (x : H) : Nat × PVM.InvOutput × H :=
  PVM.psiM (byteArray b) i.val (UInt64.ofNat gas.val) (byteArray a) f x

/-- $\Psi_M$ under a handler invariant: as `psi_m_spec`, for a handler that refines `f` on states
    satisfying `Inv` at the call's gas and keeps it (`HostRefinesInv`), from a state satisfying `Inv`
    at the initial gas and below; the final handler state satisfies `Inv` at the remaining gas
    (the initial gas less the gas used) and below. -/
theorem psi_m_spec_inv {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesInv inst Inv f)
    (b a : Slice U8) (i : Usize) (gas : U64) (x : H) (hx : InvBelow Inv x gas.val)
    (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m inst b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
      r.2 = (psiMOf f b i gas a x).2.2 ∧ InvBelow Inv r.2 (gas.val - r.1.1.val) ⦄ := by
  unfold psi_m.psi_m
  simp only [psiMOf]
  rw [Spec.Pvm.PsiM.psiM_eq]
  step with Refines.JamPvmInit.standard_init_spec b a as ⟨o, ho, hinv⟩
  cases o with
  | none =>
    rw [← ho]
    simpa [invOutputOf] using hx
  | some t =>
    obtain ⟨p, regs, mem⟩ := t
    simp only [Option.map_some] at ho
    rw [← ho]
    dsimp only
    have hinvm : MemInv mem := hinv _ rfl
    step with psi_h_spec_inv inst f hf Inv hhost (alloc.vec.Vec.deref p) i gas regs mem x hx h64 hinvm
    rename_i regs1 mem1 host1
    obtain ⟨s1, pc, g, ch⟩ := r
    simp only at r_post r_post1 r_post2 r_post3
    show WP.spec (Std.bind (if gas ≥ g then gas - g else ok 0#u64) _) _
    simp only [psiHOf] at *
    generalize hR : PVM.psiH (byteArray p.deref) i.val (UInt64.ofNat gas.val) (regsOf regs)
      (memoryOf mem) f x = R at *
    have hu : (if gas ≥ g then gas - g else ok 0#u64 : Result U64) ⦃ u => u.val = gas.val - g.val ⦄ := by
      split
      · step*
      · simp only [WP.spec_ok]; scalar_tac
    step with hu as ⟨u, hu'⟩
    rw [Spec.Pvm.PsiM.invocationResult_eq]
    have hgas : (UInt64.ofNat gas.val).toNat - R.gas.toNat = u.val := by
      rw [uint64_ofNat_toNat, hu', ← r_post2]
    have hctx : host1 = R.ctx := by assumption
    have hinv1 : MemInv mem1 := by assumption
    have hxi : InvBelow Inv host1 (gas.val - u.val) :=
      (by assumption : InvBelow Inv host1 g.val).mono (by rw [hu']; omega)
    cases s1
    case Halt =>
      have hs : R.status = .halt := by rw [← r_post]; rfl
      simp only [hs]
      step as ⟨ad, had⟩
      step as ⟨n, hn⟩
      have hreg : ∀ k : Fin 13, ((regsOf regs1).get k).toNat = (regs1.val[k.val]'(by simp)).val := by
        intro k; rw [Spec.Pvm.regs_get_eq]; simp [regsOf]
      have had' : (R.regs.get 7).toNat = ad.val := by rw [← r_post4, hreg 7, had]; rfl
      have hn' : (R.regs.get 8).toNat = n.val := by rw [← r_post4, hreg 8, hn]; rfl
      rw [had', hn', ← r_post5]
      step with range_readable_spec _ memRel memory_memOK mem1 (memoryOf mem1) ⟨hinv1, rfl⟩ ad n
        as ⟨b1, hb1⟩
      split
      · rename_i hb2
        have hrr : (memoryOf mem1).rangeReadable ad.val n.val = true := by rw [← hb1, hb2]
        simp only [hrr, ite_true]
        have hrr' := hrr
        rw [Spec.Pvm.PsiM.rangeReadable_eq] at hrr'
        have hcase : n.val = 0 ∨ ad.val + n.val ≤ 2 ^ 32 := by
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hrr'
          rcases hrr' with h | ⟨h, _⟩ <;> [left; right] <;> assumption
        have hnU : n.val ≤ Usize.max := by rcases hcase with h | h <;> omega
        step as ⟨i1, hi1⟩
        step with UScalar.cast_inBounds_spec as ⟨i2, hi2⟩
        step with mem_read_n_spec _ memRel memory_memOK mem1 (memoryOf mem1) ⟨hinv1, rfl⟩ i1 i2
          (alloc.vec.Vec.new U8) (by simp; omega) as ⟨out, hout⟩
        refine ⟨hgas.symm, ?_, hctx, hxi⟩
        have hread : (memoryOf mem1).readN i1.val i2.val = (memoryOf mem1).readN ad.val n.val := by
          by_cases hn0 : n.val = 0
          · rw [hi2, hn0, Spec.Pvm.readN_zero, Spec.Pvm.readN_zero]
          · have h : ad.val + n.val ≤ 2 ^ 32 := hcase.resolve_left hn0
            have : i1.val = ad.val := by
              rw [hi1, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
              apply Nat.mod_eq_of_lt; omega
            rw [this, hi2]
        have hout' : out.val.map byte = (memoryOf mem1).readN i1.val i2.val := by
          simpa [alloc.vec.Vec.new] using hout
        simp only [invOutputOf, byteArray, alloc.vec.Vec.deref, PVM.InvOutput.ok.injEq]
        rw [← hread, ← hout']
        simp [Slice.from_val, byte]
      · rename_i hb2
        have hrr : (memoryOf mem1).rangeReadable ad.val n.val = false := by rw [← hb1]; simpa using hb2
        simp only [hrr, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨hgas.symm, ?_, hctx, hxi⟩
        simp [invOutputOf, byteArray, alloc.vec.Vec.deref, alloc.vec.Vec.new]
        rfl
    case Oog =>
      have hs : R.status = .oog := by rw [← r_post]; rfl
      simp only [hs, WP.spec_ok]
      exact ⟨hgas.symm, rfl, hctx, hxi⟩
    all_goals
      rw [← r_post]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hgas.symm, rfl, hctx, hxi⟩

/-- $\Psi_M$ (GP v0.8.1 §A.8). For a Rust handler `inst` that refines a jam-lean handler `f` (`hhost`)
    which never returns more gas than it was given (`hf`), `psi_m` returns without panicking, so it
    terminates, and its gas used, output and final handler state are jam-lean's `psiM`. The only
    other hypothesis is `h64`. -/
theorem psi_m_spec {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (hhost : HostRefines inst f) (b a : Slice U8) (i : Usize) (gas : U64)
    (x : H) (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m inst b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
      r.2 = (psiMOf f b i gas a x).2.2 ⦄ :=
  WP.spec_mono (psi_m_spec_inv inst f hf (fun _ _ => True) (hostRefinesInv_true hhost) b a i gas x
    (fun _ _ => trivial) h64) fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩

/-! ## Satisfiability witnesses -/

/-- `psi_m_spec` applied to `NullHost` (which refines `nullHostFn`): the theorem is not vacuous. -/
theorem psi_m_null (b a : Slice U8) (i : Usize) (gas : U64) (x : psi_h.NullHost)
    (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m (psi_h.NullHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf nullHostFn b i gas a x).1 ∧
      invOutputOf r.1.2 = (psiMOf nullHostFn b i gas a x).2.1 ∧
      r.2 = (psiMOf nullHostFn b i gas a x).2.2 ⦄ :=
  psi_m_spec _ _ nullHostFn_gasNonIncreasing null_host_refines b a i gas x h64

/-- `psi_m_spec` applied to `PanicHost` (which refines `panicHostFn`). -/
theorem psi_m_panic (b a : Slice U8) (i : Usize) (gas : U64) (x : psi_h.PanicHost)
    (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m (psi_h.PanicHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) b i gas a x ⦃ r =>
      r.1.1.val = (psiMOf panicHostFn b i gas a x).1 ∧
      invOutputOf r.1.2 = (psiMOf panicHostFn b i gas a x).2.1 ∧
      r.2 = (psiMOf panicHostFn b i gas a x).2.2 ⦄ :=
  psi_m_spec _ _ panicHostFn_gasNonIncreasing panic_host_refines b a i gas x h64

end Refines.JamPvm
