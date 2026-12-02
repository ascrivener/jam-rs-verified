import Refines.JamPvm.Exec
import Bridge.JamPvm.PsiH
import Spec.JamPvm.PsiH

/-! # The Rust host-call invocation refines jam-lean's $\Psi_H$ (GP v0.8.1 §A.6)

`crates/jam-pvm/src/psi_h.rs` against jam-lean's `PVM.psiHStar` and `PVM.psiH`, for every Rust
host-call handler that refines a jam-lean handler (`Bridge.Pvm.HostRefines`) which does not add gas
(jam-lean's `HostFn.GasNonIncreasing`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- jam-lean's $\Psi_H^{\ast}$ on the images of the Rust arguments. -/
abbrev psiHStarOf {H : Type} (f : PVM.HostFn H) (p : Slice U8) (i : Usize) (gas : U64) (ch : Bool)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (x : H) : PVM.HostRunResult H :=
  PVM.psiHStar (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem) f x

theorem uint64_ofNat_toNat (g : U64) : (UInt64.ofNat g.val).toNat = g.val := by
  have := g.hBounds; simp

theorem uint64_eq_ofNat {u : UInt64} {g : U64} (h : g.val = u.toNat) : UInt64.ofNat g.val = u := by
  apply UInt64.toNat_inj.mp; rw [uint64_ofNat_toNat]; exact h

/-- `psi_h_run_cached` (a loop in the Rust) unfolded once, in its recursive form: one `run_cached`,
    then on a host call that continues, `psi_h_run_cached` again from the next instruction, with the
    cache `run_cached` returned. -/
theorem psi_h_run_cached_unfold {H : Type} (inst : psi_h.Host H memory.Memory) (prog : program.Program)
    (c : alloc.vec.Vec U64) (i : Usize) (gas : U64) (charged : Bool) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (host : H) :
    psi_h.psi_h_run_cached inst prog c i gas charged regs mem host = (do
      let (((s, pc, g, ch), c1), regs1, mem1) ← exec.run_cached prog c i gas charged regs mem
      match s with
      | exec.Status.Host h =>
        let ((hs, g2), host1, regs2, mem2) ← inst.call host h g regs1 mem1
        match hs with
        | psi_h.HostStatus.Cont =>
          let i1 ← control.next prog pc
          psi_h.psi_h_run_cached inst prog c1 i1 g2 ch regs2 mem2 host1
        | psi_h.HostStatus.Panic => ok ((exec.Status.Panic, pc, g2, ch), regs2, mem2, host1)
        | psi_h.HostStatus.Oog => ok ((exec.Status.Oog, pc, g2, ch), regs2, mem2, host1)
      | _ => ok ((s, pc, g, ch), regs1, mem1, host)) := by
  simp only [psi_h.psi_h_run_cached]
  rw [psi_h.psi_h_run_cached_loop]
  obtain ⟨c, m, j⟩ := prog
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨⟨⟨s, pc, g, ch⟩, c1⟩, regs1, mem1⟩ := r
  cases s with
  | Host h =>
    show Std.bind (Std.bind (inst.call host h g regs1 mem1) _) _ =
      Std.bind (inst.call host h g regs1 mem1) _
    rw [Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun r2 => ?_)
    obtain ⟨⟨hs, g2⟩, host1, regs2, mem2⟩ := r2
    cases hs <;> simp
  | _ => simp

theorem psi_h_run_cached_aux {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesInv inst Inv f) (p : Slice U8)
    (prog : program.Program)
    (hparse : PVM.Blob.parse? (byteArray p) = some (programOf prog)) (hvb : (programOf prog).vBlob = true)
    (h64 : 2 ^ 32 < Usize.max) :
    ∀ (n : Nat) (c : alloc.vec.Vec U64) (i : Usize) (gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize)
      (mem : memory.Memory) (x : H), CacheOK prog c → InvBelow Inv x gas.val → MemInv mem →
      PVM.runMeasure (byteArray p) i.val (UInt64.ofNat gas.val) ch < n →
      psi_h.psi_h_run_cached inst prog c i gas ch regs mem x ⦃ r =>
        statusOf r.1.1 = (psiHStarOf f p i gas ch regs mem x).status ∧
        r.1.2.1.val = (psiHStarOf f p i gas ch regs mem x).pc ∧
        r.1.2.2.1.val = (psiHStarOf f p i gas ch regs mem x).gas.toNat ∧
        r.1.2.2.2 = (psiHStarOf f p i gas ch regs mem x).charged ∧
        regsOf r.2.1 = (psiHStarOf f p i gas ch regs mem x).regs ∧
        memoryOf r.2.2.1 = (psiHStarOf f p i gas ch regs mem x).mem ∧
        r.2.2.2 = (psiHStarOf f p i gas ch regs mem x).ctx ∧
        MemInv r.2.2.1 ∧ InvBelow Inv r.2.2.2 r.1.2.2.1.val ⦄ := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro c i gas ch regs mem x hcache hx hinv hm
    rw [psi_h_run_cached_unfold]
    simp only [psiHStarOf]
    rw [Spec.Pvm.PsiH.psiHStar_eq _ _ _ _ _ _ f hf x]
    have hgle := Spec.Pvm.PsiH.psi_gas_le (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs)
      (memoryOf mem)
    rw [uint64_ofNat_toNat] at hgle
    step with run_cached_spec prog (byteArray p) hparse hvb h64 regs mem hinv c hcache i gas ch
    rename_i res
    obtain ⟨⟨s, pc, g, ch'⟩, c1⟩ := res
    simp only [Aeneas.Std.uncurry] at *
    generalize hR : PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem) = R at *
    cases s with
    | Host h =>
      have hRs : R.status = .host (UInt64.ofNat h.val) := by rw [← regs1_post1]; rfl
      rw [hRs]
      simp only []
      have hht : (UInt64.ofNat h.val).toNat = h.val := uint64_ofNat_toNat h
      have hRg : R.gas = UInt64.ofNat g.val := (uint64_eq_ofNat regs1_post3).symm
      rw [hht, hRg, ← regs1_post5, ← regs1_post6]
      have hxg : Inv x g.val := hx g.val (by rw [regs1_post3]; exact hgle)
      step with hhost x h g regs1 mem1 hxg regs1_post
      generalize hY : f h.val (UInt64.ofNat g.val) (regsOf regs1) (memoryOf mem1) x = Y at *
      rename_i res2
      obtain ⟨hs, g2⟩ := res2
      dsimp only at *
      cases hs with
      | Cont =>
        have hYs : Y.status = .cont := by rw [← host1_post]; rfl
        rw [hYs]
        dsimp only
        have hpsi : (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs)
            (memoryOf mem)).status = .host (UInt64.ofNat h.val) := by rw [hR]; exact hRs
        have hpc : pc.val < (programOf prog).code.size := by
          have := Spec.Pvm.PsiH.psi_host_pc_lt hparse _ _ _ _ _ _ _ (Nat.lt_succ_self _) hpsi
          rw [hR] at this; rw [regs1_post2]; exact this
        have hsz := Spec.Pvm.PsiH.parse_code_le hparse
        have hlen : prog.code.length = (programOf prog).code.size := by simp
        have hb := (psi_bounds_of_size prog (by omega) h64).2.2 pc (by omega)
        step with next_spec prog pc hb
        rw [← Spec.Pvm.PsiH.blobNext_of_parse hparse] at i1_post
        have hg2 : UInt64.ofNat g2.val = Y.gas := uint64_eq_ofNat host1_post1
        have hmeas : PVM.runMeasure (byteArray p) i1.val (UInt64.ofNat g2.val) ch' < n := by
          have hYg : Y.gas.toNat ≤ R.gas.toNat := by
            rw [← hY, hRg]; exact hf _ _ _ _ _
          have := Spec.Pvm.PsiH.host_measure_lt hpsi (g' := Y.gas) (by rw [hR]; exact hYg)
          rw [hR] at this
          rw [i1_post, regs1_post2, hg2, regs1_post4]
          omega
        have key := ih c1 i1 g2 ch' regs2 mem2 host1 regs1_post7 host1_post6 host1_post5 hmeas
        simp only [psiHStarOf] at key
        rw [i1_post, regs1_post2, hg2, regs1_post4, host1_post3, host1_post4, host1_post2] at key
        rw [regs1_post4, host1_post2]
        exact key
      | Panic =>
        have hYs : Y.status = .panic := by rw [← host1_post]; rfl
        rw [hYs]
        simp only [WP.spec_ok, statusOf, Spec.Pvm.PsiH.toStatus_panic]
        exact ⟨trivial, regs1_post2, host1_post1, regs1_post4, host1_post3, host1_post4, host1_post2,
          host1_post5, host1_post6⟩
      | Oog =>
        have hYs : Y.status = .oog := by rw [← host1_post]; rfl
        rw [hYs]
        simp only [WP.spec_ok, statusOf, Spec.Pvm.PsiH.toStatus_oog]
        exact ⟨trivial, regs1_post2, host1_post1, regs1_post4, host1_post3, host1_post4, host1_post2,
          host1_post5, host1_post6⟩
    | _ =>
      rw [← regs1_post1]
      simp only [statusOf, WP.spec_ok]
      exact ⟨trivial, regs1_post2, regs1_post3, regs1_post4, regs1_post5, regs1_post6, trivial, regs1_post,
        hx.mono (by rw [regs1_post3]; exact hgle)⟩


/-- `psi_h_run` starts `psi_h_run_cached` from the all-zero cache, which agrees with `block_cost`
    (`cacheOK_of_replicate`), so it has `psi_h_run_cached_aux`'s post-condition. -/
theorem psi_h_run_aux {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesInv inst Inv f) (p : Slice U8)
    (prog : program.Program)
    (hparse : PVM.Blob.parse? (byteArray p) = some (programOf prog)) (hvb : (programOf prog).vBlob = true)
    (h64 : 2 ^ 32 < Usize.max) :
    ∀ (n : Nat) (i : Usize) (gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize)
      (mem : memory.Memory) (x : H), InvBelow Inv x gas.val → MemInv mem →
      PVM.runMeasure (byteArray p) i.val (UInt64.ofNat gas.val) ch < n →
      psi_h.psi_h_run inst prog i gas ch regs mem x ⦃ r =>
        statusOf r.1.1 = (psiHStarOf f p i gas ch regs mem x).status ∧
        r.1.2.1.val = (psiHStarOf f p i gas ch regs mem x).pc ∧
        r.1.2.2.1.val = (psiHStarOf f p i gas ch regs mem x).gas.toNat ∧
        r.1.2.2.2 = (psiHStarOf f p i gas ch regs mem x).charged ∧
        regsOf r.2.1 = (psiHStarOf f p i gas ch regs mem x).regs ∧
        memoryOf r.2.2.1 = (psiHStarOf f p i gas ch regs mem x).mem ∧
        r.2.2.2 = (psiHStarOf f p i gas ch regs mem x).ctx ∧
        MemInv r.2.2.1 ∧ InvBelow Inv r.2.2.2 r.1.2.2.1.val ⦄ := by
  intro n i gas ch regs mem x hx hinv hm
  unfold psi_h.psi_h_run
  step with alloc.vec.from_elem_global_spec as ⟨c, hc, hcl⟩
  exact psi_h_run_cached_aux inst f hf Inv hhost p prog hparse hvb h64 n c i gas ch regs mem x
    (cacheOK_of_replicate prog c _ hc) hx hinv hm

/-- $\Psi_H^{\ast}$ under a handler invariant: as `psi_h_star_spec`, for a handler that refines `f`
    on states satisfying `Inv` and keeps `Inv` (`HostRefinesInv`), from a state satisfying `Inv`.
    The final handler state satisfies `Inv` at its remaining gas and below. -/
theorem psi_h_star_spec_inv {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesInv inst Inv f)
    (p : Slice U8) (i : Usize) (gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : H) (hx : InvBelow Inv x gas.val) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h_star inst p i gas ch regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHStarOf f p i gas ch regs mem x).status ∧
      r.1.2.1.val = (psiHStarOf f p i gas ch regs mem x).pc ∧
      r.1.2.2.1.val = (psiHStarOf f p i gas ch regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHStarOf f p i gas ch regs mem x).charged ∧
      regsOf r.2.1 = (psiHStarOf f p i gas ch regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHStarOf f p i gas ch regs mem x).mem ∧
      r.2.2.2 = (psiHStarOf f p i gas ch regs mem x).ctx ∧
      MemInv r.2.2.1 ∧ InvBelow Inv r.2.2.2 r.1.2.2.1.val ⦄ := by
  -- Without a host call (the blob fails to parse or 𝔳_blob), Ψ_H is Ψ.
  unfold psi_h.psi_h_star
  step with Refines.JamPvmBlob.parse_spec p as ⟨o, ho⟩
  have fallback : (∀ P, PVM.Blob.parse? (byteArray p) = some P → P.vBlob = false) →
      (do let (t, regs1, mem1) ← exec.psi p i gas ch regs mem
          ok (t, regs1, mem1, x)) ⦃ r =>
        statusOf r.1.1 = (psiHStarOf f p i gas ch regs mem x).status ∧
        r.1.2.1.val = (psiHStarOf f p i gas ch regs mem x).pc ∧
        r.1.2.2.1.val = (psiHStarOf f p i gas ch regs mem x).gas.toNat ∧
        r.1.2.2.2 = (psiHStarOf f p i gas ch regs mem x).charged ∧
        regsOf r.2.1 = (psiHStarOf f p i gas ch regs mem x).regs ∧
        memoryOf r.2.2.1 = (psiHStarOf f p i gas ch regs mem x).mem ∧
        r.2.2.2 = (psiHStarOf f p i gas ch regs mem x).ctx ∧
        MemInv r.2.2.1 ∧ InvBelow Inv r.2.2.2 r.1.2.2.1.val ⦄ := by
    intro hno
    simp only [psiHStarOf]
    rw [Spec.Pvm.PsiH.psiHStar_eq _ _ _ _ _ _ f hf x]
    have hgle := Spec.Pvm.PsiH.psi_gas_le (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs)
      (memoryOf mem)
    rw [uint64_ofNat_toNat] at hgle
    step with psi_spec p i gas ch regs mem h64 hinv
    generalize hR : PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem) = R at *
    cases hs : R.status with
    | host h =>
      exfalso
      obtain ⟨P, hP, hv⟩ := Spec.Pvm.PsiH.psi_host_parse _ _ _ _ _ _ h (Nat.lt_succ_self _) (hR ▸ hs)
      rw [hno P hP] at hv; cases hv
    | _ =>
      simp only [WP.spec_ok]
      exact ⟨t_post1.trans hs, t_post2, t_post3, t_post4, t_post5, t_post6, trivial, t_post,
        hx.mono (by rw [t_post3]; exact hgle)⟩
  cases o with
  | none =>
    simp only []
    exact fallback (fun P hP => by rw [← ho] at hP; cases hP)
  | some b =>
    dsimp only
    step with as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP := programOf_as_program prog b h1 h2 h3
    have hparse : PVM.Blob.parse? (byteArray p) = some (programOf prog) := by
      rw [← ho, hP]; rfl
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · rename_i hvb1
      exact psi_h_run_aux inst f hf Inv hhost p prog hparse (by rw [← hvb, hvb1]) h64 _ i gas ch regs mem x
        hx hinv (Nat.lt_succ_self _)
    · rename_i hvb1
      exact fallback (fun P hP' => by
        rw [hparse] at hP'; cases hP'; rw [← hvb]; simpa using hvb1)

/-- $\Psi_H^{\ast}$ (GP v0.8.1 §A.6): for a Rust handler `inst` that refines a jam-lean handler `f`
    (`hhost`) which never returns more gas than it was given (`hf`), `psi_h_star` returns without
    panicking, and its exit reason, index, gas, charged flag, registers, memory and handler state
    are jam-lean's `psiHStar`; the memory keeps `MemInv`. `h64` and `hinv` are as for `psi_spec`.
    Nothing here is about a particular host function: `f` is a parameter. -/
theorem psi_h_star_spec {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (hhost : HostRefines inst f)
    (p : Slice U8) (i : Usize) (gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : H) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h_star inst p i gas ch regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHStarOf f p i gas ch regs mem x).status ∧
      r.1.2.1.val = (psiHStarOf f p i gas ch regs mem x).pc ∧
      r.1.2.2.1.val = (psiHStarOf f p i gas ch regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHStarOf f p i gas ch regs mem x).charged ∧
      regsOf r.2.1 = (psiHStarOf f p i gas ch regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHStarOf f p i gas ch regs mem x).mem ∧
      r.2.2.2 = (psiHStarOf f p i gas ch regs mem x).ctx ∧
      MemInv r.2.2.1 ⦄ :=
  WP.spec_mono (psi_h_star_spec_inv inst f hf (fun _ _ => True) (hostRefinesInv_true hhost) p i gas ch
    regs mem x (fun _ _ => trivial) h64 hinv) fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1⟩

/-- jam-lean's $\Psi_H$ on the images of the Rust arguments. -/
abbrev psiHOf {H : Type} (f : PVM.HostFn H) (p : Slice U8) (i : Usize) (gas : U64)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (x : H) : PVM.HostRunResult H :=
  PVM.psiH (byteArray p) i.val (UInt64.ofNat gas.val) (regsOf regs) (memoryOf mem) f x

/-- $\Psi_H$ under a handler invariant (`psi_h_star_spec_inv` from ϱ̃ = ⊥). -/
theorem psi_h_spec_inv {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (Inv : H → Nat → Prop) (hhost : HostRefinesInv inst Inv f)
    (p : Slice U8) (i : Usize) (gas : U64) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : H) (hx : InvBelow Inv x gas.val) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h inst p i gas regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHOf f p i gas regs mem x).status ∧
      r.1.2.1.val = (psiHOf f p i gas regs mem x).pc ∧
      r.1.2.2.1.val = (psiHOf f p i gas regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHOf f p i gas regs mem x).charged ∧
      regsOf r.2.1 = (psiHOf f p i gas regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHOf f p i gas regs mem x).mem ∧
      r.2.2.2 = (psiHOf f p i gas regs mem x).ctx ∧
      MemInv r.2.2.1 ∧ InvBelow Inv r.2.2.2 r.1.2.2.1.val ⦄ := by
  unfold psi_h.psi_h
  simp only [psiHOf, Spec.Pvm.PsiH.psiH_eq]
  exact psi_h_star_spec_inv inst f hf Inv hhost p i gas false regs mem x hx h64 hinv

/-- $\Psi_H$ (GP v0.8.1 §A.6): `psi_h` is jam-lean's `psiH`, under the hypotheses of
    `psi_h_star_spec`. -/
theorem psi_h_spec {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (hhost : HostRefines inst f)
    (p : Slice U8) (i : Usize) (gas : U64) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : H) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h inst p i gas regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHOf f p i gas regs mem x).status ∧
      r.1.2.1.val = (psiHOf f p i gas regs mem x).pc ∧
      r.1.2.2.1.val = (psiHOf f p i gas regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHOf f p i gas regs mem x).charged ∧
      regsOf r.2.1 = (psiHOf f p i gas regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHOf f p i gas regs mem x).mem ∧
      r.2.2.2 = (psiHOf f p i gas regs mem x).ctx ∧
      MemInv r.2.2.1 ⦄ := by
  unfold psi_h.psi_h
  simp only [psiHOf, Spec.Pvm.PsiH.psiH_eq]
  exact psi_h_star_spec inst f hf hhost p i gas false regs mem x h64 hinv

/-! ## Satisfiability witnesses -/

/-- The jam-lean handler that continues and changes nothing. -/
def nullHostFn {X : Type} : PVM.HostFn X := fun _ g ω μ x => ⟨.cont, g, ω, μ, x⟩

/-- The jam-lean handler that panics, keeping everything. -/
def panicHostFn {X : Type} : PVM.HostFn X := fun _ g ω μ x => ⟨.panic, g, ω, μ, x⟩

theorem nullHostFn_gasNonIncreasing {X : Type} : (nullHostFn (X := X)).GasNonIncreasing := by
  intro _ _ _ _ _; exact Nat.le_refl _

theorem panicHostFn_gasNonIncreasing {X : Type} : (panicHostFn (X := X)).GasNonIncreasing := by
  intro _ _ _ _ _; exact Nat.le_refl _

/-- The Rust `NullHost` refines `nullHostFn`: `HostRefines` is satisfiable. -/
theorem null_host_refines :
    HostRefines (psi_h.NullHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) (nullHostFn (X := psi_h.NullHost)) := by
  intro x h g regs mem hinv
  simp [psi_h.NullHost.Insts.Jam_pvmPsi_hHost, psi_h.NullHost.Insts.Jam_pvmPsi_hHost.call,
    nullHostFn, hostStatusOf, uint64_ofNat_toNat, hinv]

/-- The Rust `PanicHost` refines `panicHostFn`. -/
theorem panic_host_refines :
    HostRefines (psi_h.PanicHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) (panicHostFn (X := psi_h.PanicHost)) := by
  intro x h g regs mem hinv
  simp [psi_h.PanicHost.Insts.Jam_pvmPsi_hHost, psi_h.PanicHost.Insts.Jam_pvmPsi_hHost.call,
    panicHostFn, hostStatusOf, uint64_ofNat_toNat, hinv]

/-- `NullHost` refines `nullHostFn` over any memory and any representation relation. -/
theorem null_host_refines_with {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop) :
    HostRefinesWith (psi_h.NullHost.Insts.Jam_pvmPsi_hHost inst) R (nullHostFn (X := psi_h.NullHost)) := by
  intro x h g regs m μ hR
  simp [psi_h.NullHost.Insts.Jam_pvmPsi_hHost, psi_h.NullHost.Insts.Jam_pvmPsi_hHost.call,
    nullHostFn, hostStatusOf, uint64_ofNat_toNat, hR]

/-- `PanicHost` refines `panicHostFn` over any memory and any representation relation. -/
theorem panic_host_refines_with {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop) :
    HostRefinesWith (psi_h.PanicHost.Insts.Jam_pvmPsi_hHost inst) R (panicHostFn (X := psi_h.PanicHost)) := by
  intro x h g regs m μ hR
  simp [psi_h.PanicHost.Insts.Jam_pvmPsi_hHost, psi_h.PanicHost.Insts.Jam_pvmPsi_hHost.call,
    panicHostFn, hostStatusOf, uint64_ofNat_toNat, hR]

/-- `psi_h_spec` applied to `NullHost`: the theorem is not vacuous. -/
theorem psi_h_null (p : Slice U8) (i : Usize) (gas : U64) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : psi_h.NullHost) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h (psi_h.NullHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) p i gas regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHOf nullHostFn p i gas regs mem x).status ∧
      r.1.2.1.val = (psiHOf nullHostFn p i gas regs mem x).pc ∧
      r.1.2.2.1.val = (psiHOf nullHostFn p i gas regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHOf nullHostFn p i gas regs mem x).charged ∧
      regsOf r.2.1 = (psiHOf nullHostFn p i gas regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHOf nullHostFn p i gas regs mem x).mem ∧
      r.2.2.2 = (psiHOf nullHostFn p i gas regs mem x).ctx ∧
      MemInv r.2.2.1 ⦄ :=
  psi_h_spec _ _ nullHostFn_gasNonIncreasing null_host_refines p i gas regs mem x h64 hinv

/-- `psi_h_spec` applied to `PanicHost`. -/
theorem psi_h_panic (p : Slice U8) (i : Usize) (gas : U64) (regs : Std.Array U64 13#usize)
    (mem : memory.Memory) (x : psi_h.PanicHost) (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    psi_h.psi_h (psi_h.PanicHost.Insts.Jam_pvmPsi_hHost memory.Memory.Insts.Jam_pvmMemMem) p i gas regs mem x ⦃ r =>
      statusOf r.1.1 = (psiHOf panicHostFn p i gas regs mem x).status ∧
      r.1.2.1.val = (psiHOf panicHostFn p i gas regs mem x).pc ∧
      r.1.2.2.1.val = (psiHOf panicHostFn p i gas regs mem x).gas.toNat ∧
      r.1.2.2.2 = (psiHOf panicHostFn p i gas regs mem x).charged ∧
      regsOf r.2.1 = (psiHOf panicHostFn p i gas regs mem x).regs ∧
      memoryOf r.2.2.1 = (psiHOf panicHostFn p i gas regs mem x).mem ∧
      r.2.2.2 = (psiHOf panicHostFn p i gas regs mem x).ctx ∧
      MemInv r.2.2.1 ⦄ :=
  psi_h_spec _ _ panicHostFn_gasNonIncreasing panic_host_refines p i gas regs mem x h64 hinv

end Refines.JamPvm
