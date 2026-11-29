import Refines.JamAccumulate.Accumulate
import Spec.JamAccumulate.Privileged

/-! # The privileged accumulate host functions `bless`, `assign`, `designate` refine jam-lean's

Each takes the chain parameters (`jam_work::Params`, read as jam-lean's `env.params` through
`Bridge.Work.paramsOf`) and the context `(x, y)`. Each theorem holds for every memory instance meeting
`MemOK` and every environment `env` whose parameters are `paramsOf params` (`henv`; these functions read
nothing else from it), and returns `CtxInv`. The proofs use jam-lean only through
`Spec/JamAccumulate/*.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

/-- $k \cdot n$ as a gas cost, for $k > 0$. -/
theorem mul_gas_spec (k n : U64) (hk : 0 < k.val) :
    host.accumulate.mul_gas k n ⦃ r => GasIs r (k.val * n.val) ⦄ := by
  unfold host.accumulate.mul_gas
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  have hk0 : k ≠ 0#u64 := fun h => by simp [h] at hk
  simp only [bne_iff_ne, ne_eq, hk0, not_false_eq_true, ↓reduceIte]
  step as ⟨q, hq⟩
  have hr : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax, U64.numBits]
  rw [hr] at hq
  split
  · rename_i hgt
    simp only [WP.spec_ok, GasIs]
    have h1 : (2 ^ 64 - 1) / k.val < n.val := by rw [← hq]; scalar_tac
    have := (Nat.div_lt_iff_lt_mul hk).1 h1
    rw [Nat.mul_comm]; omega
  · rename_i hle
    have h1 : n.val ≤ (2 ^ 64 - 1) / k.val := by rw [← hq]; scalar_tac
    have h2 : k.val * n.val ≤ 2 ^ 64 - 1 := by
      have := (Nat.le_div_iff_mul_le hk).1 h1; rw [Nat.mul_comm]; exact this
    step as ⟨p, hp⟩
    simp only [WP.spec_ok, GasIs]; exact hp

theorem valid_key_count_spec (cores z : U64) :
    host.accumulate.valid_key_count cores z ⦃ r => r = JAM.AccHost.validKeyCount cores.val z.val ⦄ := by
  unfold host.accumulate.valid_key_count
  rw [Spec.Acc.validKeyCount_eq]
  step as ⟨i, hi⟩
  split
  · rename_i h0
    have : z.val % 3 = 0 := by rw [← hi]; simp [h0]
    step as ⟨i1, hi1⟩
    split
    · rename_i h2
      have : 2 ≤ z.val / 3 := by rw [← hi1]; scalar_tac
      simp_all
    · rename_i h2
      have : ¬ 2 ≤ z.val / 3 := by rw [← hi1]; scalar_tac
      simp_all
  · rename_i h0
    have : z.val % 3 ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [hi, e]; rfl))
    simp_all

/-- A `u64` that fits in `usize` keeps its value. -/
theorem cast_usize_of_le (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  have := System.Platform.numBits_pos
  have : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  simp only [UScalarTy.numBits]; omega

/-- `chunks336`'s inner loop: octets $j \dots 335$ of key $i$ copied from `b`. -/
@[step] theorem chunks336_inner_spec (b : Slice U8) (i : U64) (k : Std.Array U8 336#usize) (j : Usize)
    (hb : 336 * i.val + 336 ≤ b.val.length) (hj : j.val ≤ 336) :
    host.accumulate.chunks336_loop0_loop0 b i k j ⦃ r =>
      r.val = k.val.take j.val ++ ((b.val.drop (336 * i.val)).take 336).drop j.val ⦄ := by
  unfold host.accumulate.chunks336_loop0_loop0
  split
  · have hbl : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    case hmax => have := Bridge.Pvm.usize_max_lt; simp [U64.max, U64.numBits]; omega
    have hi2v : (UScalar.cast .Usize i1).val = 336 * i.val := by
      rw [cast_usize_of_le i1 (by omega), hi1]
    simp only [lift, bind_tc_ok]
    step*
    rw [r_post, j1_post, a_post]
    apply List.ext_getElem
    · simp; omega
    · intro x h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i4_post, i3_post, hi2v]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : j.val = 336 := by scalar_tac
    simp [this]
termination_by 336 - j.val
decreasing_by scalar_tac

/-- `chunks336`'s outer loop: keys $i \dots z - 1$ appended to `out`. -/
@[step] theorem chunks336_outer_spec (b : Slice U8) (z : U64) (out : alloc.vec.Vec (Std.Array U8 336#usize))
    (i : U64) (hb : 336 * z.val ≤ b.val.length) (hi : i.val ≤ z.val)
    (hcap : out.val.length + (z.val - i.val) ≤ Usize.max) :
    host.accumulate.chunks336_loop0 b z out i ⦃ r =>
      r.val.map octetsOf = out.val.map octetsOf ++
        (List.range (z.val - i.val)).map fun t => ((sbytes b).drop (336 * (i.val + t))).take 336 ⦄ := by
  unfold host.accumulate.chunks336_loop0
  split
  · rename_i hlt
    have hlt' : i.val < z.val := hlt
    step with chunks336_inner_spec b i (Std.Array.repeat 336#usize 0#u8) 0#usize (by nlinarith) (by simp)
      as ⟨k1, hk1⟩
    step as ⟨out1, hout1⟩
    step as ⟨i1, hi1⟩
    have hl1 : out1.val.length = out.val.length + 1 := by rw [hout1]; simp
    step with chunks336_outer_spec b z out1 i1 hb (by omega) (by omega) as ⟨r, hr⟩
    rw [hr, hout1]
    have hsplit : z.val - i.val = (z.val - i1.val) + 1 := by omega
    rw [hsplit, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.map_append, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Function.comp_def]
    congr 1
    congr 1
    · simp only [octetsOf, hk1, sbytes]
      simp [List.map_drop, List.map_take]
    · congr 1; funext t; congr 2; omega
  · have : z.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by z.val - i.val
decreasing_by scalar_tac

/-- A length of $2^{64}$ or more is not readable. -/
theorem not_readable_of_large (μ : PVM.Memory) (o n : Nat) (hn : 2 ^ 64 ≤ n) :
    μ.rangeReadable o n = false := by
  rw [Spec.Acc.rangeReadable_eq]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_imp, decide_eq_true_eq]
  exact ⟨by omega, fun h => by omega⟩

theorem chunks336_spec (b : Slice U8) (z : U64) (hb : 336 * z.val ≤ b.val.length) :
    host.accumulate.chunks336 b z ⦃ r => r.val.map octetsOf = JAM.AccHost.chunks 336 (sbytes b) z.val ⦄ := by
  unfold host.accumulate.chunks336
  have hz : z.val ≤ Usize.max := by scalar_tac
  step with chunks336_outer_spec b z (alloc.vec.Vec.new _) 0#u64 hb (by simp) (by simp; omega) as ⟨r, hr⟩
  rw [hr, Spec.Acc.chunks_eq]
  simp

/-- $\Omega_D$, `designate`. -/
theorem host_designate_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (env : JAM.AccEnv) (henv : env.params = Bridge.Work.paramsOf params)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_designate inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.designate env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_designate
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  step with mul_gas_spec 302#u64 z (by simp) as ⟨g1, hg1⟩
  step with add_gas_spec 1100#u64 g1 _ hg1 as ⟨g2, hg2⟩
  step with charge_spec gas g2 _ hg2 as ⟨cg, hcg⟩
  rw [Spec.Acc.designate_eq, reg7, reg8, ← ho, ← hz]
  rw [show 1100 + 302 * z.val = 1100 + z.val * 302 by rw [Nat.mul_comm]] at hcg
  rw [charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step with mul_gas_spec 336#u64 z (by simp) as ⟨l, hl⟩
    cases l with
    | none =>
      simp only [GasIs] at hl
      rw [not_readable_of_large μ o.val _ (by simpa [Nat.mul_comm] using hl)]
      simp [Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some l =>
      simp only [GasIs] at hl
      step with read_mem_spec inst R hok m μ hR o l h64 as ⟨ov, hov⟩
      rw [Spec.Acc.readMem_eq, hl] at hov
      cases ov with
      | none =>
        simp only [Option.map_none] at hov
        split at hov
        · simp at hov
        · rename_i hnr
          simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
      | some v =>
        simp only [Option.map_some] at hov
        split at hov
        · rename_i hrd
          simp only [Option.some.injEq] at hov
          simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          step as ⟨cc, hcc⟩
          have hccv : cc.val = env.params.coreCount := by
            rw [hcc, henv, UScalar.cast_val_eq]; simp [Bridge.Work.paramsOf, UScalarTy.numBits]
            have := params.core_count.hBounds; simp [UScalarTy.numBits] at this; omega
          step with valid_key_count_spec cc z as ⟨bv, hbv⟩
          rw [hccv] at hbv
          have hdel : ((ctxOf c).1.id ≠ (ctxOf c).1.state.delegator) ↔ c.x.id ≠ c.x.state.delegator := by
            simp only [ctxOf, implicationsOf, partialStateOf]
            exact ⟨fun h e => h (by rw [e]), fun h e => h (UScalar.eq_of_val_eq e)⟩
          split
          · rename_i hb
            split
            · rename_i hne
              have hne' : c.x.id ≠ c.x.state.delegator := by simpa using hne
              step*
              simp only [← hbv, hb, Bool.not_true, Bool.false_or, decide_eq_true_eq]
              rw [if_pos (hdel.2 hne')]
              simp only [Spec.Acc.r7_eq, AgreesAcc, hostStatusOf, true_and]
              exact ⟨⟨by simp_all [regsOf_set7], hR, by simp⟩, hc⟩
            · rename_i heq
              have heq' : c.x.id = c.x.state.delegator := by
                apply UScalar.eq_of_val_eq; simpa using heq
              have hlen : 336 * z.val ≤ (alloc.vec.Vec.deref v).val.length := by
                have := congrArg List.length hov
                simp only [bytes, List.length_map, Spec.Pvm.length_readN] at this
                simp [alloc.vec.Vec.deref]; omega
              step with chunks336_spec (alloc.vec.Vec.deref v) z hlen as ⟨ks, hks⟩
              step as ⟨regs1, hregs1⟩
              have hnot : ¬ ((ctxOf c).1.id ≠ (ctxOf c).1.state.delegator) := fun h => (hdel.1 h) heq'
              simp only [← hbv, hb, Bool.not_true, Bool.false_or, decide_eq_true_eq]
              rw [if_neg hnot]
              simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [Spec.Acc.OK_eq, host.general.OK], hR, ?_⟩,
                ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩⟩
              rw [Refines.JamAccount.sbytes_deref, hov] at hks
              simp [ctxOf, implicationsOf, partialStateOf, hks]
          · rename_i hb
            step*
            have hb' : bv = false := by simpa using hb
            simp only [← hbv, hb', Bool.not_false, Bool.true_or, ↓reduceIte, Spec.Acc.r7_eq, AgreesAcc,
              hostStatusOf, true_and]
            exact ⟨⟨by simp_all [regsOf_set7], hR, by simp⟩, hc⟩
        · simp at hov

/-- `chunks32`'s inner loop: octets $j \dots 335$ of key $i$ copied from `b`. -/
@[step] theorem chunks32_inner_spec (b : Slice U8) (i : U64) (k : Std.Array U8 32#usize) (j : Usize)
    (hb : 32 * i.val + 32 ≤ b.val.length) (hj : j.val ≤ 32) :
    host.accumulate.chunks32_loop0_loop0 b i k j ⦃ r =>
      r.val = k.val.take j.val ++ ((b.val.drop (32 * i.val)).take 32).drop j.val ⦄ := by
  unfold host.accumulate.chunks32_loop0_loop0
  split
  · have hbl : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    case hmax => have := Bridge.Pvm.usize_max_lt; simp [U64.max, U64.numBits]; omega
    have hi2v : (UScalar.cast .Usize i1).val = 32 * i.val := by
      rw [cast_usize_of_le i1 (by omega), hi1]
    simp only [lift, bind_tc_ok]
    step*
    rw [r_post, j1_post, a_post]
    apply List.ext_getElem
    · simp; omega
    · intro x h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i4_post, i3_post, hi2v]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : j.val = 32 := by scalar_tac
    simp [this]
termination_by 32 - j.val
decreasing_by scalar_tac

/-- `chunks32`'s outer loop: keys $i \dots z - 1$ appended to `out`. -/
@[step] theorem chunks32_outer_spec (b : Slice U8) (z : U64) (out : alloc.vec.Vec (Std.Array U8 32#usize))
    (i : U64) (hb : 32 * z.val ≤ b.val.length) (hi : i.val ≤ z.val)
    (hcap : out.val.length + (z.val - i.val) ≤ Usize.max) :
    host.accumulate.chunks32_loop0 b z out i ⦃ r =>
      r.val.map octetsOf = out.val.map octetsOf ++
        (List.range (z.val - i.val)).map fun t => ((sbytes b).drop (32 * (i.val + t))).take 32 ⦄ := by
  unfold host.accumulate.chunks32_loop0
  split
  · rename_i hlt
    have hlt' : i.val < z.val := hlt
    step with chunks32_inner_spec b i (Std.Array.repeat 32#usize 0#u8) 0#usize (by nlinarith) (by simp)
      as ⟨k1, hk1⟩
    step as ⟨out1, hout1⟩
    step as ⟨i1, hi1⟩
    have hl1 : out1.val.length = out.val.length + 1 := by rw [hout1]; simp
    step with chunks32_outer_spec b z out1 i1 hb (by omega) (by omega) as ⟨r, hr⟩
    rw [hr, hout1]
    have hsplit : z.val - i.val = (z.val - i1.val) + 1 := by omega
    rw [hsplit, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.map_append, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Function.comp_def]
    congr 1
    congr 1
    · simp only [octetsOf, hk1, sbytes]
      simp [List.map_drop, List.map_take]
    · congr 1; funext t; congr 2; omega
  · have : z.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by z.val - i.val
decreasing_by scalar_tac

theorem chunks32_spec (b : Slice U8) (z : U64) (hb : 32 * z.val ≤ b.val.length) :
    host.accumulate.chunks32 b z ⦃ r => r.val.map octetsOf = JAM.AccHost.chunks 32 (sbytes b) z.val ⦄ := by
  unfold host.accumulate.chunks32
  have hz : z.val ≤ Usize.max := by scalar_tac
  step with chunks32_outer_spec b z (alloc.vec.Vec.new _) 0#u64 hb (by simp) (by simp; omega) as ⟨r, hr⟩
  rw [hr, Spec.Acc.chunks_eq]
  simp

@[step] theorem CORE_spec : host.general.CORE ⦃ r => r.val = JAM.Result.CORE ⦄ := by
  unfold host.general.CORE
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.CORE_eq, U64.max]

theorem get_or_zero_spec (v : Slice U32) (i : U64) :
    host.accumulate.get_or_zero v i ⦃ r => r.val = (v.val.map (·.val)).getD i.val 0 ⦄ := by
  unfold host.accumulate.get_or_zero
  have hl : v.val.length ≤ Usize.max := by scalar_tac
  have hl64 : v.val.length < 2 ^ 64 := by have := Bridge.Pvm.usize_max_lt; omega
  have hlen : (UScalar.cast UScalarTy.U64 v.len).val = v.val.length := by
    rw [UScalar.cast_val_eq]; simp [Slice.len, UScalarTy.numBits]; omega
  step as ⟨i2, hi2⟩
  split
  · rename_i hlt
    have hlt' : i.val < v.val.length := by rw [← hlen, ← hi2]; exact hlt
    have hc : (UScalar.cast UScalarTy.Usize i).val = i.val := cast_usize_of_le i (by omega)
    step as ⟨i3, hi3⟩
    step as ⟨x, hx⟩
    simp [hx, hi3, hc, List.getD_eq_getElem?_getD, hlt']
  · rename_i hge
    have hge' : ¬ i.val < v.val.length := by rw [← hlen, ← hi2]; exact hge
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : v.val.length ≤ i.val)]

/-- Writing `x` at `k` when `k` is in range, else leaving the vector: `List.set`. -/
theorem set_if_spec {T : Type} (v : alloc.vec.Vec T) (k : U64) (x : T) (i : U64)
    (hi : i.val = v.val.length) :
    (if k < i then
        do
        let j ← lift (UScalar.cast .Usize k)
        let (_, back) ← alloc.vec.Vec.index_mut_usize v j
        ok (back x)
      else ok v) ⦃ r => r.val = v.val.set k.val x ⦄ := by
  have hl : v.val.length ≤ Usize.max := by scalar_tac
  split
  · rename_i hlt
    have hlt' : k.val < v.val.length := by rw [← hi]; exact hlt
    have hc : (UScalar.cast UScalarTy.Usize k).val = k.val := cast_usize_of_le k (by omega)
    step*
    simp_all [alloc.vec.Vec.set]
  · rename_i hge
    have hge' : v.val.length ≤ k.val := by
      have : ¬ k.val < v.val.length := by rw [← hi]; exact hge
      omega
    simp [List.set_eq_of_length_le hge']

/-- `set_if_spec` with the written value computed inside the branch. -/
theorem set_if_lift_spec {T : Type} (v : alloc.vec.Vec T) (k : U64) (x : T) (i : U64)
    (hi : i.val = v.val.length) :
    (if k < i then
        do
        let j ← lift (UScalar.cast .Usize k)
        let (_, back) ← alloc.vec.Vec.index_mut_usize v j
        let y ← lift x
        ok (back y)
      else ok v) ⦃ r => r.val = v.val.set k.val x ⦄ := by
  have h := set_if_spec v k x i hi
  simpa [lift] using h

/-- A vector's length as a `u64`. -/
theorem vec_len_u64 {T : Type} (v : alloc.vec.Vec T) :
    (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  have hl : v.val.length ≤ Usize.max := by scalar_tac
  have hl64 : v.val.length < 2 ^ 64 := by have := Bridge.Pvm.usize_max_lt; omega
  rw [UScalar.cast_val_eq]; simp [alloc.vec.Vec.len, UScalarTy.numBits]; omega

/-- $\Omega_A$, `assign`. -/
theorem host_assign_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (env : JAM.AccEnv) (henv : env.params = Bridge.Work.paramsOf params)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_assign inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.assign env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_assign
  have hQ : env.params.authQueueSize = params.auth_queue_size.val := by rw [henv]; rfl
  have hC : env.params.coreCount = params.core_count.val := by rw [henv]; rfl
  have hQb := params.auth_queue_size.hBounds
  have hCb := params.core_count.hBounds
  simp only [UScalarTy.numBits] at hQb hCb
  step as ⟨k, hk⟩
  step as ⟨o, ho⟩
  step as ⟨a, ha⟩
  step as ⟨q, hq⟩
  have hqv : q.val = params.auth_queue_size.val := by
    rw [hq, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  step with charge_spec gas (some 1818#u64) 1818 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.assign_eq, reg7, reg8, reg9, ← hk, ← ho, ← ha, hQ, hC, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step as ⟨l, hl⟩
    have hlv : l.val = 32 * params.auth_queue_size.val := by rw [hl, hqv]
    step with read_mem_spec inst R hok m μ hR o l h64 as ⟨ob, hob⟩
    rw [Spec.Acc.readMem_eq, hlv] at hob
    cases ob with
    | none =>
      simp only [Option.map_none] at hob
      split at hob
      · simp at hob
      · rename_i hnr
        simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some b =>
      simp only [Option.map_some] at hob
      split at hob
      · rename_i hrd
        simp only [Option.some.injEq] at hob
        simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step as ⟨cc, hcc⟩
        have hccv : cc.val = params.core_count.val := by
          rw [hcc, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        split
        · rename_i hge
          have hge' : params.core_count.val ≤ k.val := by rw [← hccv]; exact hge
          step*
          simp only [hge', ↓reduceIte, Spec.Acc.r7_eq, AgreesAcc, hostStatusOf, true_and]
          exact ⟨⟨by simp_all [regsOf_set7], hR, by simp⟩, hc⟩
        · rename_i hlt
          have hlt' : ¬ params.core_count.val ≤ k.val := by rw [← hccv]; exact hlt
          simp only [hlt', ↓reduceIte]
          step with get_or_zero_spec (alloc.vec.Vec.deref c.x.state.assigners) k as ⟨as0, has0⟩
          have hga : (ctxOf c).1.state.assigners.getD k.val 0 = as0.val := by
            rw [has0]; simp [ctxOf, implicationsOf, partialStateOf, alloc.vec.Vec.deref]
          have hid : (ctxOf c).1.id = c.x.id.val := rfl
          rw [hga, hid]
          split
          · rename_i hne
            have hne0 : c.x.id ≠ as0 := by simpa using hne
            have hne' : c.x.id.val ≠ as0.val := fun e => hne0 (UScalar.eq_of_val_eq e)
            step*
            simp only [hne', ↓reduceIte, ne_eq, not_false_eq_true, Spec.Acc.r7_eq, AgreesAcc, hostStatusOf,
              true_and]
            exact ⟨⟨by simp_all [regsOf_set7], hR, by simp⟩, hc⟩
          · rename_i heq
            have heq' : c.x.id.val = as0.val := by simpa using heq
            simp only [heq', ne_eq, not_true_eq_false, ↓reduceIte]
            step as ⟨um, hum⟩
            have humv : um.val = 2 ^ 32 - 1 := by
              rw [hum, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
            split
            · rename_i hgt
              have hgt' : 2 ^ 32 ≤ a.val := by have : a.val > um.val := hgt; omega
              step*
              simp only [hgt', ↓reduceIte, Spec.Acc.r7_eq, AgreesAcc, hostStatusOf, true_and]
              exact ⟨⟨by simp_all [regsOf_set7], hR, by simp⟩, hc⟩
            · rename_i hle
              have hle' : ¬ 2 ^ 32 ≤ a.val := by have : ¬ a.val > um.val := hle; omega
              simp only [hle', ↓reduceIte]
              have hblen : 32 * q.val ≤ (alloc.vec.Vec.deref b).val.length := by
                have := congrArg List.length hob
                simp only [bytes, List.length_map, Spec.Pvm.length_readN] at this
                simp [alloc.vec.Vec.deref]; omega
              step with chunks32_spec (alloc.vec.Vec.deref b) q hblen as ⟨hs, hhs⟩
              step as ⟨i5, hi5⟩
              step with set_if_spec c.x.state.auth_queue k hs i5 (by rw [hi5, vec_len_u64]) as ⟨aq, haq⟩
              have ha32 : (UScalar.cast UScalarTy.U32 a).val = a.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
              step as ⟨i7, hi7⟩
              step with set_if_lift_spec c.x.state.assigners k (UScalar.cast UScalarTy.U32 a) i7
                (by rw [hi7, vec_len_u64]) as ⟨asg, hasg⟩
              step as ⟨regs1, hregs1⟩
              simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [Spec.Acc.OK_eq, host.general.OK], hR, ?_⟩,
                ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩⟩
              rw [Refines.JamAccount.sbytes_deref, hob, hqv] at hhs
              simp only [ctxOf, implicationsOf, partialStateOf, haq, hasg, List.map_set, hhs, ha32]
              simp [heq']
      · simp at hob

end Refines.JamAccumulate
