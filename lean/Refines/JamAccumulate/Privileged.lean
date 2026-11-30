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

/-- `bless`'s per-core assigner test on natural-number lists. -/
def assignerOk (fresh old : List Nat) (id t : Nat) : Bool :=
  fresh.getD t 0 == old.getD t 0 || id == old.getD t 0

@[step] theorem assigners_ok_loop_spec (fresh old : Slice U32) (cores : U64) (id : U32) (good : Bool)
    (i : U64) (hi : i.val ≤ cores.val) :
    host.accumulate.assigners_ok_loop fresh old cores id good i ⦃ r =>
      r = (good && (List.range (cores.val - i.val)).all fun t =>
        assignerOk (fresh.val.map (·.val)) (old.val.map (·.val)) id.val (i.val + t)) ⦄ := by
  unfold host.accumulate.assigners_ok_loop
  split
  · rename_i hg
    split
    · rename_i hlt
      have hlt' : i.val < cores.val := hlt
      step with get_or_zero_spec old i as ⟨o, ho⟩
      step with get_or_zero_spec fresh i as ⟨f, hf⟩
      have hsplit : cores.val - i.val = (cores.val - (i.val + 1)) + 1 := by omega
      have hP : assignerOk (fresh.val.map (·.val)) (old.val.map (·.val)) id.val i.val =
          (f == o || id == o) := by
        simp only [assignerOk, ← ho, ← hf]
        cases h1 : (f == o) <;> cases h2 : (id == o) <;> simp_all [beq_iff_eq] <;>
          first | (intro e; exact h1 (UScalar.eq_of_val_eq e)) | (intro e; exact h2 (UScalar.eq_of_val_eq e)) | omega
      step with (show (if f != o then (if id != o then ok false else ok good) else ok good)
          ⦃ g1 => g1 = (good && (f == o || id == o)) ⦄ from by
        cases h1 : (f == o) <;> cases h2 : (id == o) <;> simp_all [bne] ) as ⟨g1, hg1⟩
      step as ⟨i2, hi2⟩
      step with assigners_ok_loop_spec fresh old cores id g1 i2 (by omega) as ⟨r, hr⟩
      rw [hr, hg1, hsplit, List.range_succ_eq_map, List.all_cons, List.all_map, ← hP]
      simp only [hi2, Nat.add_zero, Function.comp_def]
      have : ∀ t, i.val + 1 + t = i.val + (t + 1) := fun t => by omega
      simp only [this, hg, Bool.true_and, Bool.and_assoc]
    · rename_i hge
      have : cores.val - i.val = 0 := by scalar_tac
      simp [this, hg]
  · rename_i hg
    simp only [Bool.not_eq_true] at hg
    simp [hg]
termination_by cores.val - i.val
decreasing_by scalar_tac

/-- An always-accumulate entry as a pair of numbers. -/
def entryNat (e : jam_collections.Entry U32 U64) : Nat × Nat := (e.key.val, e.value.val)

theorem eq_step_spec (e e1 : jam_collections.Entry U32 U64) (eq : Bool) :
    (if e.key != e1.key then ok false else if e.value != e1.value then ok false else ok eq)
      ⦃ q => q = (eq && decide (entryNat e = entryNat e1)) ⦄ := by
  by_cases hk : e.key = e1.key
  · by_cases hv : e.value = e1.value
    · simp [hk, hv, entryNat]
    · have : e.value.val ≠ e1.value.val := fun h => hv (UScalar.eq_of_val_eq h)
      simp [hk, hv, entryNat, this]
  · have : e.key.val ≠ e1.key.val := fun h => hk (UScalar.eq_of_val_eq h)
    simp [hk, entryNat, this]

@[step] theorem maps_equal_loop_spec (x y : Slice (jam_collections.Entry U32 U64)) (eq : Bool) (i : Usize)
    (hlen : eq = true → x.val.length = y.val.length) (hi : i.val ≤ x.val.length) :
    host.accumulate.maps_equal_loop x y eq i ⦃ r =>
      r = (eq && decide ((x.val.map entryNat).drop i.val = (y.val.map entryNat).drop i.val)) ⦄ := by
  unfold host.accumulate.maps_equal_loop
  split
  · rename_i hq
    have hl := hlen hq
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < x.val.length := by scalar_tac
      step as ⟨e, he⟩
      step as ⟨e1, he1⟩
      step with eq_step_spec e e1 eq as ⟨q, hqv⟩
      step as ⟨i2, hi2⟩
      step with maps_equal_loop_spec x y q i2 (fun h => hl) (by omega) as ⟨r, hr⟩
      rw [hr, hqv, hq]
      have hx : (x.val.map entryNat).drop i.val = entryNat e :: (x.val.map entryNat).drop (i.val + 1) := by
        rw [he, List.drop_eq_getElem_cons (by simpa using hlt')]; simp
      have hy : (y.val.map entryNat).drop i.val = entryNat e1 :: (y.val.map entryNat).drop (i.val + 1) := by
        rw [he1, List.drop_eq_getElem_cons (by simp; omega)]; simp
      rw [hx, hy, hi2]
      by_cases h : entryNat e = entryNat e1 <;> simp [h]
    · rename_i hge
      have hge' : x.val.length ≤ i.val := by scalar_tac
      simp [hq, List.drop_eq_nil_of_le (by simpa using hge' : (x.val.map entryNat).length ≤ i.val),
        List.drop_eq_nil_of_le (by simp; omega : (y.val.map entryNat).length ≤ i.val)]
  · rename_i hq
    simp only [Bool.not_eq_true] at hq
    simp [hq]
termination_by x.val.length - i.val
decreasing_by scalar_tac

theorem maps_equal_spec (a b : jam_collections.SortedMap U32 U64) (ha : MapInv u32Nat a)
    (hb : MapInv u32Nat b) :
    host.accumulate.maps_equal a b ⦃ r =>
      r = (sortedMap u32Nat (fun x : U64 => x.val) a == sortedMap u32Nat (fun x : U64 => x.val) b) ⦄ := by
  unfold host.accumulate.maps_equal jam_collections.SortedMap.as_slice
  step with maps_equal_loop_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
    (decide (Slice.len (alloc.vec.Vec.deref a) = Slice.len (alloc.vec.Vec.deref b))) 0#usize
    (fun h => by have := of_decide_eq_true h; have := congrArg (·.val) this; simpa using this) (by simp)
    as ⟨r, hr⟩
  rw [hr]
  have hent : ∀ m : jam_collections.SortedMap U32 U64, m.val.map (entry u32Nat (fun x : U64 => x.val)) =
      m.val.map entryNat := fun m => by simp [entry, entryNat, u32Nat]
  have hiff : (sortedMap u32Nat (fun x : U64 => x.val) a = sortedMap u32Nat (fun x : U64 => x.val) b) ↔
      a.val.map entryNat = b.val.map entryNat := by
    constructor
    · intro h
      have := congrArg Std.ExtTreeMap.toList h
      rw [sortedMap_toList _ _ a ha, sortedMap_toList _ _ b hb, hent, hent] at this
      exact this
    · intro h
      simp only [sortedMap]; rw [hent, hent, h]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hiff, alloc.vec.Vec.deref, List.drop_zero,
    Slice.from_val]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hl := congrArg List.length h
    simp only [List.length_map] at hl
    apply decide_eq_true
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hl

/-- The assigner `bless` decodes for core `t`. -/
def assignerAt (b : List UInt8) (old : List Nat) (t : Nat) : Nat :=
  if PVM.Num.decodeLE ((b.drop (4 * t)).take 4) = 2 ^ 32 - 1 then old.getD t 0
  else PVM.Num.decodeLE ((b.drop (4 * t)).take 4)

theorem decodeLE4_lt (b : List UInt8) (p : Nat) : PVM.Num.decodeLE ((b.drop p).take 4) < 2 ^ 32 := by
  have := Spec.Codec.decodeLE_lt ((b.drop p).take 4)
  have h2 : ((b.drop p).take 4).length ≤ 4 := by simp
  have : 256 ^ ((b.drop p).take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  omega

@[step] theorem decode_assigners_loop_spec (b : Slice U8) (old : Slice U32) (cores : U64)
    (out : alloc.vec.Vec U32) (i : U64) (hb : 4 * cores.val ≤ b.val.length) (hi : i.val ≤ cores.val)
    (hcap : out.val.length + (cores.val - i.val) ≤ Usize.max) :
    host.accumulate.decode_assigners_loop b old cores out i ⦃ r =>
      r.val.map (·.val) = out.val.map (·.val) ++
        (List.range (cores.val - i.val)).map fun t => assignerAt (sbytes b) (old.val.map (·.val)) (i.val + t) ⦄ := by
  unfold host.accumulate.decode_assigners_loop
  split
  · rename_i hlt
    have hlt' : i.val < cores.val := hlt
    have hbl : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    case hmax => have := Bridge.Pvm.usize_max_lt; simp [U64.max, U64.numBits]; omega
    have hi2v : (UScalar.cast .Usize i1).val = 4 * i.val := by
      rw [cast_usize_of_le i1 (by omega), hi1]
    simp only [lift, bind_tc_ok]
    step with Refines.JamCodec.decode_le_spec b (UScalar.cast .Usize i1) 4#usize (by simp)
      (by simp only [hi2v]; simp; omega) as ⟨i3, hi3⟩
    rw [hi2v] at hi3
    have hi3b : i3.val < 2 ^ 32 := by rw [hi3]; exact decodeLE4_lt _ _
    have hxv : (UScalar.cast .U32 i3).val = i3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hMAX : (core.num.U32.MAX).val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax, U32.numBits]
    step with (show (if UScalar.cast .U32 i3 = core.num.U32.MAX then
          do let i4 ← host.accumulate.get_or_zero old i; alloc.vec.Vec.push out i4
        else alloc.vec.Vec.push out (UScalar.cast .U32 i3)) ⦃ o1 =>
          o1.val.map (·.val) = out.val.map (·.val) ++
            [assignerAt (sbytes b) (old.val.map (·.val)) i.val] ⦄ from by
      simp only [assignerAt, ← hi3]
      split
      · rename_i heq
        have : i3.val = 2 ^ 32 - 1 := by rw [← hxv, heq, hMAX]
        step with get_or_zero_spec old i as ⟨g, hg⟩
        step as ⟨o1, ho1⟩
        simp [ho1, this, hg]
      · rename_i hne
        have : i3.val ≠ 2 ^ 32 - 1 := fun e => hne (UScalar.eq_of_val_eq (by rw [hxv, e, hMAX]))
        step as ⟨o1, ho1⟩
        simp [ho1, hxv]; intro h; omega) as ⟨o1, ho1⟩
    step as ⟨i4, hi4⟩
    have hl1 : o1.val.length = out.val.length + 1 := by
      have := congrArg List.length ho1; simpa using this
    step with decode_assigners_loop_spec b old cores o1 i4 hb (by omega) (by omega) as ⟨r, hr⟩
    rw [hr, ho1]
    have hsplit : cores.val - i.val = (cores.val - i4.val) + 1 := by omega
    rw [hsplit, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.append_assoc, List.cons_append, List.nil_append,
      Function.comp_def, Nat.add_zero, List.singleton_append]
    congr 2
    apply List.map_congr_left; intro t _; simp only [hi4, Nat.succ_eq_add_one]; congr 1; omega
  · have : cores.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by cores.val - i.val
decreasing_by scalar_tac

/-- The always-accumulate entry `bless` decodes at index `t`. -/
def alwaysAt (b : List UInt8) (t : Nat) : Nat × Nat :=
  (PVM.Num.decodeLE ((b.drop (12 * t)).take 4), PVM.Num.decodeLE ((b.drop (12 * t + 4)).take 8))

/-- Under the invariant, a map's length is its bridged size. -/
theorem length_eq_size (m : jam_collections.SortedMap U32 U64) (h : MapInv u32Nat m) :
    m.val.length = (sortedMap u32Nat (fun x : U64 => x.val) m).size := by
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList _ _ m h]; simp

@[step] theorem decode_always_loop_spec (b : Slice U8) (n : U64) (z : jam_collections.SortedMap U32 U64)
    (i : U64) (hb : 12 * n.val ≤ b.val.length) (hi : i.val ≤ n.val) (hz : MapInv u32Nat z)
    (hcap : z.val.length + (n.val - i.val) ≤ Usize.max) :
    host.accumulate.decode_always_loop b n z i ⦃ r =>
      MapInv u32Nat r ∧
      sortedMap u32Nat (fun x : U64 => x.val) r = (sortedMap u32Nat (fun x : U64 => x.val) z).insertMany
        ((List.range (n.val - i.val)).map fun t => alwaysAt (sbytes b) (i.val + t)) ⦄ := by
  unfold host.accumulate.decode_always_loop
  split
  · rename_i hlt
    have hlt' : i.val < n.val := hlt
    have hbl : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    case hmax => have := Bridge.Pvm.usize_max_lt; simp [U64.max, U64.numBits]; omega
    have hi2v : (UScalar.cast .Usize i1).val = 12 * i.val := by
      rw [cast_usize_of_le i1 (by omega), hi1]
    simp only [lift]
    step with Refines.JamCodec.decode_le_spec b (UScalar.cast .Usize i1) 4#usize (by simp)
      (by simp only [hi2v]; simp; omega) as ⟨i3, hi3⟩
    rw [hi2v] at hi3
    have hi3b : i3.val < 2 ^ 32 := by rw [hi3]; exact decodeLE4_lt _ _
    have hsv : (UScalar.cast .U32 i3).val = i3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨i4, hi4⟩
    case hmax => have := Bridge.Pvm.usize_max_lt; simp [U64.max, U64.numBits]; omega
    have hi5v : (UScalar.cast .Usize i4).val = 12 * i.val + 4 := by
      rw [cast_usize_of_le i4 (by omega), hi4, hi1]
    step with Refines.JamCodec.decode_le_spec b (UScalar.cast .Usize i4) 8#usize (by simp)
      (by simp only [hi5v]; simp; omega) as ⟨g, hg⟩
    rw [hi5v] at hg
    step with sortedMap_insert_u32 (fun x : U64 => x.val) z (UScalar.cast .U32 i3) g hz (by omega)
      as ⟨z1, hz1, hz1i⟩
    step as ⟨i6, hi6⟩
    have hl1 : z1.val.length ≤ z.val.length + 1 := by
      rw [length_eq_size z1 hz1i, length_eq_size z hz, hz1]
      exact Std.ExtTreeMap.size_insert_le
    step with decode_always_loop_spec b n z1 i6 hb (by omega) hz1i (by omega) as ⟨r, hr, hri⟩
    refine ⟨hr, ?_⟩
    rw [hri, hz1]
    have hsplit : n.val - i.val = (n.val - i6.val) + 1 := by omega
    rw [hsplit, List.range_succ_eq_map, List.map_cons, Std.ExtTreeMap.insertMany_cons]
    simp only [alwaysAt, hsv, hi3, hg, Nat.add_zero, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left; intro t _; simp only [hi6, Nat.succ_eq_add_one]
    have e1 : 12 * (i.val + 1 + t) = 12 * (i.val + (t + 1)) := by congr 1; omega
    rw [e1]
  · have : n.val - i.val = 0 := by scalar_tac
    simp [this, hz]
termination_by n.val - i.val
decreasing_by scalar_tac

theorem cast_u32_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [UScalarTy.numBits] at *; omega)

/-- `bless`'s permission, on numbers. -/
def allowedNat (id manager delegator registrar : Nat) (old : List Nat) (C m' v' r' : Nat) (asg : List Nat)
    (zeq : Bool) : Bool :=
  id == manager ||
    (m' == manager && (List.range C).all (fun i => asg.getD i 0 == old.getD i 0 || id == old.getD i 0) &&
     (v' == delegator || id == delegator) && (r' == registrar || id == registrar) && zeq)

theorem bless_allowed_spec (x : ctx.Implications) (cores m2 v2 r2 : U64) (asg : Slice U32)
    (z : jam_collections.SortedMap U32 U64) (hx : ImplInv x) (hz : MapInv u32Nat z) :
    host.accumulate.bless_allowed x cores m2 v2 r2 asg z ⦃ r =>
      r = allowedNat x.id.val x.state.manager.val x.state.delegator.val x.state.registrar.val
        (x.state.assigners.val.map (·.val)) cores.val m2.val v2.val r2.val (asg.val.map (·.val))
        (sortedMap u32Nat (fun v : U64 => v.val) z ==
          sortedMap u32Nat (fun v : U64 => v.val) x.state.always_acc) ⦄ := by
  unfold host.accumulate.bless_allowed allowedNat
  have hA := assigners_ok_loop_spec asg (alloc.vec.Vec.deref x.state.assigners) cores x.id true 0#u64 (by simp)
  have hZ := maps_equal_spec z x.state.always_acc hz hx.1.2
  have eA := ok_of_spec_eq (WP.spec_mono hA (fun r h => h.symm))
  have eZ := ok_of_spec_eq (WP.spec_mono hZ (fun r h => h.symm))
  simp only [host.accumulate.assigners_ok, eA, eZ, lift, bind_tc_ok, cast_u32_u64]
  have hval : ∀ a b : U32, (a = b) ↔ a.val = b.val := fun a b => ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
  have hval64 : ∀ a b : U64, (a = b) ↔ a.val = b.val := fun a b => ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
  simp only [bne_iff_ne, ne_eq, hval, hval64, cast_u32_u64, assignerOk, alloc.vec.Vec.deref, Nat.zero_add,
    Nat.sub_zero, Bool.true_and]
  by_cases c1 : x.id.val = x.state.manager.val <;> simp only [c1, ↓reduceIte, WP.spec_ok] <;> try simp [c1]
  by_cases c2 : m2.val = x.state.manager.val <;> simp only [c2, ↓reduceIte, WP.spec_ok] <;> try simp [c1, c2]
  simp only [List.all_eq, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  split
  · rename_i hP
    simp (disch := assumption) only [decide_eq_true, Bool.true_and]
    clear hA hZ eA eZ hval hval64 hP
    repeat' split
    all_goals simp only [WP.spec_ok]
    all_goals simp_all
  · rename_i hP
    simp (disch := assumption) only [decide_eq_false, Bool.false_and, Bool.and_false, Bool.or_false, WP.spec_ok]
    simp [c1]

theorem sortedMap_len_u32 (m : jam_collections.SortedMap U32 U64) :
    jam_collections.SortedMap.len jam_collections.U32.Insts.Jam_collectionsKey m ⦃ r => r = alloc.vec.Vec.len m ⦄ := by
  simp [jam_collections.SortedMap.len]

theorem bless_refused_spec (x : ctx.Implications) (cores m2 v2 r2 : U64) (asg : Slice U32)
    (z : jam_collections.SortedMap U32 U64) (ow n : U64) (hx : ImplInv x) (hz : MapInv u32Nat z) :
    host.accumulate.bless_refused x cores m2 v2 r2 asg z ow n ⦃ r =>
      r = (!allowedNat x.id.val x.state.manager.val x.state.delegator.val x.state.registrar.val
        (x.state.assigners.val.map (·.val)) cores.val m2.val v2.val r2.val (asg.val.map (·.val))
        (sortedMap u32Nat (fun v : U64 => v.val) z ==
          sortedMap u32Nat (fun v : U64 => v.val) x.state.always_acc) ||
        (decide (ow.val ≠ 2 ^ 64 - 1) && decide ((sortedMap u32Nat (fun v : U64 => v.val) z).size ≠ n.val))) ⦄ := by
  unfold host.accumulate.bless_refused
  step with bless_allowed_spec x cores m2 v2 r2 asg z hx hz as ⟨b, hb⟩
  rw [← hb]
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  split
  · rename_i hbt
    simp only [hbt, Bool.not_true, Bool.false_or]
    split
    · rename_i hm
      have : ow.val = 2 ^ 64 - 1 := by rw [hm, hMAX]
      simp [this]
    · rename_i hm
      have hm' : ow.val ≠ 2 ^ 64 - 1 := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hMAX]))
      have hl : z.val.length ≤ Usize.max := by scalar_tac
      have hl64 : z.val.length < 2 ^ 64 := by have := Bridge.Pvm.usize_max_lt; omega
      have hcast : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len z)).val = z.val.length := by
        rw [UScalar.cast_val_eq]; simp [alloc.vec.Vec.len, UScalarTy.numBits]; omega
      simp only [← length_eq_size z hz]
      step with sortedMap_len_u32 z as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = z.val.length := by rw [hi1, hi, hcast]
      split
      · rename_i hne
        have hne' : i1 ≠ n := by simpa using hne
        have : z.val.length ≠ n.val := fun e => hne' (UScalar.eq_of_val_eq (by rw [hi1v, e]))
        simp [this]; omega
      · rename_i heq
        have heq' : i1.val = n.val := by simpa using heq
        have : z.val.length = n.val := by rw [← hi1v, heq']
        simp [this]
  · rename_i hbf
    have : b = false := by simpa using hbf
    simp [this]

theorem not_service_ids_spec (m2 v2 r2 : U64) :
    host.accumulate.not_service_ids m2 v2 r2 ⦃ r =>
      r = decide (¬ (m2.val < 2 ^ 32 ∧ v2.val < 2 ^ 32 ∧ r2.val < 2 ^ 32)) ⦄ := by
  unfold host.accumulate.not_service_ids
  have h : (UScalar.cast UScalarTy.U64 core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
  step as ⟨i, hi⟩
  rw [hi] at *
  split
  · rename_i h1; have : ¬ m2.val < 2 ^ 32 := by have : m2.val > _ := h1; rw [h] at this; omega
    simp; omega
  · rename_i h1; have hm : m2.val < 2 ^ 32 := by have : ¬ m2.val > _ := h1; rw [h] at this; omega
    step as ⟨i1, hi1⟩
    rw [hi1] at *
    split
    · rename_i h2; have : ¬ v2.val < 2 ^ 32 := by have : v2.val > _ := h2; rw [h] at this; omega
      simp; omega
    · rename_i h2; have hv : v2.val < 2 ^ 32 := by have : ¬ v2.val > _ := h2; rw [h] at this; omega
      step as ⟨i2, hi2⟩
      rw [hi2] at *
      split
      · rename_i h3; have : ¬ r2.val < 2 ^ 32 := by have : r2.val > _ := h3; rw [h] at this; omega
        simp; omega
      · rename_i h3; have : r2.val < 2 ^ 32 := by have : ¬ r2.val > _ := h3; rw [h] at this; omega
        simp; omega

theorem extend_from_slice_u32_spec (v : alloc.vec.Vec U32) (s : Slice U32)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, h, _root_.dite_true]
  step*

theorem bless_assigners_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (aw : U64) (old : Slice U32) (cores : U64)
    (hC : cores.val < 2 ^ 32) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.bless_assigners inst m aw old cores ⦃ r =>
      r.map (fun v => v.val.map (·.val)) = Spec.Acc.blessAs μ aw.val cores.val (old.val.map (·.val)) ⦄ := by
  unfold host.accumulate.bless_assigners Spec.Acc.blessAs
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  split
  · rename_i h
    have : aw.val = 2 ^ 64 - 1 := by rw [h, hMAX]
    have hl : old.val.length ≤ Usize.max := by scalar_tac
    step with extend_from_slice_u32_spec (alloc.vec.Vec.new U32) old (by simp <;> omega) as ⟨v, hv⟩
    simp [this, hv]
  · rename_i h
    have hne : aw.val ≠ 2 ^ 64 - 1 := fun e => h (UScalar.eq_of_val_eq (by rw [e, hMAX]))
    simp only [hne, ↓reduceIte]
    step as ⟨l, hl⟩
    step with read_mem_spec inst R hok m μ hR aw l h64 as ⟨ob, hob⟩
    rw [hl] at hob
    rw [Spec.Acc.accReadMem_eq, ← Spec.Acc.readMem_eq, ← hob]
    cases ob with
    | none => simp
    | some b =>
      have hblen : 4 * cores.val ≤ (alloc.vec.Vec.deref b).val.length := by
        have := Spec.Acc.readMem_eq μ aw.val (4 * cores.val)
        rw [← hob] at this
        split at this
        · simp only [Option.map_some, Option.some.injEq] at this
          have := congrArg List.length this
          simp only [bytes, List.length_map, Spec.Pvm.length_readN] at this
          simp [alloc.vec.Vec.deref]; omega
        · simp at this
      unfold host.accumulate.decode_assigners
      step with decode_assigners_loop_spec (alloc.vec.Vec.deref b) old cores (alloc.vec.Vec.new U32) 0#u64
        hblen (by simp) (by simp; scalar_tac) as ⟨v, hv⟩
      simp only [Option.map_some, Option.some.injEq, WP.spec_ok]
      rw [hv]
      simp [assignerAt, sbytes, bytes, alloc.vec.Vec.deref]

theorem bless_always_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (ow n : U64)
    (old : jam_collections.SortedMap U32 U64) (hold : MapInv u32Nat old) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.bless_always inst m ow n old ⦃ r =>
      r.map (sortedMap u32Nat (fun v : U64 => v.val)) =
        (Spec.Acc.blessZs μ ow.val n.val (sortedMap u32Nat (fun v : U64 => v.val) old)).map
          (fun zs => Std.ExtTreeMap.ofList zs) ∧
      ∀ z, r = some z → MapInv u32Nat z ⦄ := by
  unfold host.accumulate.bless_always Spec.Acc.blessZs
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  split
  · rename_i h
    have : ow.val = 2 ^ 64 - 1 := by rw [h, hMAX]
    have hcl := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_u64 old
    simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hcl
    rw [hcl]
    simp only [this, ↓reduceIte]
    have e : (do let sm ← (ok old : Result (jam_collections.SortedMap U32 U64)); ok (some sm)) =
        (ok (some old) : Result (Option (jam_collections.SortedMap U32 U64))) := by simp
    rw [e, WP.spec_ok]
    simp only [Option.map_some, Option.some.injEq]
    refine ⟨?_, fun z hz => by cases hz; exact hold⟩
    rw [sortedMap_toList _ _ old hold]; rfl
  · rename_i h
    have hne : ow.val ≠ 2 ^ 64 - 1 := fun e => h (UScalar.eq_of_val_eq (by rw [e, hMAX]))
    simp only [hne, ↓reduceIte]
    step with mul_gas_spec 12#u64 n (by simp) as ⟨ol, hol⟩
    cases ol with
    | none =>
      simp only [GasIs] at hol
      rw [Spec.Acc.accReadMem_eq, not_readable_of_large μ ow.val _ (by simpa using hol)]
      simp
    | some len =>
      simp only [GasIs] at hol
      step with read_mem_spec inst R hok m μ hR ow len h64 as ⟨ob, hob⟩
      rw [hol] at hob
      rw [Spec.Acc.accReadMem_eq, ← Spec.Acc.readMem_eq]
      cases ob with
      | none => simp [← hob]
      | some b =>
        have hblen : 12 * n.val ≤ (alloc.vec.Vec.deref b).val.length := by
          have := Spec.Acc.readMem_eq μ ow.val (12 * n.val)
          rw [← hob] at this
          split at this
          · simp only [Option.map_some, Option.some.injEq] at this
            have := congrArg List.length this
            simp only [bytes, List.length_map, Spec.Pvm.length_readN] at this
            simp [alloc.vec.Vec.deref]; omega
          · simp at this
        have hn : n.val ≤ Usize.max := by
          have : (alloc.vec.Vec.deref b).val.length ≤ Usize.max := by scalar_tac
          omega
        unfold host.accumulate.decode_always
        step with sortedMap_empty_spec jam_collections.U32.Insts.Jam_collectionsKey u32Nat (fun v : U64 => v.val)
          as ⟨z0, hz0, hz0i⟩
        step with decode_always_loop_spec (alloc.vec.Vec.deref b) n z0 0#u64 hblen (by simp) hz0i
          (by rw [length_eq_size z0 hz0i, hz0]; simp; omega)
          as ⟨z, hzi, hz⟩
        simp only [WP.spec_ok, ← hob, Option.map_some, Option.some.injEq]
        refine ⟨?_, fun z' h' => by cases h'; exact hzi⟩
        rw [hz, hz0, ← Std.ExtTreeMap.ofList_eq_insertMany_empty, Spec.Acc.chunks_eq]
        congr 1
        simp only [List.map_map, Nat.zero_add, Nat.sub_zero]
        apply List.map_congr_left
        intro t _
        simp [alwaysAt, Function.comp_def, List.take_take, List.drop_take, List.drop_drop, sbytes, bytes,
          alloc.vec.Vec.deref, Nat.add_comm]

/-- A role register: the old holder for $2^{64} - 1$. -/
theorem role_spec (w : U64) (old : U32) :
    (if w = core.num.U64.MAX then ok (UScalar.cast .U64 old) else ok w) ⦃ r =>
      r.val = if w.val = 2 ^ 64 - 1 then old.val else w.val ⦄ := by
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  split
  · rename_i h; have : w.val = 2 ^ 64 - 1 := by rw [h, hMAX]
    simp [this, cast_u32_u64]
  · rename_i h; have : w.val ≠ 2 ^ 64 - 1 := fun e => h (UScalar.eq_of_val_eq (by rw [e, hMAX]))
    simp; omega

/-- $\Omega_B$, `bless`. -/
theorem host_bless_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (env : JAM.AccEnv) (henv : env.params = Bridge.Work.paramsOf params)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_bless inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.bless env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_bless
  have hC : env.params.coreCount = params.core_count.val := by rw [henv]; rfl
  have hCb := params.core_count.hBounds
  simp only [UScalarTy.numBits] at hCb
  step as ⟨mw, hmw⟩
  step as ⟨aw, haw⟩
  step as ⟨vw, hvw⟩
  step as ⟨rw, hrw⟩
  step as ⟨ow, how⟩
  step as ⟨n, hn⟩
  step as ⟨cores, hcores⟩
  have hcv : cores.val = params.core_count.val := by rw [hcores, cast_u32_u64]
  step with mul_gas_spec 20#u64 n (by simp) as ⟨g1, hg1⟩
  step with add_gas_spec 422#u64 g1 _ hg1 as ⟨g2, hg2⟩
  step with charge_spec gas g2 _ hg2 as ⟨cg, hcg⟩
  rw [Spec.Acc.bless_eq, reg7, reg8, reg9, reg10, reg11, reg12, ← hmw, ← haw, ← hvw, ← hrw, ← how, ← hn, hC]
  rw [show 422 + 20 * n.val = 422 + n.val * 20 by rw [Nat.mul_comm]] at hcg
  rw [charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step with bless_assigners_spec inst R hok m μ hR aw (alloc.vec.Vec.deref c.x.state.assigners) cores
      (by omega) h64 as ⟨oa, hoa⟩
    rw [hcv] at hoa
    have hA : (ctxOf c).1.state.assigners = (alloc.vec.Vec.deref c.x.state.assigners).val.map (·.val) := by
      simp [ctxOf, implicationsOf, partialStateOf, alloc.vec.Vec.deref]
    rw [hA, ← hoa]
    cases oa with
    | none => simp [Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some a =>
      step with bless_always_spec inst R hok m μ hR ow n c.x.state.always_acc hc.1.1.2 h64 as ⟨oz, hoz, hozi⟩
      have hZ : (ctxOf c).1.state.alwaysAcc = sortedMap u32Nat (fun v : U64 => v.val) c.x.state.always_acc := rfl
      rw [hZ]
      cases hb : Spec.Acc.blessZs μ ow.val n.val (sortedMap u32Nat (fun v : U64 => v.val) c.x.state.always_acc) with
      | none =>
        rw [hb] at hoz
        cases oz with
        | none => simp [Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
        | some z => simp at hoz
      | some zs =>
        rw [hb] at hoz
        cases oz with
        | none => simp at hoz
        | some z =>
          simp only [Option.map_some, Option.some.injEq] at hoz
          have hzi := hozi z rfl
          simp only [Option.map_some]
          step with role_spec mw c.x.state.manager as ⟨m2, hm2⟩
          step with role_spec vw c.x.state.delegator as ⟨v2, hv2⟩
          step with role_spec rw c.x.state.registrar as ⟨r2, hr2⟩
          step with bless_refused_spec c.x cores m2 v2 r2 (alloc.vec.Vec.deref a) z ow n hc.1 hzi as ⟨rb, hrb⟩
          unfold Spec.Acc.blessStep
          simp only [← hoz]
          have hX : (ctxOf c).1 = implicationsOf c.x := rfl
          simp only [hX, implicationsOf, partialStateOf, ← hm2, ← hv2, ← hr2]
          simp only [allowedNat, hcv, alloc.vec.Vec.deref] at hrb
          simp only [Slice.from_val] at hrb ⊢
          simp only [← hrb]
          cases hrbv : rb with
          | true =>
            simp only [↓reduceIte]
            step*
            simp only [AgreesAcc, hostStatusOf, true_and]
            exact ⟨⟨by simp_all [regsOf_set7], hR, by simp [ctxOf, implicationsOf, partialStateOf]⟩, hc⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            step with not_service_ids_spec m2 v2 r2 as ⟨b1, hb1⟩
            cases hb1v : b1 with
            | true =>
              have hns : ¬ (m2.val < 2 ^ 32 ∧ v2.val < 2 ^ 32 ∧ r2.val < 2 ^ 32) := by
                have := hb1; simp only [hb1v] at this; exact of_decide_eq_true this.symm
              simp only [↓reduceIte, hns, not_false_eq_true]
              step*
              simp only [AgreesAcc, hostStatusOf, true_and]
              exact ⟨⟨by simp_all [regsOf_set7], hR, by simp [ctxOf, implicationsOf, partialStateOf]⟩, hc⟩
            | false =>
              have hns : m2.val < 2 ^ 32 ∧ v2.val < 2 ^ 32 ∧ r2.val < 2 ^ 32 := by simpa [hb1v] using hb1
              simp only [Bool.false_eq_true, ↓reduceIte, hns, and_self, not_true_eq_false]
              step as ⟨i, hi⟩
              step as ⟨i1, hi1⟩
              step as ⟨i2, hi2⟩
              step as ⟨regs1, hregs1⟩
              have hiv : i.val = m2.val := by
                rw [hi, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
              have hi1v : i1.val = v2.val := by
                rw [hi1, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
              have hi2v : i2.val = r2.val := by
                rw [hi2, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
              simp only [AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [Spec.Acc.OK_eq, host.general.OK], hR, ?_⟩,
                ⟨⟨⟨hc.1.1.1, hzi⟩, hc.1.2⟩, hc.2⟩⟩
              simp [ctxOf, implicationsOf, partialStateOf, hiv, hi1v, hi2v]

end Refines.JamAccumulate

/-! `henv` only names the environment the parameters come from: every environment `e` with its
parameters replaced by `paramsOf params` meets it. -/

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc

theorem host_bless_env {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (e : JAM.AccEnv) (c : ctx.AccCtx) (hc : CtxInv c)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_bless inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.bless { e with params := Bridge.Work.paramsOf params } gas.val (regsOf regs) μ
        (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_bless_spec inst R hok gas regs m μ hR params _ rfl c hc h64

theorem host_assign_env {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (e : JAM.AccEnv) (c : ctx.AccCtx) (hc : CtxInv c)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_assign inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.assign { e with params := Bridge.Work.paramsOf params } gas.val (regsOf regs) μ
        (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_assign_spec inst R hok gas regs m μ hR params _ rfl c hc h64

theorem host_designate_env {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (e : JAM.AccEnv) (c : ctx.AccCtx) (hc : CtxInv c)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_designate inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.designate { e with params := Bridge.Work.paramsOf params } gas.val
        (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_designate_spec inst R hok gas regs m μ hR params _ rfl c hc h64

end Refines.JamAccumulate
