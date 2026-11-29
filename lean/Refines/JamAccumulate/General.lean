import Generated.JamAccumulate.Funs
import Spec.JamAccumulate.General
import Refines.JamPvm.Mem
import Refines.JamPvm.PsiH
import Refines.JamPvm.Init
import Refines.JamAccount
import Refines.JamWork
import Refines.JamHash.Blake2b

/-! # The general host functions refine jam-lean's (GP v0.8.1 Appendix B)

Each host function of `crates/jam-accumulate/src/host/general.rs` is generic over the memory it
sees (`jam_pvm::mem::Mem`). Each theorem holds for **every** instance `inst` and representation
relation `R` meeting the contract `Bridge.Pvm.MemOK inst R`: given `R m μ`, the function returns
without panicking, its exit reason, gas and registers are jam-lean's, and its memory represents
jam-lean's. The page memory meets the contract (`Refines.JamPvm.memory_memOK`), and so will the
recompiler's native region, with no change to these proofs.

The proofs use jam-lean only through `Spec/JamAccumulate/General.lean` (and the Spec lemmas of the
crates they call). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm

/-! ## Registers -/

theorem reg_regsOf (r : Std.Array U64 13#usize) (k : Nat) (hk : k < 13) :
    JAM.reg (regsOf r) ⟨k, hk⟩ = (r.val[k]'(by simp [hk])).val := by
  simp only [JAM.reg, regsOf, PVM.Regs.get]
  simp [Vector.getElem_mk, Refines.JamPvm.uint64_ofNat_toNat]

theorem regsOf_set7 (r : Std.Array U64 13#usize) (v : U64) :
    regsOf (Std.Array.set r 7#usize v) = JAM.setR7 (regsOf r) v.val := by
  apply Vector.ext
  intro i hi
  simp only [regsOf, JAM.setR7, Vector.getElem_set, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map, Std.Array.set_val_eq]
  rw [List.getElem_set]
  by_cases h : i = 7 <;> simp [h]

/-! ## Gas -/

/-- A Rust gas cost as jam-lean's natural $g$: the value, or `none` for $g \ge 2^{64}$. -/
def GasIs (g : Option U64) (G : Nat) : Prop :=
  match g with
  | some x => x.val = G
  | none => 2 ^ 64 ≤ G

/-- $\mathcal{G}(L, \ell)$ for $L < 2^{20}$, or `none` when it is at least $2^{64}$. -/
theorem mem_gas_spec (l len : U64) (hl : l.val < 2 ^ 20) :
    host.general.mem_gas l len ⦃ r => GasIs r (JAM.memGas l.val len.val) ⦄ := by
  unfold host.general.mem_gas
  have hlen : len.val < 2 ^ 64 := by scalar_tac
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hMAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax, U64.numBits]
  have hrlt : len.val % 1024 < 1024 := Nat.mod_lt _ (by omega)
  have hr : l.val * (len.val % 1024) ≤ (2 ^ 20) * 1023 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsplit : l.val * len.val + 1023 = 1024 * (l.val * (len.val / 1024)) + (l.val * (len.val % 1024) + 1023) := by
    conv_lhs => rw [← Nat.div_add_mod len.val 1024]
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have hceil : JAM.memGas l.val len.val = l.val * (len.val / 1024) + (l.val * (len.val % 1024) + 1023) / 1024 := by
    rw [Spec.Acc.memGas_eq, hsplit]; omega
  rw [hceil]
  have hlo : (l.val * (len.val % 1024) + 1023) / 1024 ≤ 2 ^ 20 := by omega
  step as ⟨q, hq⟩
  step as ⟨i, hi⟩
  have hiv : i.val = len.val % 1024 := by simp_all
  have hli : l.val * i.val ≤ 2 ^ 20 * 1023 := by rw [hiv]; exact hr
  step as ⟨i1, hi1⟩
  have hi1b : i1.val + 1023 ≤ U64.max := by rw [hmax, hi1]; omega
  step as ⟨i2, hi2⟩
  step as ⟨lo, hlo'⟩
  have hlov : lo.val = (l.val * (len.val % 1024) + 1023) / 1024 := by simp_all
  split
  · rename_i hl0
    have hl0' : l.val ≠ 0 := by
      intro h
      have : l = 0#u64 := UScalar.eq_of_val_eq (by simp [h])
      simp [this] at hl0
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = (2 ^ 64 - 1 - lo.val) / l.val := by simp_all
    split
    · rename_i hgt
      have hgt' : (2 ^ 64 - 1 - lo.val) / l.val < q.val := by scalar_tac
      have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hl0')).1 hgt'
      simp only [WP.spec_ok, GasIs]
      have e1 : l.val * (len.val / 1024) = q.val * l.val := by rw [hq, Nat.mul_comm]
      rw [e1, ← hlov]
      omega
    · rename_i hle
      have hle' : q.val ≤ (2 ^ 64 - 1 - lo.val) / l.val := by scalar_tac
      have hm : l.val * q.val ≤ 2 ^ 64 - 1 - lo.val := by
        have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl0')).1 hle'
        rw [Nat.mul_comm]; exact this
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      simp only [WP.spec_ok, GasIs]
      simp_all
  · rename_i hl0
    have hl0' : l.val = 0 := by scalar_tac
    step*
    simp only [GasIs]; simp_all

/-- `add_gas`: $a + b$ as a gas cost. -/
theorem add_gas_spec (a : U64) (b : Option U64) (B : Nat) (hb : GasIs b B) :
    host.general.add_gas a b ⦃ r => GasIs r (a.val + B) ⦄ := by
  unfold host.general.add_gas
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have ha := a.hBounds
  cases b with
  | none => simp only [GasIs] at hb ⊢; simp only [WP.spec_ok]; omega
  | some b =>
    simp only [GasIs] at hb
    have := b.hBounds
    step* <;> simp_all [GasIs, U64.max, U64.numBits, core.num.U64.MAX, U64.rMax] <;> omega

/-- The common rules' charge: `none` exactly when $\varrho < g$, else $\varrho - g$. -/
theorem charge_spec (gas : U64) (g : Option U64) (G : Nat) (hg : GasIs g G) :
    host.general.charge gas g ⦃ r => r.map (·.val) = if gas.val < G then none else some (gas.val - G) ⦄ := by
  unfold host.general.charge
  have := gas.hBounds
  cases g with
  | none =>
    simp only [GasIs] at hg
    simp only [WP.spec_ok, Option.map_none]
    rw [if_pos (by scalar_tac)]
  | some x =>
    simp only [GasIs] at hg
    subst hg
    dsimp only
    by_cases h : gas.val < x.val
    · have h' : gas < x := h
      simp only [h', ↓reduceIte, WP.spec_ok, Option.map_none]
      rw [if_pos h]
    · have h' : ¬ gas < x := h
      simp only [h', ↓reduceIte]
      step*
      simp_all

/-! ## Memory ranges -/

/-- Page `q`'s access, readable or writable. -/
def pageOk (μ : PVM.Memory) (write : Bool) (q : Nat) : Bool :=
  if write then μ.writable (q * 4096) else μ.readable (q * 4096)

/-- The page loop of `range_ok`: pages `p..=last` all accessible. -/
@[step] theorem range_ok_loop_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (write : Bool) (last p : U64)
    (hlast : last.val < 2 ^ 20) (hp : p.val ≤ last.val + 1) :
    host.general.range_ok_loop inst m write last p ⦃ b =>
      b = (List.range' p.val (last.val + 1 - p.val)).all (pageOk μ write) ⦄ := by
  unfold host.general.range_ok_loop
  simp only [host.general.PAGE]
  split
  · rename_i hle
    have hpl : p.val ≤ last.val := hle
    have e : last.val + 1 - p.val = (last.val + 1 - (p.val + 1)) + 1 := by omega
    rw [e, List.range'_succ, List.all_cons]
    step as ⟨i, hi⟩
    step as ⟨addr, haddr⟩
    have hav : addr.val = p.val * 4096 := by
      rw [haddr, UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    cases write
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step with hok.2.1 m μ addr hR as ⟨b, hb⟩
      rw [hav] at hb
      split
      · rename_i hb1
        step*
        simp_all [pageOk]
      · rename_i hb1
        simp_all [pageOk]
    · simp only [↓reduceIte]
      step with hok.2.2.1 m μ addr hR as ⟨b, hb⟩
      rw [hav] at hb
      split
      · rename_i hb1
        step*
        simp_all [pageOk]
      · rename_i hb1
        simp_all [pageOk]
  · rename_i hgt
    have : p.val = last.val + 1 := by scalar_tac
    simp [this]
termination_by last.val + 1 - p.val
decreasing_by all_goals (simp at *; omega)

/-- `range_ok`: $\mathbb{N}_{a \dots + n}$ all readable (or writable), as jam-lean checks it. -/
theorem range_ok_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a n : U64) (write : Bool) :
    host.general.range_ok inst m a n write ⦃ b =>
      b = (n.val == 0 || (a.val + n.val ≤ 2 ^ 32 &&
        (List.range ((a.val + n.val - 1) / 4096 + 1 - a.val / 4096)).all
          fun k => pageOk μ write (a.val / 4096 + k))) ⦄ := by
  unfold host.general.range_ok
  simp only [host.general.PAGE]
  have ha := a.hBounds; have hn := n.hBounds
  split
  · rename_i h0
    have : n.val = 0 := by scalar_tac
    simp [this]
  · rename_i h0
    have hn0 : n.val ≠ 0 := fun e => h0 (by scalar_tac)
    step as ⟨t, ht⟩
    have htv : t.val = 2 ^ 32 := by simp [ht, U64.size, U64.numBits]
    split
    · rename_i hat
      have : ¬ a.val + n.val ≤ 4294967296 := by scalar_tac
      simp [hn0, this]
    · rename_i hat
      step as ⟨i1, hi1⟩
      split
      · rename_i hgt
        have : ¬ a.val + n.val ≤ 4294967296 := by scalar_tac
        simp [hn0, this]
      · rename_i hle
        have hfit : a.val + n.val ≤ 2 ^ 32 := by scalar_tac
        step*
        have hnz : (n.val == 0) = false := by simpa using hn0
        rw [b_post, hnz, Bool.false_or, decide_eq_true hfit, Bool.true_and, List.range'_eq_map_range,
          List.all_map, first_post, last_post, i3_post, i2_post]
        rfl

/-- $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}_\mu$. -/
theorem range_readable_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a n : U64) :
    host.general.range_readable inst m a n ⦃ b => b = μ.rangeReadable a.val n.val ⦄ := by
  unfold host.general.range_readable
  step with range_ok_spec inst R hok m μ hR a n false as ⟨b, hb⟩
  rw [hb, Spec.Acc.rangeReadable_eq]
  rfl

/-- $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}^\ast_\mu$. -/
theorem range_writable_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a n : U64) :
    host.general.range_writable inst m a n ⦃ b => b = μ.rangeWritable a.val n.val ⦄ := by
  unfold host.general.range_writable
  step with range_ok_spec inst R hok m μ hR a n true as ⟨b, hb⟩
  rw [hb, Spec.Acc.rangeWritable_eq]
  rfl

/-- $\mu_{o \dots + n}$ if readable (on a 64-bit target). -/
theorem read_mem_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (o n : U64)
    (h64 : 2 ^ 32 < Usize.max) :
    host.general.read_mem inst m o n ⦃ r => r.map bytes = JAM.AccHost.readMem μ o.val n.val ⦄ := by
  unfold host.general.read_mem
  step with range_readable_spec inst R hok m μ hR o n as ⟨b, hb⟩
  rw [Spec.Acc.readMem_eq, ← hb]
  split
  · rename_i hbt
    have hrr : μ.rangeReadable o.val n.val = true := hb ▸ hbt
    split
    · rename_i hn
      have hfit : o.val + n.val ≤ 2 ^ 32 := by
        rw [Spec.Acc.rangeReadable_eq] at hrr
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hrr
        rcases hrr with h | ⟨h, _⟩
        · exact absurd h (by scalar_tac)
        · exact h
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hiv : i.val = o.val := by
        rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      have hi1v : i1.val = n.val := by
        rw [hi1, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := h64; scalar_tac)
      step with Refines.JamPvm.mem_read_n_spec inst R hok m μ hR i i1 (alloc.vec.Vec.new U8)
        (by simp; scalar_tac) as ⟨out, hout⟩
      simp only [Option.map_some, Option.some.injEq]
      rw [← hiv, ← hi1v]
      have e : (alloc.vec.Vec.new U8).val = [] := rfl
      rw [e, List.map_nil, List.nil_append] at hout
      rw [← hout]; rfl
    · rename_i hn
      have : n.val = 0 := by scalar_tac
      simp [this, bytes, Spec.Pvm.readN_eq]
  · simp

/-! ## The shared tail `write_value` -/

theorem NONE_val : (host.general.NONE).val = JAM.Result.NONE := by
  simp [host.general.NONE, JAM.Result.NONE, core.num.U64.MAX, U64.rMax, U64.numBits]

/-- The default host-call result, as jam-lean's `charged` passes it to the body. -/
def outOf (gas : Nat) (regs : Std.Array U64 13#usize) (μ : PVM.Memory) : JAM.HostOut Unit :=
  ⟨.cont, gas, regsOf regs, μ, ()⟩

theorem slice_len_lt64 (v : Slice U8) : v.val.length < 2 ^ 64 := by
  have := Refines.JamCodec.slice_len_lt v; simpa using this

/-- `write_value` on a known value: jam-lean's `writeValue` on `.ok`. -/
theorem write_value_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (v : Option (Slice U8)) (o f0 z : U64) :
    host.general.write_value inst gas regs m v o f0 z ⦃ r =>
      let out := JAM.writeValue (outOf gas.val regs μ) (.ok (v.map sbytes)) o.val f0.val z.val
      hostStatusOf r.1.1 = out.status ∧ r.1.2.val = out.gas ∧ regsOf r.2.1 = out.regs ∧
        R r.2.2 out.mem ⦄ := by
  unfold host.general.write_value
  rw [Spec.Acc.writeValue_ok]
  simp only [outOf]
  cases v with
  | none =>
    simp only [Option.map_none, Std.bind_ok]
    rw [if_neg (by scalar_tac), Std.bind_ok]
    step as ⟨i, hi⟩
    rw [if_neg (by scalar_tac), Std.bind_ok]
    step with range_writable_spec inst R hok m μ hR o i as ⟨b, hb⟩
    have hi0 : i.val = 0 := by scalar_tac
    have hz : min z.val (0 - min f0.val 0) = 0 := by simp
    have hw0 : μ.rangeWritable o.val 0 = true := by simp [Spec.Acc.rangeWritable_eq]
    rw [hi0] at hb
    simp only [hz, hb, hw0, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    step as ⟨r1, hr1⟩
    simp only [WP.spec_ok, hostStatusOf, true_and]
    refine ⟨?_, hR⟩
    rw [hr1, regsOf_set7, NONE_val]
  | some w =>
    simp only [Option.map_some, Std.bind_ok]
    have hwl := slice_len_lt64 w
    have hsl : (sbytes w).length = w.val.length := by simp [sbytes]
    simp only [hsl]
    have hL : (UScalar.cast UScalarTy.U64 w.len : U64).val = w.val.length := by
      rw [UScalar.cast_val_eq]; simp [Slice.len]; omega
    obtain ⟨f, hf, hfv⟩ : ∃ f : U64, (if f0 < UScalar.cast UScalarTy.U64 w.len then ok f0
        else ok (UScalar.cast UScalarTy.U64 w.len) : Result U64) = ok f ∧
        f.val = min f0.val w.val.length := by
      split
      · exact ⟨_, rfl, by scalar_tac⟩
      · exact ⟨_, rfl, by scalar_tac⟩
    rw [hf, Std.bind_ok]
    step as ⟨i, hi⟩
    obtain ⟨l, hl, hlv⟩ : ∃ l : U64, (if z < i then ok z else ok i : Result U64) = ok l ∧
        l.val = min z.val (w.val.length - min f0.val w.val.length) := by
      split
      · exact ⟨_, rfl, by scalar_tac⟩
      · exact ⟨_, rfl, by scalar_tac⟩
    rw [hl, Std.bind_ok]
    step with range_writable_spec inst R hok m μ hR o l as ⟨b, hb⟩
    rw [hlv] at hb
    split
    · rename_i hbt
      have hrw : μ.rangeWritable o.val (min z.val (w.val.length - min f0.val w.val.length)) = true :=
        hb ▸ hbt
      simp only [hrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step as ⟨x, back, hback, hx⟩
      step as ⟨i2, hi2⟩
      have hreg : regsOf (back i2) = JAM.setR7 (regsOf regs) w.val.length := by
        rw [hx, regsOf_set7, hi2, hL]
      split
      · rename_i hl0
        have hfit : o.val + l.val ≤ 2 ^ 32 := by
          rw [hlv]
          rw [Spec.Acc.rangeWritable_eq] at hrw
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hrw
          rcases hrw with h | ⟨h, _⟩
          · exact absurd h (by rw [← hlv]; scalar_tac)
          · exact h
        have hfl : f.val + l.val ≤ w.val.length := by rw [hfv, hlv]; omega
        have hwu : w.val.length ≤ Usize.max := w.property
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have hi3v : i3.val = o.val := by
          rw [hi3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
        have hi4v : i4.val = f.val := by
          rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
        have hi6v : i6.val = f.val + l.val := by
          rw [hi6, UScalar.cast_val_eq, hi5]; exact Nat.mod_eq_of_lt (by scalar_tac)
        step as ⟨sl, hsl1, hsl2⟩
        step with Refines.JamPvm.mem_write_n_spec inst R hok m μ hR i3 sl as ⟨m1, hm1⟩
        simp only [WP.spec_ok, hostStatusOf, true_and]
        refine ⟨hreg, ?_⟩
        have hs : sbytes sl = ((sbytes w).drop f.val).take l.val := by
          simp only [sbytes, hsl1, hi4v, hi6v, List.slice, List.map_take, List.map_drop]
          congr 1; omega
        rw [hs, hi3v, hfv, hlv] at hm1
        exact hm1
      · rename_i hl0
        have hl00 : l.val = 0 := by scalar_tac
        simp only [WP.spec_ok, hostStatusOf, true_and]
        refine ⟨hreg, ?_⟩
        rw [← hlv, hl00]
        simpa [Spec.Pvm.writeN_nil] using hR
    · rename_i hbf
      have hrw : μ.rangeWritable o.val (min z.val (w.val.length - min f0.val w.val.length)) = false := by
        rw [← hb]; simpa using hbf
      simp only [hrw, Bool.not_false, ↓reduceIte, WP.spec_ok, hostStatusOf, true_and]
      exact hR

/-! ## The host functions -/

/-- How a charge result decides jam-lean's `charged`: `none` is $\varrho < g$. -/
theorem charged_of_charge {X : Type} {gas : U64} {G : Nat} {c : Option U64}
    (hc : c.map (·.val) = if gas.val < G then none else some (gas.val - G))
    (ω : PVM.Regs) (μ : PVM.Memory) (x : X) (body : JAM.HostOut X → JAM.HostOut X) :
    JAM.charged G gas.val ω μ x body =
      match c with
      | none => ⟨.oog, 0, ω, μ, x⟩
      | some g => body ⟨.cont, g.val, ω, μ, x⟩ := by
  rw [Spec.Acc.charged_eq]
  cases c with
  | none =>
    simp only [Option.map_none] at hc
    split at hc
    · rename_i h; simp [h]
    · simp at hc
  | some g =>
    simp only [Option.map_some] at hc
    split at hc
    · simp at hc
    · rename_i h; simp only [Option.some.injEq] at hc; simp [h, hc]

/-- $\Omega_G$, `gas`. Registers and gas only; memory is untouched. -/
theorem host_gas_spec (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory) :
    host.general.host_gas gas regs ⦃ r =>
      let o := JAM.hostGas gas.val (regsOf regs) μ ()
      hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2 = o.regs ⦄ := by
  unfold host.general.host_gas
  step with charge_spec gas (some 48#u64) 48 (by simp [GasIs]) as ⟨c, hc⟩
  rw [Spec.Acc.hostGas_eq, charged_of_charge hc]
  cases c with
  | none => simp [hostStatusOf]
  | some g =>
    step as ⟨r1, hr1⟩
    simp only [WP.spec_ok, hostStatusOf, true_and]
    rw [hr1, regsOf_set7]

/-! ## Accounts as the host functions see them -/

open Bridge.Account Bridge.JamCollections in
/-- The account $\varphi_7$ names. -/
theorem named_account_spec (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (w : U64) (hd : MapInv u32Nat d) :
    host.general.named_account this d w ⦃ r =>
      r.map accountOf = JAM.namedAccount (accountOf this) (accountsOf d) w.val ⦄ := by
  unfold host.general.named_account
  rw [Spec.Acc.namedAccount_eq]
  have hw := w.hBounds
  split
  · rename_i h
    have : w.val = 2 ^ 64 - 1 := by rw [h]; simp [core.num.U64.MAX, U64.rMax, U64.numBits]
    simp [this]
  · rename_i h
    have hne : w.val ≠ 2 ^ 64 - 1 := fun e => h (by
      apply UScalar.eq_of_val_eq; rw [e]; simp [core.num.U64.MAX, U64.rMax, U64.numBits])
    rw [if_neg hne]
    step as ⟨i, hi⟩
    have hiv : i.val = 2 ^ 32 - 1 := by
      rw [hi, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
    split
    · rename_i hgt
      have : ¬ w.val < 2 ^ 32 := by scalar_tac
      simp only [WP.spec_ok, Option.map_none, accountsOf, sortedMap, Std.ExtTreeMap.get?_eq_getElem?]
      symm
      apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
      simp only [List.map_map, List.contains_eq_any_beq, List.any_eq_false, List.mem_map,
        Function.comp_apply, beq_iff_eq]
      rintro x ⟨e, _, rfl⟩
      simp only [entry, u32Nat]
      intro hx
      have := e.key.hBounds
      simp [UScalarTy.numBits] at this
      omega
    · rename_i hle
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = w.val := by
        rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      step with Refines.JamCollections.sortedMap_get_spec _ u32Nat accountOf
        Refines.JamCollections.u32_keyRefines d i1 hd as ⟨o, ho⟩
      rw [ho, Std.ExtTreeMap.get?_eq_getElem?]
      simp [accountsOf, u32Nat, hi1v]

open Bridge.Account Bridge.JamCollections in
/-- The octets `info` returns. -/
theorem info_value_spec (a : jam_account.ServiceAccount) :
    host.general.info_value a ⦃ r => bytes r = JAM.infoValue (accountOf a) ⦄ := by
  unfold host.general.info_value
  rw [Spec.Acc.infoValue_eq]
  step as ⟨s, hs⟩
  step with extend_from_slice_u8_spec (alloc.vec.Vec.new U8) s (by simp [hs, Array.to_slice]; scalar_tac) as ⟨o0, h0⟩
  have l0 : o0.val.length = 32 := by simp [h0, hs, Array.to_slice]
  step as ⟨c1, hc1⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c1 o0 (by simp; scalar_tac) as ⟨o1, h1⟩
  have l1 := Refines.JamCodec.bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step as ⟨c2, hc2⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c2 o1 (by simp; scalar_tac) as ⟨o2, h2⟩
  have l2 := Refines.JamCodec.bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.balance o2 (by simp; scalar_tac) as ⟨o3, h3⟩
  have l3 := Refines.JamCodec.bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.supervisor_balance o3 (by simp; scalar_tac) as ⟨o4, h4⟩
  have l4 := Refines.JamCodec.bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step with Refines.JamAccount.min_balance_spec a as ⟨mb, hmb⟩
  step as ⟨c5, hc5⟩
  have hc5v : c5.val = (accountOf a).minBalance % 2 ^ 64 := by rw [hc5, UScalar.cast_val_eq, hmb]; rfl
  step with Refines.JamCodec.encode_fixed_spec 8#usize c5 o4 (by simp; scalar_tac) as ⟨o5, h5⟩
  have l5 := Refines.JamCodec.bytes_length_of h5; rw [Spec.Codec.length_fixed] at l5
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.min_acc_gas o5 (by simp; scalar_tac) as ⟨o6, h6⟩
  have l6 := Refines.JamCodec.bytes_length_of h6; rw [Spec.Codec.length_fixed] at l6
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.min_memo_gas o6 (by simp; scalar_tac) as ⟨o7, h7⟩
  have l7 := Refines.JamCodec.bytes_length_of h7; rw [Spec.Codec.length_fixed] at l7
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.octets o7 (by simp; scalar_tac) as ⟨o8, h8⟩
  have l8 := Refines.JamCodec.bytes_length_of h8; rw [Spec.Codec.length_fixed] at l8
  step as ⟨c9, hc9⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c9 o8 (by simp; scalar_tac) as ⟨o9, h9⟩
  have l9 := Refines.JamCodec.bytes_length_of h9; rw [Spec.Codec.length_fixed] at l9
  step with Refines.JamCodec.encode_fixed_spec 8#usize a.gratis o9 (by simp; scalar_tac) as ⟨o10, h10⟩
  have l10 := Refines.JamCodec.bytes_length_of h10; rw [Spec.Codec.length_fixed] at l10
  step as ⟨c11, hc11⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c11 o10 (by simp; scalar_tac) as ⟨o11, h11⟩
  have l11 := Refines.JamCodec.bytes_length_of h11; rw [Spec.Codec.length_fixed] at l11
  step as ⟨c12, hc12⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c12 o11 (by simp; scalar_tac) as ⟨o12, h12⟩
  have l12 := Refines.JamCodec.bytes_length_of h12; rw [Spec.Codec.length_fixed] at l12
  step as ⟨c13, hc13⟩
  step with Refines.JamCodec.encode_fixed_spec 4#usize c13 o12 (by simp; scalar_tac) as ⟨o13, h13⟩
  have l13 := Refines.JamCodec.bytes_length_of h13; rw [Spec.Codec.length_fixed] at l13
  rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have e0 : bytes o0 = octets32 a.code_hash := by simp [bytes, h0, hs, Array.to_slice, octets32]
  rw [e0, hc1, hc2, hc9, hc11, hc12, hc13, Refines.JamWork.u32_cast64, Refines.JamWork.u32_cast64,
    Refines.JamWork.u32_cast64, Refines.JamWork.u32_cast64, Refines.JamWork.u32_cast64,
    Refines.JamWork.u32_cast64, hc5v, show (2 : Nat) ^ 64 = 2 ^ (8 * 8) from rfl, Spec.Acc.fixed_mod]
  simp only [List.append_assoc, accountOf]

/-! ## Register reads at the literal indices -/

theorem reg7 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 7 = (r.val[7]'(by simp)).val :=
  reg_regsOf r 7 (by decide)
theorem reg8 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 8 = (r.val[8]'(by simp)).val :=
  reg_regsOf r 8 (by decide)
theorem reg9 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 9 = (r.val[9]'(by simp)).val :=
  reg_regsOf r 9 (by decide)
theorem reg10 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 10 = (r.val[10]'(by simp)).val :=
  reg_regsOf r 10 (by decide)
theorem reg11 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 11 = (r.val[11]'(by simp)).val :=
  reg_regsOf r 11 (by decide)
theorem reg12 (r : Std.Array U64 13#usize) : JAM.reg (regsOf r) 12 = (r.val[12]'(by simp)).val :=
  reg_regsOf r 12 (by decide)

/-- A Rust host-call result agrees with jam-lean's `HostOut`, its memory through `R`. -/
def Agrees {M : Type} (R : M → PVM.Memory → Prop)
    (r : (jam_pvm.psi_h.HostStatus × U64) × Std.Array U64 13#usize × M) (o : JAM.HostOut Unit) : Prop :=
  hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2.1 = o.regs ∧ R r.2.2 o.mem

open Bridge.Account Bridge.JamCollections in
/-- $\Omega_I$, `info`. -/
theorem host_info_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : MapInv u32Nat d) :
    host.general.host_info inst gas regs m this d ⦃ r =>
      Agrees R r (JAM.hostInfo gas.val (regsOf regs) μ (accountOf this) (accountsOf d) ()) ⦄ := by
  unfold host.general.host_info
  step with charge_spec gas (some 703#u64) 703 (by simp [GasIs]) as ⟨c, hc⟩
  rw [Spec.Acc.hostInfo_eq, charged_of_charge hc]
  cases c with
  | none => simp [Agrees, hostStatusOf, hR]
  | some g =>
    dsimp only
    step as ⟨o1, ho1⟩
    step as ⟨f0, hf0⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    rw [reg7, reg8, reg9, reg10, ← ho1, ← hf0, ← hz, ← hw]
    step with named_account_spec this d w hd as ⟨na, hna⟩
    rw [← hna]
    cases na with
    | none =>
      have := write_value_spec inst R hok g regs m μ hR none o1 f0 z
      simpa [Agrees, outOf] using this
    | some a =>
      step with info_value_spec a as ⟨v, hv⟩
      have := write_value_spec inst R hok g regs m μ hR (some (alloc.vec.Vec.deref v)) o1 f0 z
      simp only [Option.map_some, Refines.JamAccount.sbytes_deref, hv] at this
      simpa [Agrees, outOf] using this

open Bridge.JamCollections in
/-- The value `SortedMap::get` returns is one of the map's values. -/
theorem sortedMap_get_mem_u32 {V : Type} (m : jam_collections.SortedMap U32 V) (k : U32)
    (h : MapInv u32Nat m) :
    jam_collections.SortedMap.get jam_collections.U32.Insts.Jam_collectionsKey m k
      ⦃ r => ∀ v, r = some v → ∃ e ∈ m.val, e.value = v ⦄ := by
  unfold jam_collections.SortedMap.get
  step with Refines.JamCollections.sortedMap_find_spec _ u32Nat Refines.JamCollections.u32_keyRefines m k h as ⟨found, i, hf⟩
  unfold Refines.JamCollections.Found at hf
  split
  · simp only [↓reduceIte, *] at hf
    obtain ⟨hi, _⟩ := hf
    step*
    intro v hv
    simp only [Option.some.injEq] at hv
    exact ⟨_, List.getElem_mem hi, by simp_all⟩
  · simp

/-- `host_lookup`'s copy of the 32 hash octets. -/
@[step] theorem host_lookup_loop_spec (hv : alloc.vec.Vec U8) (h : Std.Array U8 32#usize) (i : Usize)
    (hl : hv.val.length = 32) (hi : i.val ≤ 32) :
    host.general.host_lookup_loop hv h i ⦃ r => r.val = h.val.take i.val ++ hv.val.drop i.val ⦄ := by
  unfold host.general.host_lookup_loop
  split
  · step*
    rw [r_post, i2_post, a_post]
    apply List.ext_getElem
    · simp [hl]; omega
    · intro j h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i1_post]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : i.val = 32 := by scalar_tac
    simp [this, hl]
termination_by 32 - i.val
decreasing_by scalar_tac

open Bridge.Account Bridge.JamCollections in
/-- The account $\varphi_7$ names carries the account invariant. -/
theorem named_account_inv (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (w : U64)
    (hthis : AcctInv this) (hd : AccountsInv d) :
    host.general.named_account this d w ⦃ r => ∀ a, r = some a → AcctInv a ⦄ := by
  unfold host.general.named_account
  split
  · simp [hthis]
  · step as ⟨i, hi⟩
    split
    · simp
    · step as ⟨i1, hi1⟩
      step with sortedMap_get_mem_u32 d i1 hd.1 as ⟨o, ho⟩
      rename_i a ha
      obtain ⟨e, he, rfl⟩ := ho a ha
      exact hd.2 e he

open Bridge.Account Bridge.JamCollections in
/-- $\Omega_L$, `lookup`. -/
theorem host_lookup_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hthis : AcctInv this) (hd : AccountsInv d) (h64 : 2 ^ 32 < Usize.max) :
    host.general.host_lookup inst gas regs m this d ⦃ r =>
      Agrees R r (JAM.hostLookup gas.val (regsOf regs) μ (accountOf this) (accountsOf d) ()) ⦄ := by
  unfold host.general.host_lookup
  step as ⟨i, hi⟩
  step with mem_gas_spec 248#u64 i (by simp) as ⟨i1, hi1⟩
  step with add_gas_spec 600#u64 i1 as ⟨o, ho⟩
  step with charge_spec gas o (600 + JAM.memGas 248 (JAM.reg (regsOf regs) 11))
    (by cases o <;> simp_all [GasIs, reg11]) as ⟨c, hc⟩
  rw [Spec.Acc.hostLookup_eq, charged_of_charge hc]
  cases c with
  | none => simp [Agrees, hostStatusOf, hR]
  | some g =>
    dsimp only
    step as ⟨o2, ho2⟩
    step as ⟨f0, hf0⟩
    step as ⟨i2, hi2⟩
    rw [reg7, reg8, reg9, reg10, reg11, ← ho2, ← hf0, ← hi2, ← hi]
    step with read_mem_spec inst R hok m μ hR i2 32#u64 h64 as ⟨o3, ho3⟩
    rw [Spec.Acc.readMem_eq] at ho3
    cases o3 with
    | none =>
      simp only [Option.map_none] at ho3
      split at ho3
      · simp at ho3
      · rename_i hnr
        simp [hnr, Spec.Acc.writeValue_error, Agrees, hostStatusOf, hR]
    | some hv =>
      simp only [Option.map_some] at ho3
      split at ho3
      · rename_i hrd
        simp only [Option.some.injEq] at ho3
        have hl : hv.val.length = 32 := by
          have := congrArg List.length ho3
          simpa [bytes, Spec.Pvm.length_readN] using this
        step as ⟨h1, hh1⟩
        have hk : octets32 h1 = μ.readN i2.val 32 := by
          rw [← ho3]; simp [octets32, bytes, hh1]
        step as ⟨w, hw⟩
        rw [← hw]
        simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step with WP.spec_and (named_account_spec this d w hd.1)
          (named_account_inv this d w hthis hd) as ⟨na, hna, hinv⟩
        rw [← hna]
        cases na with
        | none =>
          have := write_value_spec inst R hok g regs m μ hR none o2 f0 i
          simpa [Agrees, outOf] using this
        | some a =>
          have ha := hinv a rfl
          step with Refines.JamCollections.sortedMap_get_spec _ octets32 bytes
            Refines.JamCollections.octets32_keyRefines a.preimages h1 ha.2 as ⟨p, hp⟩
          simp only [Option.map_some, Option.bind_some, accountOf, Std.ExtTreeMap.get?_eq_getElem?]
          rw [← hk, ← hp]
          cases p with
          | none =>
            have := write_value_spec inst R hok g regs m μ hR none o2 f0 i
            simpa [Agrees, outOf] using this
          | some p =>
            have := write_value_spec inst R hok g regs m μ hR (some (alloc.vec.Vec.deref p)) o2 f0 i
            simp only [Option.map_some, Refines.JamAccount.sbytes_deref] at this
            simpa [Agrees, outOf] using this
      · simp at ho3

/-- A readable range has length at most $2^{32}$. -/
theorem len_le_of_readable (μ : PVM.Memory) (o n : Nat) (h : μ.rangeReadable o n = true) :
    n ≤ 2 ^ 32 := by
  rw [Spec.Acc.rangeReadable_eq] at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, _⟩ <;> omega

/-- `usize` wider than 32 bits is 64 bits. -/
theorem usize_max_of_h64 (h64 : 2 ^ 32 < Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h] at h64 ⊢

open Bridge.Account Bridge.JamCollections in
/-- $\Omega_R$, `read`. -/
theorem host_read_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hthis : AcctInv this) (hd : AccountsInv d) (h64 : 2 ^ 32 < Usize.max) :
    host.general.host_read hs inst gas regs m this d ⦃ r =>
      Agrees R r (JAM.hostRead gas.val (regsOf regs) μ (accountOf this) (accountsOf d) ()) ⦄ := by
  unfold host.general.host_read
  step as ⟨ko, hko⟩
  step as ⟨kz, hkz⟩
  step with mem_gas_spec 1736#u64 kz (by simp) as ⟨i, hi⟩
  step with add_gas_spec 2407#u64 i _ hi as ⟨o, ho⟩
  step with (show (match o with
      | none => ok none
      | some g1 => do
        let i1 ← Std.Array.index_usize regs 12#usize
        let i2 ← host.general.mem_gas 248#u64 i1
        host.general.add_gas g1 i2) ⦃ g => GasIs g (2407 + JAM.memGas 1736 kz.val +
          JAM.memGas 248 (JAM.reg (regsOf regs) 12)) ⦄ from by
      cases o with
      | none => simp only [GasIs] at ho ⊢; simp only [WP.spec_ok]; simp at ho; omega
      | some g1 =>
        simp only [GasIs] at ho
        dsimp only
        step as ⟨i1, hi1⟩
        step with mem_gas_spec 248#u64 i1 (by simp) as ⟨i2, hi2⟩
        step with add_gas_spec g1 i2 _ hi2 as ⟨g, hg⟩
        rw [reg12, ← hi1, ← ho]; exact hg) as ⟨g, hg⟩
  step with charge_spec gas g _ hg as ⟨c, hc⟩
  rw [Spec.Acc.hostRead_eq, reg9, ← hkz, charged_of_charge hc]
  cases c with
  | none => simp [Agrees, hostStatusOf, hR]
  | some left =>
    dsimp only
    step as ⟨o2, ho2⟩
    step as ⟨f0, hf0⟩
    step as ⟨z, hz⟩
    rw [reg7, reg8, reg10, reg11, reg12, ← ho2, ← hf0, ← hz, ← hko]
    step with read_mem_spec inst R hok m μ hR ko kz h64 as ⟨o3, ho3⟩
    rw [Spec.Acc.readMem_eq] at ho3
    cases o3 with
    | none =>
      simp only [Option.map_none] at ho3
      split at ho3
      · simp at ho3
      · rename_i hnr
        simp [hnr, Spec.Acc.writeValue_error, Agrees, hostStatusOf, hR]
    | some k =>
      simp only [Option.map_some] at ho3
      split at ho3
      · rename_i hrd
        simp only [Option.some.injEq] at ho3
        have hl : k.val.length ≤ 2 ^ 32 := by
          have := congrArg List.length ho3
          simp only [bytes, List.length_map, Spec.Pvm.length_readN] at this
          have := len_le_of_readable μ _ _ hrd; omega
        step as ⟨w, hw⟩
        rw [← hw]
        simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step with WP.spec_and (named_account_spec this d w hd.1)
          (named_account_inv this d w hthis hd) as ⟨na, hna, hinv⟩
        rw [← hna]
        cases na with
        | none =>
          have := write_value_spec inst R hok left regs m μ hR none o2 f0 z
          simpa [Agrees, outOf] using this
        | some a =>
          have ha := hinv a rfl
          step with Refines.JamAccount.storage_get_spec hs hH a (alloc.vec.Vec.deref k) ha
            (by rw [usize_max_of_h64 h64]; simp [alloc.vec.Vec.deref]; omega) as ⟨p, hp⟩
          simp only [Option.map_some, Option.bind_some]
          rw [← ho3, ← Refines.JamAccount.sbytes_deref, ← hp]
          cases p with
          | none =>
            have := write_value_spec inst R hok left regs m μ hR none o2 f0 z
            simpa [Agrees, outOf] using this
          | some p =>
            have := write_value_spec inst R hok left regs m μ hR (some (alloc.vec.Vec.deref p)) o2 f0 z
            simp only [Option.map_some, Refines.JamAccount.sbytes_deref] at this
            simpa [Agrees, outOf] using this
      · simp at ho3

theorem ZONE_ok : host.general.ZONE = ok 65536#u64 := by
  unfold host.general.ZONE; rfl

theorem INPUT_ok : host.general.INPUT = ok 16777216#u64 := by
  unfold host.general.INPUT; rfl

/-- The heap's first page $a$ and its page bound $b$; $b \le 2^{20}$. -/
theorem heap_bounds_spec (code : Slice U8) :
    host.general.heap_bounds code ⦃ r => r.1.val = (JAM.heapBounds (byteArray code)).1 ∧
      r.2.val = (JAM.heapBounds (byteArray code)).2 ∧ r.1.val ≤ 2 ^ 20 ∧ r.2.val ≤ 2 ^ 20 ⦄ := by
  unfold host.general.heap_bounds
  rw [ZONE_ok, INPUT_ok]
  have hP : host.general.PAGE.val = 4096 := by simp [host.general.PAGE]
  step with Refines.JamPvmInit.parse_std_spec code as ⟨o, ho⟩
  rw [Spec.Acc.heapBounds_eq, ← ho]
  simp only [Spec.Pvm.roundZone_eq, Spec.Pvm.zoneSize_eq, Spec.Pvm.pageSize_eq, Spec.Pvm.inputSize_eq]
  have hlift : ∀ x : U64, (lift x : Result U64) = ok x := fun _ => rfl
  cases o with
  | none =>
    simp only [Option.map_none]
    unfold host.general.round_zone
    rw [ZONE_ok]
    step*
    all_goals (rename_i top _ _ _ _ _ _ _ i8 _ _ _; have hs := Refines.JamAccount.u64_sat_sub_val top i8
               generalize core.num.U64.saturating_sub top i8 = s at *)
    all_goals (simp only [hlift, bind_tc_ok]; step with U64.div_spec s (y := host.general.PAGE) (by rw [hP]; omega) as ⟨b, hb⟩)
    all_goals simp_all [U64.size, U64.numBits]
  | some jb =>
    have hb := Spec.Pvm.parseStd?_bounds ho.symm
    simp only [Option.map_some, jamBlobOf, byteArray_size] at hb ⊢
    have hro : jb.ro.val.length < 2 ^ 24 := by simpa [alloc.vec.Vec.deref] using hb.1
    have hst : jb.stack_size.val < 2 ^ 24 := hb.2.2.2
    simp only [alloc.vec.Vec.deref, Slice.length]
    unfold host.general.round_zone
    rw [ZONE_ok]
    step*
    all_goals (rename_i top _ _ _ _ _ _ _ i8 _ _ _; have hs := Refines.JamAccount.u64_sat_sub_val top i8
               generalize core.num.U64.saturating_sub top i8 = s at *)
    all_goals (simp only [hlift, bind_tc_ok]; step with U64.div_spec s (y := host.general.PAGE) (by rw [hP]; omega) as ⟨b, hb⟩)
    all_goals simp_all [U64.max, U64.numBits, U64.size]
    all_goals omega

/-- Page `p`'s address as the `u32` the loops pass to `Mem`. -/
theorem page_addr (p : U64) (hp : p.val < 2 ^ 20) (i : U64) (hi : i.val = p.val * 4096) :
    (UScalar.cast UScalarTy.U32 i).val = p.val * 4096 := by
  rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

/-- `count_writable`'s loop: `c` plus the writable pages among $p, \dots, b - 1$. -/
@[step] theorem count_writable_loop_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (b c p : U64)
    (hb : b.val ≤ 2 ^ 20) (hc : c.val + (b.val - p.val) < 2 ^ 64) :
    host.general.count_writable_loop inst m b c p ⦃ r =>
      r.val = c.val + (List.range (b.val - p.val)).countP fun k => μ.pages.get? (p.val + k) == some .write ⦄ := by
  unfold host.general.count_writable_loop
  have hP : host.general.PAGE.val = 4096 := by simp [host.general.PAGE]
  split
  · rename_i hpb
    have hpb' : p.val < b.val := hpb
    step as ⟨i, hi⟩
    rw [hP] at hi
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = p.val * 4096 := by rw [hi1]; exact page_addr p (by omega) i hi
    step with hok.2.2.1 m μ i1 hR as ⟨w, hw⟩
    have e : (4096 : Nat) = PVM.pageSize := by rw [Spec.Pvm.pageSize_eq]; rfl
    rw [hi1v, e, Spec.Acc.writable_page] at hw
    have hsplit : b.val - p.val = (b.val - (p.val + 1)) + 1 := by omega
    rw [hsplit, Spec.Acc.countP_range_cons]
    simp only [Nat.add_zero]
    split
    · rename_i hwt
      step as ⟨c1, hc1⟩
      step as ⟨p1, hp1⟩
      step with count_writable_loop_spec inst R hok m μ hR b c1 p1 hb (by omega) as ⟨r, hr⟩
      rw [hr, hc1, hp1]
      simp only [← hw, hwt, ↓reduceIte]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    · rename_i hwf
      step as ⟨p1, hp1⟩
      step with count_writable_loop_spec inst R hok m μ hR b c p1 hb (by omega) as ⟨r, hr⟩
      rw [hr, hp1]
      simp only [← hw, hwf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      simp only [Nat.add_assoc, Nat.add_comm 1]
  · rename_i hpb
    have : b.val - p.val = 0 := by scalar_tac
    simp [this]
termination_by b.val - p.val
decreasing_by all_goals scalar_tac

/-- `grow_heap`'s loop: pages $p, \dots, r_7 - 1$ become writable. -/
@[step] theorem host_grow_heap_loop_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (r7 p : U64) (hr7 : r7.val ≤ 2 ^ 20) :
    host.general.host_grow_heap_loop inst m r7 p ⦃ m' =>
      R m' (μ.setPages p.val (r7.val - p.val) (some .write)) ⦄ := by
  unfold host.general.host_grow_heap_loop
  have hP : host.general.PAGE.val = 4096 := by simp [host.general.PAGE]
  split
  · rename_i hpr
    have hpr' : p.val < r7.val := hpr
    step as ⟨i, hi⟩
    rw [hP] at hi
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = p.val * 4096 := by rw [hi1]; exact page_addr p (by omega) i hi
    step with hok.2.2.2.2 m μ i1 _ hR as ⟨m1, hm1⟩
    rw [hi1v, Nat.mul_div_cancel _ (by omega)] at hm1
    step as ⟨p1, hp1⟩
    step with host_grow_heap_loop_spec inst R hok m1 _ hm1 r7 p1 hr7 as ⟨m2, hm2⟩
    have hsplit : r7.val - p.val = (r7.val - (p.val + 1)) + 1 := by omega
    rw [hsplit, Spec.Acc.setPages_cons]
    rw [hp1] at hm2
    simpa [permOf] using hm2
  · rename_i hpr
    have : r7.val - p.val = 0 := by scalar_tac
    rw [this, Spec.Pvm.setPages_zero]; simpa using hR
termination_by r7.val - p.val
decreasing_by all_goals scalar_tac

/-- $\Omega_{\text{♊}}$, `grow_heap` (GP v0.8.1's `pages`-free heap growth in the accumulate context). -/
theorem host_grow_heap_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (code : Slice U8) :
    host.general.host_grow_heap inst gas regs m code ⦃ r =>
      Agrees R r (JAM.hostGrowHeap gas.val (regsOf regs) μ (byteArray code) ()) ⦄ := by
  unfold host.general.host_grow_heap
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  step with heap_bounds_spec code as ⟨a, b, ha, hb, ha20, hb20⟩
  rw [Spec.Acc.hostGrowHeap_eq]
  simp only [← ha, ← hb]
  step with (show (if a < b then host.general.count_writable inst m a b else ok 0#u64) ⦃ c =>
      c.val = (List.range (b.val - a.val)).countP (fun k => μ.pages.get? (a.val + k) == some .write) ∧
        c.val ≤ b.val - a.val ⦄ from by
    split
    · unfold host.general.count_writable
      step with count_writable_loop_spec inst R hok m μ hR b 0#u64 a hb20 (by simp; omega) as ⟨c, hc⟩
      simp only [Nat.zero_add, show (0#u64).val = 0 from rfl] at hc
      refine ⟨hc, ?_⟩
      rw [hc]; exact (List.countP_le_length).trans (by simp)
    · rename_i hab
      have : b.val - a.val = 0 := by scalar_tac
      simp [this]) as ⟨c, hc, hcle⟩
  step with U64.add_spec (x := a) (y := c) (by omega) as ⟨h, hh⟩
  step as ⟨w, hw⟩
  rw [reg7, ← hw, ← hc, ← hh]
  step with (show (if w ≤ h then ok h else if w > b then ok h else ok w) ⦃ r7 =>
      r7.val = (if w.val ≤ h.val ∨ w.val > b.val then h.val else w.val) ∧ h.val ≤ r7.val ∧ r7.val ≤ 2 ^ 20 ⦄ from by
    split
    · rename_i h1; have : w.val ≤ h.val := h1; simp [this]; omega
    · split
      · rename_i h1 h2; have : w.val > b.val := h2; simp [this]; omega
      · rename_i h1 h2
        have e1 : ¬ w.val ≤ h.val := h1
        have e2 : ¬ w.val > b.val := h2
        simp [e1, e2]; omega) as ⟨r7, hr7, hhr, hr20⟩
  rw [← hr7]
  step with U64.sub_spec (x := r7) (y := h) (by omega) as ⟨i, hi⟩
  step with U64.mul_spec (x := i) (y := 121#u64) (by simp; omega) as ⟨i1, hi1⟩
  step with U64.add_spec (x := 275#u64) (y := i1) (by simp at *; omega) as ⟨g, hg⟩
  step with charge_spec gas (some g) (275 + (r7.val - h.val) * 121) (by simp [GasIs] at *; omega) as ⟨c', hc'⟩
  rw [charged_of_charge hc']
  cases c' with
  | none => simp [Agrees, hostStatusOf, hR]
  | some left =>
    dsimp only
    step as ⟨regs1, hregs1⟩
    step with host_grow_heap_loop_spec inst R hok m μ hR r7 a hr20 as ⟨m1, hm1⟩
    simp only [WP.spec_ok, Agrees, hostStatusOf, true_and]
    refine ⟨?_, ?_⟩
    · rw [hregs1, regsOf_set7]
    · exact hm1

/-- `fetch`'s gas table. -/
theorem fetch_gas_spec (c : U64) :
    host.general.fetch_gas c ⦃ r =>
      (r.1.val, r.2.val) = JAM.Constants.CgasY (if c.val < 16 then some c.val else none) ∧
        r.2.val < 2 ^ 20 ⦄ := by
  rw [Spec.Acc.cgasY_eq]
  unfold host.general.fetch_gas
  split
  all_goals try (simp only [WP.spec_ok]; decide)
  rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  simp only [UScalar.eq_equiv] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  replace h0 : c.val ≠ 0 := h0
  replace h1 : c.val ≠ 1 := h1
  replace h2 : c.val ≠ 2 := h2
  replace h3 : c.val ≠ 3 := h3
  replace h4 : c.val ≠ 4 := h4
  replace h5 : c.val ≠ 5 := h5
  replace h6 : c.val ≠ 6 := h6
  replace h7 : c.val ≠ 7 := h7
  replace h8 : c.val ≠ 8 := h8
  replace h9 : c.val ≠ 9 := h9
  replace h10 : c.val ≠ 10 := h10
  replace h11 : c.val ≠ 11 := h11
  replace h12 : c.val ≠ 12 := h12
  replace h13 : c.val ≠ 13 := h13
  replace h14 : c.val ≠ 14 := h14
  replace h15 : c.val ≠ 15 := h15
  have : 16 ≤ c.val := by omega
  simp only [WP.spec_ok]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  exact ⟨rfl, by simp⟩

/-- One element's encoding is no longer than the sequence's. -/
theorem length_le_seq {α : Type} (e : α → List UInt8) (xs : List α) (i : Nat) (h : i < xs.length) :
    (e xs[i]).length ≤ (JAM.Codec.seq e xs).length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [Spec.Codec.seq_cons, List.length_append]
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.getElem_cons_succ]; omega

open Bridge.Work in
/-- The fetch context of an accumulate invocation: $\mathbf{p}$, $\eta'_0$ and the inputs $\mathbf{i}$. -/
def accFetch (params : jam_work.Params) (entropy : Slice U8) (inputs : Slice jam_work.AccumulateInput) :
    JAM.FetchContext :=
  { params := paramsOf params, entropy := some (sbytes entropy), accInputs := some (inputs.val.map inputOf) }

open Bridge.Work in
/-- `fetch`'s value in the accumulate context. -/
theorem fetch_value_spec (params : jam_work.Params) (entropy : Slice U8)
    (inputs : Slice jam_work.AccumulateInput) (c a : U64) (b : Nat)
    (hin : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max) :
    host.general.fetch_value params entropy inputs c a ⦃ r =>
      r.map bytes = JAM.fetchValue (accFetch params entropy inputs) c.val a.val b ⦄ := by
  unfold host.general.fetch_value
  unfold accFetch
  rw [Spec.Acc.fetchValue_acc]
  rw [Spec.Codec.varSeq_map_comp] at hin ⊢
  split
  · rename_i h0
    have : c.val = 0 := by simp [h0]
    step with Refines.JamWork.params_encode_spec params (alloc.vec.Vec.new U8) (by simp; scalar_tac) as ⟨o, ho⟩
    simp only [Option.map_some]
    rw [if_pos this, ho]; simp [bytes]
  · rename_i h0
    have h0' : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simp [e]))
    split
    · rename_i h1
      have : c.val = 1 := by simp [h1]
      step with extend_from_slice_u8_spec (alloc.vec.Vec.new U8) entropy (by simp) as ⟨o, ho⟩
      simp [this, ho, bytes, sbytes]
    · rename_i h1
      have h1' : c.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simp [e]))
      split
      · rename_i h14
        have : c.val = 14 := by simp [h14]
        step with Refines.JamCodec.encode_var_seq_spec_fit _ (fun i => (inputOf i).encode)
          Refines.JamWork.input_encode_refines inputs (alloc.vec.Vec.new U8) (by simpa using hin) as ⟨o, ho⟩
        simp only [Option.map_some]
        rw [if_pos this, ho]; simp [bytes]
      · rename_i h14
        have h14' : c.val ≠ 14 := fun e => h14 (UScalar.eq_of_val_eq (by simp [e]))
        split
        · rename_i h15
          have h15v : c.val = 15 := by simp [h15]
          simp only [h0', h1', h14', h15v, ↓reduceIte]
          step as ⟨i1, hi1⟩
          split
          · rename_i hlt
            have hlt' : a.val < inputs.val.length := by
              have : i1.val = inputs.val.length := by
                rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := Bridge.Pvm.usize_max_lt; simp [UScalarTy.numBits]; scalar_tac)
              scalar_tac
            step as ⟨i2, hi2⟩
            have hi2v : i2.val = a.val := by
              rw [hi2, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
            step as ⟨ai, hai⟩
            have hle := length_le_seq (fun i => (inputOf i).encode) inputs.val a.val hlt'
            rw [Spec.Codec.varSeq_eq, List.length_append] at hin
            step with Refines.JamWork.input_encode_refines ai (alloc.vec.Vec.new U8)
              (by simp [hai, hi2v]; omega) as ⟨o, ho⟩
            simp only [Option.map_some, List.getElem?_map, List.getElem?_eq_getElem hlt', Option.map_some,
              Option.some.injEq]
            rw [ho, hai]; simp [bytes, hi2v]
          · rename_i hge
            have : ¬ a.val < inputs.val.length := by
              have : i1.val = inputs.val.length := by
                rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := Bridge.Pvm.usize_max_lt; simp [UScalarTy.numBits]; scalar_tac)
              scalar_tac
            simp [List.getElem?_eq_none (by omega : inputs.val.length ≤ a.val)]
        · rename_i h15
          have h15' : c.val ≠ 15 := fun e => h15 (UScalar.eq_of_val_eq (by simp [e]))
          simp [h0', h1', h14', h15']

open Bridge.Work in
/-- $\Omega_Y$, `fetch`, in the accumulate context. -/
theorem host_fetch_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (entropy : Slice U8)
    (inputs : Slice jam_work.AccumulateInput)
    (hin : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max) :
    host.general.host_fetch inst gas regs m params entropy inputs ⦃ r =>
      Agrees R r (JAM.hostFetch gas.val (regsOf regs) μ (accFetch params entropy inputs) ()) ⦄ := by
  unfold host.general.host_fetch
  step as ⟨c, hc⟩
  step with fetch_gas_spec c as ⟨gc, gl, hg, hgl⟩
  step as ⟨i, hi⟩
  step with mem_gas_spec gl i hgl as ⟨o, ho⟩
  step with add_gas_spec gc o _ ho as ⟨o1, ho1⟩
  rw [Spec.Acc.hostFetch_eq, reg10, reg9, ← hc, ← hi]
  rw [← hg]
  step with charge_spec gas o1 _ ho1 as ⟨c', hc'⟩
  rw [charged_of_charge hc']
  cases c' with
  | none => simp [Agrees, hostStatusOf, hR]
  | some left =>
    dsimp only
    step as ⟨i1, hi1⟩
    step with fetch_value_spec params entropy inputs c i1 (JAM.reg (regsOf regs) 12) hin as ⟨v, hv⟩
    step as ⟨o3, ho3⟩
    step as ⟨f0, hf0⟩
    rw [reg11, reg7, reg8, ← hi1, ← ho3, ← hf0, ← hv]
    cases v with
    | none =>
      have := write_value_spec inst R hok left regs m μ hR none o3 f0 i
      simpa [Agrees, outOf] using this
    | some v =>
      have := write_value_spec inst R hok left regs m μ hR (some (alloc.vec.Vec.deref v)) o3 f0 i
      simp only [Option.map_some, Refines.JamAccount.sbytes_deref] at this
      simpa [Agrees, outOf] using this

/-- `host_fetch_spec` applies: its input bound holds for no inputs. -/
theorem host_fetch_no_inputs {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (entropy : Slice U8) :
    host.general.host_fetch inst gas regs m params entropy (Slice.new jam_work.AccumulateInput) ⦃ r =>
      Agrees R r (JAM.hostFetch gas.val (regsOf regs) μ
        (accFetch params entropy (Slice.new jam_work.AccumulateInput)) ()) ⦄ :=
  host_fetch_spec inst R hok gas regs m μ hR params entropy _
    (by
      have hv : (Slice.new jam_work.AccumulateInput).val = [] := rfl
      have := Spec.Codec.length_nat_le 0
      rw [hv, List.map_nil, Spec.Codec.varSeq_eq, Spec.Codec.seq_nil, List.length_append]
      simp only [List.length_nil, Nat.add_zero]
      scalar_tac)

open Bridge.Account Bridge.JamCollections in
/-- `host_read_spec` at the model hash on the page memory: its parameter hypotheses (`HashRefines`,
    `MemOK`) are satisfiable, so the theorem is not vacuous. -/
theorem host_read_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hthis : AcctInv this) (hd : AccountsInv d) (h64 : 2 ^ 32 < Usize.max) :
    host.general.host_read Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m this d ⦃ r =>
      Agrees memRel r (JAM.hostRead gas.val (regsOf regs) μ (accountOf this) (accountsOf d) ()) ⦄ :=
  host_read_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR this d
    hthis hd h64

open Bridge.Account Bridge.JamCollections in
/-- `host_read_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_read_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (this : jam_account.ServiceAccount)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hthis : AcctInv this) (hd : AccountsInv d) (h64 : 2 ^ 32 < Usize.max) :
    host.general.host_read jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem gas regs m this d ⦃ r =>
      Agrees memRel r (JAM.hostRead gas.val (regsOf regs) μ (accountOf this) (accountsOf d) ()) ⦄ :=
  host_read_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK
    gas regs m μ hR this d hthis hd h64

end Refines.JamAccumulate
