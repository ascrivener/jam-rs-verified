import Refines.JamPvm.GasSim
import Refines.JamPvm.Control
import Bridge.JamPvm.Exec
import Spec.JamPvm.GasCharge

/-! # The Rust gas stage of $\Psi_1$ refines jam-lean's (GP v0.8.1 §A.4, eq. (A.8))

`crates/jam-pvm/src/gas_charge.rs` against jam-lean's `PVM.Program.chargeGas`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- The gas stage of $\Psi_1$: `charge_gas prog i gas charged` returns without panicking (no
    underflow) and its status, gas and charged flag are jam-lean's `Program.chargeGas`, with
    `P := programOf prog`, when the code is shorter than `usize::MAX - 25` (`hc`) and
    `256 · (|c| + 2)` fits a `usize` (`hlen`); both are discharged at Ψ. -/
theorem charge_gas_spec (prog : program.Program) (i : Usize) (gas : U64) (charged : Bool)
    (hc : prog.code.length + 25 ≤ Usize.max) (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas_charge.charge_gas prog i gas charged ⦃ r =>
      statusOf r.1 = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).1 ∧
      r.2.1.val = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).2.1.toNat ∧
      r.2.2 = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).2.2 ⦄ := by
  unfold gas_charge.charge_gas
  rw [Spec.Pvm.GasCharge.chargeGas_eq]
  have hg : (UInt64.ofNat gas.val).toNat = gas.val := by
    have := gas.hBounds; simp
  cases charged
  · simp only [Bool.false_eq_true, if_false]
    step with block_start_of_spec prog i hc
    step with Refines.JamPvm.Gas.block_cost_spec prog i1 hlen
    rw [hg, ← i1_post, ← cost_post]
    split
    · rename_i h
      have h' : cost.val ≤ gas.val := h
      rw [if_pos h']
      step*
      simp only [statusOf, true_and]
      have := gas.hBounds
      rw [i2_post, UInt64.toNat_ofNat']
      have : gas.val < 2 ^ 64 := by scalar_tac
      omega
    · rename_i h
      have h' : ¬ gas.val ≥ cost.val := fun e => h e
      rw [if_neg h']
      simp [statusOf, hg]
  · simp [statusOf, hg]

/-! ## The cache of block costs (`charge_gas_cached`)

`Ψ_H` runs on a per-invocation cache of $\varrho^\Delta$ per block start
(`crates/jam-pvm/src/gas_charge.rs`, `cached_block_cost`). The cache is only a speed-up: `CacheOK`
says every known (non-zero) entry is `block_cost`, and `charge_gas_cached_eq` shows that under it
`charge_gas_cached` is `charge_gas` with an updated cache that still satisfies `CacheOK`. -/

/-- A cache of block costs agrees with `block_cost`: every non-zero entry `c[j]` is
    `block_cost prog j`. A zero entry means "unknown". -/
def CacheOK (prog : program.Program) (c : alloc.vec.Vec U64) : Prop :=
  ∀ (j : Usize) (h : j.val < c.length), c.val[j.val] ≠ 0#u64 → gas.block_cost prog j = ok c.val[j.val]

/-- An all-zero cache (`vec![0u64; n]`) knows nothing, so it agrees with `block_cost`. -/
theorem cacheOK_of_replicate (prog : program.Program) (c : alloc.vec.Vec U64) (n : Nat)
    (h : c.val = List.replicate n 0#u64) : CacheOK prog c := by
  intro j hj hne
  exfalso; apply hne
  simp [h]

theorem cache_spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- `block_cost` returns (it does not fail) when `256 · (|c| + 2)` fits a `usize`. -/
theorem block_cost_ok (prog : program.Program) (s : Usize)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) : ∃ b, gas.block_cost prog s = ok b :=
  let ⟨b, hb, _⟩ := cache_spec_eq_ok (Refines.JamPvm.Gas.block_cost_spec prog s hlen)
  ⟨b, hb⟩

/-- `cached_block_cost` returns `block_cost prog s` and a cache that still agrees with `block_cost`. -/
theorem cached_block_cost_spec (prog : program.Program) (c : alloc.vec.Vec U64) (s : Usize)
    (hc : CacheOK prog c) (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas_charge.cached_block_cost prog c s ⦃ r => gas.block_cost prog s = ok r.1 ∧ CacheOK prog r.2 ⦄ := by
  obtain ⟨b, hb⟩ := block_cost_ok prog s hlen
  unfold gas_charge.cached_block_cost
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · rename_i hs
    have hs' : s.val < c.length := by simpa using hs
    step with alloc.vec.Vec.index_usize_spec as ⟨x, hx⟩
    split
    · rename_i hne
      simp only [WP.spec_ok]
      refine ⟨?_, hc⟩
      rw [hx]; exact hc s hs' (by rw [← hx]; simpa using hne)
    · simp only [hb, Std.bind_ok]
      step with alloc.vec.Vec.index_mut_usize_spec as ⟨y, back, hy, hback⟩
      simp only [hback]
      intro j hj hne
      by_cases hjs : j.val = s.val
      · have hjs' : j = s := UScalar.eq_of_val_eq hjs
        subst hjs'
        simp at hne ⊢
        simpa using hb
      · have hj' : j.val < c.length := by simpa using hj
        have hget : (c.set s b).val[j.val]'(by simpa using hj) = c.val[j.val] := by
          simp [alloc.vec.Vec.set, List.getElem_set, Ne.symm hjs]
        rw [hget] at hne ⊢
        exact hc j hj' hne
  · simp only [hb, Std.bind_ok, WP.spec_ok]
    exact ⟨trivial, hc⟩

/-- Under `CacheOK`, `charge_gas_cached` is `charge_gas` paired with an updated cache that still
    agrees with `block_cost`. Hypotheses as `charge_gas_spec`. -/
theorem charge_gas_cached_eq (prog : program.Program) (c : alloc.vec.Vec U64) (i : Usize) (gas : U64)
    (charged : Bool) (hcache : CacheOK prog c)
    (hc : prog.code.length + 25 ≤ Usize.max) (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    ∃ c', CacheOK prog c' ∧
      gas_charge.charge_gas_cached prog c i gas charged =
        (do let r ← gas_charge.charge_gas prog i gas charged; ok (r, c')) := by
  cases charged
  · obtain ⟨s, hs, -⟩ := cache_spec_eq_ok (block_start_of_spec prog i hc)
    obtain ⟨⟨b, c'⟩, hcb, hb, hc'⟩ := cache_spec_eq_ok (cached_block_cost_spec prog c s hcache hlen)
    refine ⟨c', hc', ?_⟩
    simp only [gas_charge.charge_gas_cached, gas_charge.charge_gas, hs, hcb, hb, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hge : b.val ≤ gas.val
    · obtain ⟨d, hd, -⟩ := cache_spec_eq_ok (U64.sub_spec (x := gas) (y := b) hge)
      have hge' : gas ≥ b := hge
      simp [hge', hd, hge]
    · have hge' : ¬ gas ≥ b := hge
      simp [hge', hge]
  · exact ⟨c, hcache, by simp [gas_charge.charge_gas_cached, gas_charge.charge_gas]⟩

end Refines.JamPvm
