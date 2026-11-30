import Refines.JamAccumulate.Handler
import Refines.JamAccumulate.InvokeInv
import Spec.JamAccumulate.DispatchGas
import Bridge.JamAccSize
import JAM.Theorems.HostGas

/-! # The accumulate handler refines jam-lean's `accHostFn` under the handler invariant

* `HInv env h g`: the invariant of a handler state `h` at gas `g`;
* `accHandlerFn env`: jam-lean's `accHostFn env` lifted to Rust handler states (the new state is the
  unique one with the same environment whose context bridges to jam-lean's new context);
* `acc_handler_refines`: the Rust handler meets `HostRefinesWithInv` for `accHandlerFn env`;
* `accHandlerFn_gasNonIncreasing`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

theorem usize_max_64 (h64 : 2 ^ 32 < Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  have : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega

/-- A memory instance on jam-lean's own memory, with the representation relation `=`. It is used only
    to show that the handler's next state exists (`accHandlerFn_exists`); no claim is about it. -/
def ghostMem : jam_pvm.mem.Mem PVM.Memory where
  read μ a := ok ⟨(μ.read a.val).toBitVec⟩
  write μ a v := ok (μ.write a.val (byte v))
  readable μ a := ok (μ.readable a.val)
  writable μ a := ok (μ.writable a.val)
  set_page μ a p := ok (μ.setPages (a.val / 4096) 1 (permOf p))

theorem ghostMem_ok : MemOK ghostMem (· = ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro m μ a rfl
    simp only [ghostMem, WP.spec_ok, byte]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    show (m.read a.val).toBitVec.toNat % 2 ^ 8 = _
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  · rintro m μ a rfl; simp [ghostMem]
  · rintro m μ a rfl; simp [ghostMem]
  · rintro m μ a v rfl; simp [ghostMem]
  · rintro m μ a p rfl; simp [ghostMem]

/-- The handler invariant at gas `g`: the environment is `env` (with its encoded inputs fitting
    `usize`); the context's invariants, $x_s$ an account, `BalanceBound` of both dimensions; the
    deferred transfers and provisions within what the remaining gas could still pay for; and each
    account's storage entries below `usize::MAX` by what the remaining gas could still add. -/
def HInv {Hs : Type} (env : JAM.AccEnv) (h : handler.AccHandler Hs) (g : Nat) : Prop :=
  envOf h.env = env ∧ EnvInv h.env ∧ CtxInv h.ctx ∧ SelfInv h.ctx.x ∧
  Spec.Acc.BalanceBound (ctxOf h.ctx).1.state.accounts ∧ Spec.Acc.BalanceBound (ctxOf h.ctx).2.state.accounts ∧
  575 * (ctxOf h.ctx).1.xfers.length + 3980 * (ctxOf h.ctx).1.provisions.size + g ≤ 2 ^ 64 - 1 ∧
  ∀ k a, (ctxOf h.ctx).1.state.accounts.get? k = some a → a.entries.size + g / 2193 < 2 ^ 64 - 1

open Classical in
/-- `accHostFn env` on Rust handler states. -/
noncomputable def accHandlerFn {Hs : Type} (env : JAM.AccEnv) : PVM.HostFn (handler.AccHandler Hs) :=
  fun n gas ω μ h =>
    let o := JAM.accHostFn env n gas ω μ (ctxOf h.ctx)
    { status := o.status, gas := o.gas, regs := o.regs, mem := o.mem,
      ctx := if hex : ∃ h' : handler.AccHandler Hs, h'.env = h.env ∧ ctxOf h'.ctx = o.ctx ∧ CtxInv h'.ctx
        then Classical.choose hex else h }

theorem accHandlerFn_gasNonIncreasing {Hs : Type} (env : JAM.AccEnv) :
    (accHandlerFn (Hs := Hs) env).GasNonIncreasing :=
  fun n g ω μ h => JAM.accHostFn_gasNonIncreasing env n g ω μ (ctxOf h.ctx)

/-- Two handler states with the same environment and bridged context are equal. -/
theorem handler_ext {Hs : Type} (a b : handler.AccHandler Hs) (he : a.env = b.env)
    (ha : CtxInv a.ctx) (hb : CtxInv b.ctx) (hc : ctxOf a.ctx = ctxOf b.ctx) : a = b := by
  obtain ⟨e1, c1, u1⟩ := a
  obtain ⟨e2, c2, u2⟩ := b
  simp only at he ha hb hc
  have := ctxOf_injective c1 c2 ha hb hc
  subst he this
  rfl

/-- `accHandlerFn`'s next state, when one exists, is that state. -/
theorem accHandlerFn_ctx {Hs : Type} (env : JAM.AccEnv) (n : Nat) (gas : UInt64) (ω : PVM.Regs)
    (μ : PVM.Memory) (h h' : handler.AccHandler Hs) (he : h'.env = h.env)
    (hc : ctxOf h'.ctx = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx) (hi : CtxInv h'.ctx) :
    (accHandlerFn env n gas ω μ h).ctx = h' := by
  have hex : ∃ h'' : handler.AccHandler Hs, h''.env = h.env ∧
      ctxOf h''.ctx = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx ∧ CtxInv h''.ctx := ⟨h', he, hc, hi⟩
  simp only [accHandlerFn, dif_pos hex]
  obtain ⟨e1, e2, e3⟩ := Classical.choose_spec hex
  exact handler_ext _ _ (e1.trans he.symm) e3 hi (e2.trans hc.symm)

end Refines.JamAccumulate
