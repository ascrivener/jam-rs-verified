import Spec.BlockImport
import Spec.StateInv.Privileged

/-! # The chain invariant at block level

`importBlockWith_acc`: a successful block import runs a successful accumulation from σ's
partial state, and σ′'s always-accumulate map, ready queue and accumulated history are that run's.
`alwaysAccSize_preserved` then lifts R-c (`accumulate_aa`) to block import. Stated on jam-lean's
side, through `Spec.BlockImport.importBlockWith_eq`. -/

namespace Spec.StateInv

open JAM Spec.BlockImport

theorem bind_ok_ {ε α β} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : x.bind f = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok_ {ε ε' α} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- **Block import runs one accumulation**: σ′'s $\chi_Z$, ω and ξ come from a successful
    accumulation from σ's partial state, ready queue and accumulated history at slot `H_T`. -/
theorem importBlockWith_acc {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    ∃ (entropy : List UInt8) (avail : List WorkReport) (acc : AccResult),
      accumulate params
          { slot := σ.tau, entropy, ready := σ.ready, accumulated := σ.accumulated,
            pstate := σ.partialState } B.header.slot avail = .ok acc ∧
      σ'.alwaysAcc = acc.state.pstate.alwaysAcc ∧ σ'.ready = acc.state.ready ∧
      σ'.accumulated = acc.state.accumulated := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, -, h⟩ := bind_ok_ h
  unfold afterGuarantees at h
  obtain ⟨acc, hacc, h⟩ := bind_ok_ h
  obtain ⟨accs, hp, h⟩ := bind_ok_ h
  split at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨_, _, acc, mapError_ok_ hacc, rfl, rfl, rfl⟩

/-- **Block import keeps R-c** (`StateInv.alwaysAccSize`): $|\chi_Z| \le \lfloor 2^{32}/12 \rfloor$. -/
theorem alwaysAccSize_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (hσ : σ.alwaysAcc.size ≤ aaMax)
    (h : importBlockWith params c chain σ B = .ok (σ', t)) : σ'.alwaysAcc.size ≤ aaMax := by
  obtain ⟨_, _, acc, hacc, e, -, -⟩ := importBlockWith_acc h
  rw [e]
  exact accumulate_aa params _ _ _ (show AABound σ.partialState from hσ) acc hacc

end Spec.StateInv
