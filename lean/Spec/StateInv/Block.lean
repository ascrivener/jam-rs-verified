import Spec.BlockImport
import Spec.StateInv.Privileged
import Spec.StateInv.Accounts
import Spec.JamAccumulate.Conservation.Block

/-! # The chain invariant at block level (S5 `stats` pending)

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

/-- The accumulation pre-state block import uses, from σ and the guarantees prefix's outputs
    (η′₀ from Safrole). -/
def accPreOf (σ : State) (pre : Pre) : AccState :=
  { slot := σ.tau, entropy := pre.saf'.eta.getD 0 [], ready := σ.ready, accumulated := σ.accumulated,
    pstate := σ.partialState }

/-- **Block import runs one accumulation**: the guarantees prefix succeeds with some `pre`, the
    accumulation from `accPreOf σ pre` at slot `H_T` over `pre.avail` succeeds with some `acc`, and
    σ′'s $\chi_Z$, ω and ξ are `acc`'s, and σ′'s accounts are `acc`'s with the preimages integrated. -/
theorem importBlockWith_acc {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    ∃ (pre : Pre) (acc : AccResult), throughGuarantees params c chain σ B = .ok pre ∧
      accumulate params (accPreOf σ pre) B.header.slot pre.avail = .ok acc ∧
      σ'.alwaysAcc = acc.state.pstate.alwaysAcc ∧ σ'.ready = acc.state.ready ∧
      σ'.accumulated = acc.state.accumulated ∧
      σ'.accounts = integrateProvisions B.header.slot acc.state.pstate.accounts
        (Std.ExtTreeSet.ofList (B.extrinsic.preimages.map fun p => (p.requester, p.blob.toList))) := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, h⟩ := bind_ok_ h
  unfold afterGuarantees at h
  obtain ⟨acc, hacc, h⟩ := bind_ok_ h
  obtain ⟨accs, hp, h⟩ := bind_ok_ h
  split at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨pre, acc, hpre, mapError_ok_ hacc, rfl, rfl, rfl, preimages_ok_eq _ _ _ _ _ (mapError_ok_ hp)⟩

/-- **Block import keeps R-c** (`StateInv.alwaysAccSize`): $|\chi_Z| \le \lfloor 2^{32}/12 \rfloor$. -/
theorem alwaysAccSize_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (hσ : σ.alwaysAcc.size ≤ aaMax)
    (h : importBlockWith params c chain σ B = .ok (σ', t)) : σ'.alwaysAcc.size ≤ aaMax := by
  obtain ⟨_, acc, -, hacc, e, -⟩ := importBlockWith_acc h
  rw [e]
  exact accumulate_aa params _ _ _ (show AABound σ.partialState from hσ) acc hacc

/-! ## S6a: total balance below 2^64 -/

open Spec.Acc in
theorem total_insert_same {d : Accounts} {k : Nat} {a v : ServiceAccount} (hg : d.get? k = some a)
    (hw : weight v = weight a) : total (d.insert k v) = total d := by
  have := total_insert d k v
  rw [hg] at this
  dsimp only at this
  omega

open Spec.Acc in
/-- Integrating one preimage changes no balance. -/
theorem provStep_total (slot : Nat) (d : Accounts) (p : Nat × List UInt8) :
    total (provStep slot d p) = total d := by
  unfold provStep
  dsimp only
  cases hg : d.get? p.1 with
  | none => rfl
  | some a =>
    dsimp only
    split
    · refine total_insert_same hg ?_
      obtain ⟨hb, hs, -⟩ := requestSet_fields a (Blake2b.hash256 ⟨p.2.toArray⟩).toList p.2.length [slot]
      unfold weight
      exact congrArg₂ (· + ·) hb hs
    · rfl

open Spec.Acc in
/-- Integrating preimages changes no balance. -/
theorem integrateProvisions_total (slot : Nat) (d : Accounts) (p : Provisions) :
    total (integrateProvisions slot d p) = total d := by
  rw [integrateProvisions_eq]
  generalize p.toList = L
  induction L generalizing d with
  | nil => rfl
  | cons q qs ih => rw [List.foldl_cons, ih, provStep_total]

open Spec.Acc in
/-- **Block import keeps S6a** (`StateInv.balance`): the total balance stays below 2^64, given room
    for `new`'s ids in this block's accumulation (`BlockRoom`, per block, at the actual η′₀ and
    available reports; findings F8). -/
theorem balanceBound_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (hb : BalanceBound σ.accounts)
    (hroom : ∀ pre, throughGuarantees params c chain σ B = .ok pre →
      BlockRoom params (accPreOf σ pre) B.header.slot pre.avail)
    (h : importBlockWith params c chain σ B = .ok (σ', t)) : BalanceBound σ'.accounts := by
  obtain ⟨pre, acc, hpre, hacc, -, -, -, e⟩ := importBlockWith_acc h
  unfold BalanceBound at hb ⊢
  rw [e, integrateProvisions_total]
  exact Nat.lt_of_le_of_lt (accumulate_total_le params _ _ _ (hroom pre hpre) acc hacc) hb

end Spec.StateInv
