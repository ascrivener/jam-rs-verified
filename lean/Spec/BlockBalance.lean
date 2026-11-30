import Spec.BlockStats

/-! # Block import moves no balance outside accumulation

Every stage of `importBlockWith` other than accumulation leaves each account's balance and supervisor
balance as accumulation produced them: σ′'s accounts are accumulation's output accounts with the
preimages extrinsic integrated (`integrateProvisions`), which changes only requests and preimages.
`importBlockWith_balEq` states this. With the accumulation child's `accumulate_total_le` (**pending:
PR #162**, `Spec/JamAccumulate/Conservation/Block.lean`) it is meant to make `BalanceBound` inductive
across blocks. The shape that step needs: `accumulate_total_le` takes `BlockRoom params pre slot reports`,
and `importBlockWith_balEq` only says *some* entropy and available reports exist. So the inductive step
needs `BlockRoom` universally in `entropy` and `avail`: for every `entropy` and `avail`,
`BlockRoom params ⟨σ.tau, entropy, σ.ready, σ.accumulated, σ.partialState⟩ H_T avail`. The alternative is a
refinement of this lemma naming them (η′₀ and the assurances' newly available reports). Until #162
lands, nothing here depends on it. -/

namespace Spec.BlockBalance

open JAM Spec.BlockImport Spec.BlockStats

/-- An account's balance and supervisor balance. -/
def bal (a : ServiceAccount) : Nat × Nat := (a.balance, a.supervisorBalance)
/-- Two account maps with the same keys and, key by key, the same balances. -/
def BalEq (d d' : Accounts) : Prop := ∀ s, (d.get? s).map bal = (d'.get? s).map bal

/-- Integrating provisions changes no balance. -/
theorem integrate_balEq (slot : Nat) (d : Accounts) (p : Provisions) :
    BalEq (integrateProvisions slot d p) d := by
  unfold integrateProvisions
  rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
  generalize p.toList = l
  induction l generalizing d with
  | nil => intro s; rfl
  | cons x l ih =>
    intro s
    simp only [List.foldl_cons]
    rw [ih _ s]
    obtain ⟨t, i⟩ := x
    dsimp only
    split
    · rename_i a ha
      split
      · rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
        split
        · rename_i hts
          have : t = s := by simpa using hts
          subst this
          rw [Std.ExtTreeMap.get?_eq_getElem?] at ha
          rw [Std.ExtTreeMap.get?_eq_getElem?, ha]
          simp only [Option.map, bal, ServiceAccount.requestSet]
        · rw [Std.ExtTreeMap.get?_eq_getElem?]
      · rfl
    · rfl

theorem preimages_balEq {prior post : Accounts} {xs slot accs}
    (h : preimages prior post xs slot = .ok accs) : BalEq accs post := by
  unfold preimages at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact integrate_balEq _ _ _

/-- **Outside accumulation, block import changes no balance**: σ′'s accounts have the same keys and
    balances as the accounts of some successful accumulation from σ's partial state at slot `H_T`. -/
theorem importBlockWith_balEq {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    ∃ (entropy : List UInt8) (avail : List WorkReport) (acc : AccResult),
      accumulate params
          { slot := σ.tau, entropy, ready := σ.ready, accumulated := σ.accumulated,
            pstate := σ.partialState } B.header.slot avail = .ok acc ∧
      BalEq σ'.accounts acc.state.pstate.accounts := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, -, h⟩ := bind_ok h
  unfold afterGuarantees at h
  obtain ⟨acc, hacc, h⟩ := bind_ok' h
  obtain ⟨accs, hp, h⟩ := bind_ok' h
  split at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨_, _, acc, mapError_ok hacc, preimages_balEq (mapError_ok hp)⟩

end Spec.BlockBalance
