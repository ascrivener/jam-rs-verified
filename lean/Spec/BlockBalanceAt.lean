import Spec.BlockBalance
import Spec.StateInv.Block

/-! # Balances outside accumulation, at the accumulation block import runs

`importBlockWith_balEq_at` refines `Spec.BlockBalance.importBlockWith_balEq`: it names the
accumulation. The entropy is η′₀ and the reports are 𝐑, both from the guarantees prefix run
`throughGuarantees` (`Spec.StateInv.accPreOf`, the pre-state `Spec.StateInv.importBlockWith_acc`
names). So a bound proved about that accumulation (`accumulate_total_le` under `BlockRoom` at
`accPreOf σ pre` and `pre.avail`) carries over to σ′'s balances. -/

namespace Spec.BlockBalance

open JAM Spec.BlockImport Spec.StateInv

/-- **Outside accumulation, block import changes no balance, at the run it makes**: the guarantees
    prefix succeeds with some `pre`; the accumulation from `accPreOf σ pre` at slot `H_T` over
    `pre.avail` succeeds with some `acc`; σ′'s accounts have `acc`'s keys and balances. -/
theorem importBlockWith_balEq_at {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t)) :
    ∃ (pre : Pre) (acc : AccResult), throughGuarantees params c chain σ B = .ok pre ∧
      accumulate params (accPreOf σ pre) B.header.slot pre.avail = .ok acc ∧
      BalEq σ'.accounts acc.state.pstate.accounts := by
  obtain ⟨pre, acc, hpre, hacc, -, -, -, e⟩ := importBlockWith_acc h
  exact ⟨pre, acc, hpre, hacc, e ▸ integrate_balEq _ _ _⟩

end Spec.BlockBalance
