import Spec.StateInv.Def
import Spec.StateInv.Block
import Spec.StateInv.Rho
import Spec.StateInv.DisputesStage
import Spec.StateInv.History
import Spec.AccumulateTop
import Spec.BlockStats

/-! # Block import keeps S1, S2, S3, S4 and S6b

Each theorem says a successful jam-lean `importBlockWith` keeps one field of the chain invariant
`StateInv`, from the stage lemmas that carry it:
- S1 (`rho_preserved`): disputes, assurances and guarantees each keep `RhoBound`;
- S2 (`psi_preserved`): disputes keeps `PsiBound` at the new slot, which Safrole puts above τ;
- S3 (`belt_preserved`): recent history appends at most one peak at the new slot;
- S4 (`ready_preserved`): accumulation keeps `ReadyBound`, given S1 of σ (assurances then bound the
  newly available reports, `ReportsBound`);
- S6b (`deposit_preserved`): accumulation and preimage integration keep `DepositOK`.

No hypothesis beyond `StateInv`'s own fields of σ. Stated on jam-lean's side, through
`Spec.BlockImport.importBlockWith_eq` and `throughGuarantees_stages`. -/

namespace Spec.StateInv

open JAM Spec.BlockImport Spec.BlockStats

/-- What the guarantees prefix's success gives S1–S3: the disputes, assurances and guarantees
    transitions that produced `pre`, and Safrole's slot check $\tau < \mathbf{H}_T$. -/
theorem throughGuarantees_outs {params c chain σ B pre}
    (h : throughGuarantees params c chain σ B = .ok pre) :
    (∃ i, disputesTransition params c i σ.disputes σ.avail B.extrinsic.disputes = .ok pre.dOut) ∧
    σ.tau < B.header.slot ∧
    (∃ i, assurances params c i pre.dOut.assignments B.extrinsic.assurances = .ok (pre.avail, pre.rhoDD)) ∧
    (∃ i, guarantees params c i σ.accounts pre.rhoDD B.extrinsic.guarantees = .ok pre.gOut) := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := bind_ok' h
  obtain ⟨dOut, hd, h⟩ := bind_ok' h
  obtain ⟨saf', hs, h⟩ := bind_ok' h
  obtain ⟨-, -, h⟩ := bind_ok' h
  obtain ⟨⟨avail, rhoDD⟩, ha, h⟩ := bind_ok' h
  dsimp only at h
  obtain ⟨gOut, hg, h⟩ := bind_ok' h
  cases h
  refine ⟨?_, ?_, ⟨_, mapError_ok ha⟩, ⟨_, mapError_ok hg⟩⟩
  · unfold disputesStage at hd
    obtain ⟨d, hd', hd⟩ := bind_ok' hd
    obtain ⟨_, -, hd⟩ := bind_ok' hd
    cases hd
    exact ⟨_, mapError_ok hd'⟩
  · obtain ⟨_, hr⟩ := safroleStage_ok hs
    exact safrole_ok_slot hr

/-- The fields of σ′ that S1–S3 read: ρ′ is the guarantees output's, ψ′ the disputes output's,
    τ′ = $\mathbf{H}_T$, and the recent history is `recentHistoryOf` of σ's belt at slot $\mathbf{H}_T$. -/
theorem afterGuarantees_outs {params σ B pre σ' t}
    (h : afterGuarantees params σ B pre = .ok (σ', t)) :
    ∃ i : HistoryInput, σ'.avail = pre.gOut.assignments ∧ σ'.disputes = pre.dOut.state ∧
      σ'.tau = B.header.slot ∧ σ'.recent = recentHistoryOf params pre.recentDagger σ.recent.belt i ∧
      i.slot = B.header.slot := by
  unfold afterGuarantees at h
  obtain ⟨acc, -, h⟩ := bind_ok' h
  obtain ⟨accs, -, h⟩ := bind_ok' h
  split at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

section
variable {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block} {t : ImportTrace}

/-- **Block import keeps S1** (`StateInv.rho`): $|\rho'| = \mathsf{C}$ and every pending report meets
    `ReportOK`. -/
theorem rho_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hρ : RhoBound params σ.avail) : RhoBound params σ'.avail := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, hafter⟩ := bind_ok h
  obtain ⟨⟨_, hd⟩, -, ⟨_, ha⟩, ⟨_, hg⟩⟩ := throughGuarantees_outs hpre
  obtain ⟨_, e_avail, -⟩ := afterGuarantees_outs hafter
  rw [e_avail]
  exact guarantees_rhoBound _ _ _ _ _ _ _ hg
    (assurances_rhoBound _ _ _ _ _ _ _ ha (disputesTransition_rhoBound hd hρ)).1

/-- **Block import keeps S2** (`StateInv.psi`): the ψ sets meet `PsiBound` at τ′. -/
theorem psi_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hψ : PsiBound σ.disputes σ.tau) : PsiBound σ'.disputes σ'.tau := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, hafter⟩ := bind_ok h
  obtain ⟨⟨_, hd⟩, hslot, -, -⟩ := throughGuarantees_outs hpre
  obtain ⟨_, -, e_psi, e_tau, -⟩ := afterGuarantees_outs hafter
  rw [e_psi, e_tau]
  exact disputesTransition_psiBound hd hψ hslot

/-- **Block import keeps S3** (`StateInv.belt`): $|\beta'_B| \le \tau' + 1$. -/
theorem belt_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hb : BeltBound σ.recent.belt σ.tau) : BeltBound σ'.recent.belt σ'.tau := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, hafter⟩ := bind_ok h
  obtain ⟨-, hslot, -, -⟩ := throughGuarantees_outs hpre
  obtain ⟨i, -, -, e_tau, e_rec, e_slot⟩ := afterGuarantees_outs hafter
  rw [e_rec, e_tau, ← e_slot]
  exact beltBound_step params _ _ i σ.tau hb (e_slot ▸ hslot)

/-- **Block import keeps S4** (`StateInv.ready`), given S1 of σ: assurances bound the block's newly
    available reports (`ReportsBound`), and accumulation keeps `ReadyBound`. -/
theorem ready_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hρ : RhoBound params σ.avail) (hr : Spec.AccTop.ReadyBound params (accView σ)) :
    Spec.AccTop.ReadyBound params (accView σ') := by
  obtain ⟨pre, acc, hpre, hacc, -, e_ready, -⟩ := importBlockWith_acc h
  obtain ⟨⟨_, hd⟩, -, ⟨_, ha⟩, -⟩ := throughGuarantees_outs hpre
  obtain ⟨-, hRl, hRok⟩ := assurances_rhoBound _ _ _ _ _ _ _ ha (disputesTransition_rhoBound hd hρ)
  have hpre' : Spec.AccTop.ReadyBound params (accPreOf σ pre) :=
    (readyBound_accView_iff params σ _ rfl).mpr hr
  have hpost := Spec.AccTop.accumulate_readyBound params _ _ _ acc hacc hpre'
    ⟨hRl, fun r hr => (hRok r hr).1⟩
  exact (readyBound_accView_iff params σ' acc.state e_ready.symm).mp hpost

/-- **Block import keeps S6b** (`DepositOK`; not a `StateInv` field since 2026-12-01): every account keeps its threshold balance and its
    gratis offset fits 64 bits. -/
theorem deposit_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hd : Spec.Acc.DepositOK σ.accounts) : Spec.Acc.DepositOK σ'.accounts := by
  obtain ⟨pre, acc, -, hacc, -, -, -, e_acc⟩ := importBlockWith_acc h
  rw [e_acc]
  exact Spec.Acc.integrateProvisions_dep _ _ (Spec.Acc.accumulate_dep params _ _ _ hd acc hacc) _

end

end Spec.StateInv
