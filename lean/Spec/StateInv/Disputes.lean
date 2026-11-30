import JAM.Disputes

/-! # StateInv S2: ψ grows by a bounded amount per block (STF audit n1)

ψ′ is `disputesPosterior ψ v x` for the verdicts **v** of $\mathbf{E}_V$ ($|\mathbf{v}| = |\mathbf{E}_V|$), and an
accepted extrinsic has at most $\mathsf{N}_V = 16$ verdicts, 16 culprits and 16 faults (GP eq. 10.2,
which `JAM.disputesTransition` checks first). So each of ψ_G, ψ_B, ψ_W gains at most 16 hashes and ψ_O
at most 32 keys (`posterior_growth`).

With τ′ > τ on every accepted block, `PsiBound ψ τ` ($|\psi_G|, |\psi_B|, |\psi_W| \le 16\tau$,
$|\psi_O| \le 32\tau$) is inductive (`psiBound_step`). It gives the disputes stage's `StateCap`
(each size + 16 or 32 ≤ usize::MAX) for every τ < 2^32.

**Limitation:** a loaded state (genesis, a trace's pre-state) can be GP-valid and still fail
`PsiBound`, e.g. a large ψ at a small τ; `check_state_inv` then rejects it. jam-lean side only. -/

namespace Spec.StateInv

open JAM

theorem mapM_option_length {α β : Type} (f : α → Option β) (l : List α) (r : List β)
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some rs => simp [hfa, hl] at h; subst h; simp [ih rs hl]

/-- The verdicts **v** of $\mathbf{E}_V$ have one entry per verdict. -/
theorem verdicts_length (params : Params) (i : DisputesInput) (xv : List Verdict)
    (v : List (List UInt8 × Outcome)) (h : verdicts params i xv = some v) : v.length = xv.length :=
  mapM_option_length _ xv v h

theorem union_ofList_size (A : OctetSet) (l : List (List UInt8)) :
    (A.union (Std.ExtTreeSet.ofList l)).size ≤ A.size + l.length := by
  rw [Std.ExtTreeSet.union_eq]
  have h1 := Std.ExtTreeSet.size_union_le_size_add_size (t₁ := A) (t₂ := Std.ExtTreeSet.ofList l)
  have h2 := Std.ExtTreeSet.size_ofList_le (l := l) (cmp := compare)
  omega

theorem judgedAs_size (A : OctetSet) (v : List (List UInt8 × Outcome)) (o : Outcome) :
    (A.union (judgedAs v o)).size ≤ A.size + v.length := by
  unfold judgedAs
  have := union_ofList_size A ((v.filter (·.2 == o)).map (·.1))
  have hl : ((v.filter (·.2 == o)).map (·.1)).length ≤ v.length := by
    simpa using List.length_filter_le _ v
  omega

/-- **ψ's growth in one block**: each verdict set gains at most |**v**| hashes, and the offenders at most
    one key per culprit and per fault. -/
theorem posterior_growth (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes) :
    (disputesPosterior ψ v x).good.size ≤ ψ.good.size + v.length ∧
    (disputesPosterior ψ v x).bad.size ≤ ψ.bad.size + v.length ∧
    (disputesPosterior ψ v x).wonky.size ≤ ψ.wonky.size + v.length ∧
    (disputesPosterior ψ v x).offenders.size ≤ ψ.offenders.size + x.culprits.length + x.faults.length := by
  refine ⟨judgedAs_size _ _ _, judgedAs_size _ _ _, judgedAs_size _ _ _, ?_⟩
  show ((ψ.offenders.union (.ofList (x.culprits.map (·.key.toList)))).union
    (.ofList (x.faults.map (·.key.toList)))).size ≤ _
  have h1 := union_ofList_size ψ.offenders (x.culprits.map (·.key.toList))
  have h2 := union_ofList_size (ψ.offenders.union (.ofList (x.culprits.map (·.key.toList))))
    (x.faults.map (·.key.toList))
  simp only [List.length_map] at h1 h2
  omega

/-- **S2**: $|\psi_G|, |\psi_B|, |\psi_W| \le 16\tau$ and $|\psi_O| \le 32\tau$. -/
def PsiBound (ψ : DisputesState) (tau : Nat) : Prop :=
  ψ.good.size ≤ 16 * tau ∧ ψ.bad.size ≤ 16 * tau ∧ ψ.wonky.size ≤ 16 * tau ∧ ψ.offenders.size ≤ 32 * tau

/-- **S2 is kept** by a posterior within eq. 10.2's bounds, at a slot above the prior one. -/
theorem psiBound_step (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes)
    (tau tau' : Nat) (h : PsiBound ψ tau) (hslot : tau < tau') (hv : v.length ≤ 16)
    (hc : x.culprits.length ≤ 16) (hf : x.faults.length ≤ 16) :
    PsiBound (disputesPosterior ψ v x) tau' := by
  obtain ⟨g, b, w, o⟩ := posterior_growth ψ v x
  obtain ⟨hg, hb, hw, ho⟩ := h
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- `PsiBound` at τ < 2^32 gives the disputes stage's capacity bound `StateCap` (each size + 16, or + 32
    for the offenders, at most $2^{64} - 1$). -/
theorem psiBound_cap (ψ : DisputesState) (tau : Nat) (h : PsiBound ψ tau) (ht : tau < 2 ^ 32) :
    ψ.good.size + 16 ≤ 2 ^ 64 - 1 ∧ ψ.bad.size + 16 ≤ 2 ^ 64 - 1 ∧ ψ.wonky.size + 16 ≤ 2 ^ 64 - 1 ∧
      ψ.offenders.size + 32 ≤ 2 ^ 64 - 1 := by
  obtain ⟨hg, hb, hw, ho⟩ := h
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- An empty ψ satisfies S2 at every τ. -/
theorem psiBound_empty (tau : Nat) : PsiBound {} tau := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

end Spec.StateInv
