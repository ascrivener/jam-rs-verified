import Spec.BlockImport
import Spec.BlockStats
import Spec.AccumulateTop
import Spec.JamAccumulate.Conservation.Block
import Spec.JamAccumulate.Deposit
import JAM.Theorems.Safrole
import Spec.Blake2b
import Spec.ByteArray

/-! # jam-lean facts for the block-import witness

Characterisation lemmas used by `Refines.JamBlock.Witness`, which instantiates every hypothesis of
`Refines.JamBlock.Discharge.import_block_with_spec` at one concrete chain state and block: a block with no
assurances makes no report available (`throughGuarantees_avail_nil`); an accumulation with no reports, an
empty ready queue and no always-accumulate services does no work: its setup accumulates nothing
(`accPrep_empty`), $\Delta_+$'s first round has work count 0 (`roundSplit_nil`), and the accounts come out
unchanged (`accumulate_empty_accounts`); Safrole's κ′ is σ's κ or γ_P (`safroleStage_active`). -/

namespace Spec.BlockWitness

open JAM Spec.BlockImport

/-! ## No assurances, no available reports -/

/-- **With no assurances, `assurances` makes no report available**: every core's assurance count is 0,
    which is not above two thirds of the validators. -/
theorem assurances_nil (params : Params) (c : Crypto) (i : AssurancesInput) (ρ : AvailAssignments)
    {R : List WorkReport} {ρ' : AvailAssignments} (h : assurances params c i ρ [] = .ok (R, ρ')) :
    R = [] := by
  unfold assurances at h
  simp at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm

/-- **A block with no assurances has no available reports** (**R** = []). -/
theorem throughGuarantees_avail_nil {params : Params} {c : Crypto} {chain : Chain} {σ : State}
    {B : Block} {p : Pre} (hB : B.extrinsic.assurances = []) (h : throughGuarantees params c chain σ B = .ok p) :
    p.avail = [] := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨dOut, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨saf', -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨x, ha, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨g, -, h⟩ := Spec.BlockStats.bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold assurancesStage at ha
  rw [hB] at ha
  exact assurances_nil params c _ _ (Spec.BlockStats.mapError_ok ha)

/-! ## An accumulation with nothing to do -/

/-- **$\Delta_+$'s split with no transfers, no reports and no free services**: nothing fits and the work
    count is 0. -/
theorem roundSplit_nil (g : Int) (e : PartialState) :
    Spec.Acc.roundSplit g [] [] e ∅ = (0, [], [], 0) := by
  unfold Spec.Acc.roundSplit
  simp [partitionXfers]
  split <;> rfl

theorem readyOrder_nil : readyOrder [] = [] := by
  rw [readyOrder]; rfl

theorem editQueue_nil (x : OctetSet) : editQueue [] x = [] := rfl

/-- **With no reports and an empty ready queue, the setup accumulates nothing** ($\mathbf{R}^\ast = []$). -/
theorem accPrep_empty (params : Params) (pre : AccState) (slot : Nat) (hr : ∀ q ∈ pre.ready, q = []) :
    (Spec.Acc.accPrep params pre slot []).1 = [] := by
  have hf : ∀ l : List (List ReadyEntry), (∀ q ∈ l, q = []) → l.flatten = [] := fun l hl => by
    rw [List.flatten_eq_nil_iff]; exact hl
  have h1 := hf (pre.ready.drop (slot % params.epochLen)) (fun q hq => hr q (List.mem_of_mem_drop hq))
  have h2 := hf (pre.ready.take (slot % params.epochLen)) (fun q hq => hr q (List.mem_of_mem_take hq))
  unfold Spec.Acc.accPrep
  simp only [List.filter_nil, List.map_nil, editQueue_nil, h1, h2, List.append_nil, readyOrder_nil]

/-- The setup's round bound is a successor (it is $|\mathbf{R}^\ast| + g / \mathsf{G}_T + 2$). -/
theorem accPrep_rounds (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) :
    ∃ k, (Spec.Acc.accPrep params pre slot reports).2.2 = k + 1 :=
  ⟨_, rfl⟩

/-- **Every-round properties of an accumulation with nothing to do** reduce to the starting state. -/
theorem allRounds_nil (params : Params) (entropy : List UInt8) (slot : Nat) (P : PartialState → Prop)
    (fuel : Nat) (g : Int) (e : PartialState) (h : P e) :
    Spec.Acc.AllRounds params entropy slot P (fuel + 1) g [] [] e ∅ := by
  unfold Spec.Acc.AllRounds
  rw [roundSplit_nil]
  exact ⟨h, Or.inl rfl⟩

theorem seqRoom_nil (params : Params) (entropy : List UInt8) (slot : Nat) (fuel : Nat) (g : Int)
    (e : PartialState) : Spec.Acc.SeqRoom params entropy slot (fuel + 1) g [] [] e ∅ := by
  unfold Spec.Acc.SeqRoom
  rw [roundSplit_nil]
  exact Or.inl rfl

/-- **An accumulation with nothing to do leaves the accounts as they were.** -/
theorem accumulate_empty_accounts (params : Params) (pre : AccState) (slot : Nat)
    (hr : ∀ q ∈ pre.ready, q = []) (ha : pre.pstate.alwaysAcc = ∅) {res : AccResult}
    (h : accumulate params pre slot [] = .ok res) : res.state.pstate.accounts = pre.pstate.accounts := by
  rw [Spec.AccTop.accumulate_eq] at h
  obtain ⟨k, hk⟩ := accPrep_rounds params pre slot []
  rw [hk, accPrep_empty params pre slot hr, ha, Spec.Acc.accSeq_succ_eq, roundSplit_nil] at h
  simp only [↓reduceIte, Except.bind, Except.ok.injEq] at h
  subst h
  simp [Spec.AccTop.accFinish, Spec.AccTop.statsOf]

/-! ## κ′ -/

/-- **Safrole's κ′ is σ's κ or γ_P** (γ_P on an epoch change). -/
theorem safroleStage_active {params : Params} {c : Crypto} {σ : State} {B : Block} {dOut : DisputesOutput}
    {saf' : SafroleState} (h : safroleStage params c σ B dOut = .ok saf') :
    saf'.active = σ.active ∨ saf'.active = σ.pending := by
  unfold safroleStage at h
  obtain ⟨r, hr, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨s', o⟩ := r
  dsimp only at h
  obtain ⟨_, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨_, -, h⟩ := Spec.BlockStats.bind_ok' h
  cases h
  obtain ⟨-, -, -, -, -, h1, h2⟩ := safrole_shape (Spec.BlockStats.mapError_ok hr)
  by_cases he : epochChange params σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList, tickets := B.extrinsic.tickets,
        offenders := dOut.state.offenders.toList }
  · exact Or.inr (h1 he).1
  · exact Or.inl (h2 he).1

/-! ## H_R and H_X are 32 octets -/

theorem hashNode_length (n : List UInt8) : (Trie.hashNode n).length = 32 := by
  unfold Trie.hashNode
  rw [Spec.toList_eq_data, Array.length_toList, ByteArray.size_data, Spec.Blake2b.hash256_size]

/-- **$M$ is 32 octets** on every dictionary. -/
theorem merkle_length (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) :
    (Trie.merkle fuel depth d).length = 32 := by
  unfold Trie.merkle
  split
  · rfl
  · exact hashNode_length _
  · rfl
  · exact hashNode_length _

/-- **The state root is 32 octets.** -/
theorem root_length (σ : State) : σ.root.length = 32 := by
  unfold State.root Trie.root
  exact merkle_length _ _ _

/-- **The extrinsic hash is 32 octets.** -/
theorem extrinsic_hash_length (x : Extrinsic) : x.hash.length = 32 := by
  unfold Extrinsic.hash hashL
  rw [Spec.toList_eq_data, Array.length_toList, ByteArray.size_data, Spec.Blake2b.hash256_size]

end Spec.BlockWitness
