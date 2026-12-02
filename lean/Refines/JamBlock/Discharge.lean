import Refines.JamBlock.Assembly
import Refines.JamAccumulate.FinalEntries
import Spec.StateInv.Def
import Spec.BlockImportAssembly

/-! # Discharging `import_block_with_spec_run`'s run-level hypotheses from the chain invariant

Each lemma derives one run-level hypothesis of `Refines.JamBlock.Assembly.import_block_with_spec_run`
from jam-lean's `Spec.StateInv.StateInv` and `ParamsOK`:
* `readyBound_of_inv` (ω, S4), `reportsBound_of_inv` (**R**, from S1 through disputes and assurances),
  `alwaysAcc_lt_of_inv` (R-c);
* `prepFits_of_inv` (ξ from S4b, ω from S4, **R** and its dependency counts from S1, with
  `ParamsOK.reportDeps`). -/

namespace Refines.JamBlock.Discharge

open JAM Spec.BlockImport Spec.StateInv

theorem readyBound_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Spec.AccTop.ReadyBound P (accPreOf σ p) :=
  fun _ _ => (readyBound_accView_iff P σ _ rfl).2 hI.ready

theorem reportsBound_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Spec.AccTop.ReportsBound P p.avail := by
  intro p hp
  obtain ⟨h1, h2⟩ := Spec.BlockImportAssembly.throughGuarantees_avail hp hI.rho
  exact ⟨h1, fun r hr => (h2 r hr).1⟩

theorem alwaysAcc_lt_of_inv {P : Params} {σ : State} (hI : StateInv P σ) : σ.alwaysAcc.size < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hI.alwaysAccSize (by unfold aaMax; decide)

theorem sum_le_mul {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ k) → (l.map f).sum ≤ l.length * k
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sum_le_mul f k xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]; omega

theorem prepFits_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) (hP : ParamsOK P) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Assembly.PrepFits (accPreOf σ p) p.avail := by
  intro p hp
  have hJ := hP.reportDeps
  obtain ⟨hl, hok⟩ := Spec.BlockImportAssembly.throughGuarantees_avail hp hI.rho
  have hd := hP.digests
  have hi := hP.items_pos
  -- C·(E+1) < 2^32, so C < 2^32 and E < 2^32
  have hCE : P.coreCount * (P.epochLen + 1) < 2 ^ 32 := by
    have : P.coreCount * (P.epochLen + 1) ≤ P.maxPackageItems * P.coreCount * (P.epochLen + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hi
    omega
  have hm : P.epochLen * (P.coreCount * (P.epochLen + 1)) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rcases Nat.eq_zero_or_pos P.coreCount with h0 | h0
    · simp [h0]
    · have : P.epochLen + 1 ≤ P.coreCount * (P.epochLen + 1) := Nat.le_mul_of_pos_left _ h0
      exact Nat.mul_le_mul (by omega) (by omega)
  -- ξ: E entries of size ≤ C·(E+1)
  have hξ : ((accPreOf σ p).accumulated.map (·.size)).sum ≤ P.epochLen * (P.coreCount * (P.epochLen + 1)) := by
    have := sum_le_mul (fun x : OctetSet => x.size) _ σ.accumulated hI.accumulated.2
    rw [hI.accumulated.1] at this
    exact this
  -- ω: E queues of length ≤ C
  have hω : ((accPreOf σ p).ready.map (·.length)).sum ≤ P.epochLen * P.coreCount := by
    have hr := hI.ready
    simp only [Spec.AccTop.ReadyBound, accView] at hr
    have := sum_le_mul (fun q : List ReadyEntry => q.length) P.coreCount σ.ready (fun q hq => (hr.2 q hq).1)
    rw [hr.1] at this
    exact this
  have hm2 : P.epochLen * P.coreCount + P.coreCount = P.coreCount * (P.epochLen + 1) := by
    rw [Nat.mul_succ, Nat.mul_comm]
  refine ⟨by omega, ?_, by omega⟩
  intro r hr
  have := (hok r hr).2
  omega

open Aeneas.Std in
/-- **hbelt** from S3: |β_B| ≤ τ + 1 and τ is a `u32`, so the belt's length is below a 64-bit `usize`. -/
theorem belt_lt_of_inv {P : Params} (s : jam_block.state.State) (hI : StateInv P (Bridge.Block.stateOf s))
    (h64 : 2 ^ 32 < Usize.max) : s.belt.length < Usize.max := by
  have hb := hI.belt
  simp only [BeltBound, Bridge.Block.stateOf, Bridge.History.mmr, List.length_map] at hb
  have ht := s.tau.hBounds
  simp only [UScalarTy.numBits] at ht
  simp only [alloc.vec.Vec.length]
  omega

/-! ## `AllRes` from its per-block part and `EntriesFit` -/

section
open Spec.Acc Refines.JamAccumulate.Seq Refines.JamAccumulate.SeqCap Aeneas.Std
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- `RoundRes` without `EntriesFit`: (2) each needed service's inputs encoding fits (`OneOKJ`), and (6)
    the merged accounts' dictionaries have room for the provisions (`PreimageCap`, option B). -/
def RoundJ (E : PartialState) (T : List DeferredTransfer) (Rr : List WorkReport) (F : Std.ExtTreeMap Nat Nat) :
    Prop :=
  (∀ s ∈ neededOf E (ssOf T Rr F), OneOKJ T Rr s) ∧
  ∀ n, collectNew E.accounts ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).state.accounts) = .ok n →
    ∀ k a, (mergedOf params entropy slot E T Rr F n).get? k = some a →
      a.entries.size < Usize.max ∧ a.preimages.size + (provsOf params entropy slot E T Rr F).size < Usize.max

/-- `RoundJ` at every round of jam-lean's `accSeq` run (as `AllRes`). -/
def AllJ : Nat → Int → List DeferredTransfer → List WorkReport → PartialState → Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    match roundSplit g t r e f with
    | (i, tBang, tQ, n) =>
      n = 0 ∨
        (RoundJ params entropy slot e tBang (r.take i) f ∧
          match accPar params entropy slot e tBang (r.take i) f with
          | .ok (eStar, tStar, _, uStar) =>
            AllJ fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
              (tQ ++ tStar) (r.drop i) eStar ∅
          | .error _ => True)

theorem allRes_of : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), AllJ params entropy slot fuel g t r e f →
    AllRounds params entropy slot EntriesFit fuel g t r e f → AllRes params entropy slot fuel g t r e f
  | 0, _, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, hJ, hE => by
    unfold AllJ at hJ
    unfold AllRounds at hE
    unfold AllRes
    obtain ⟨hEe, hE⟩ := hE
    rcases hs : roundSplit g t r e f with ⟨i, tBang, tQ, n⟩
    rw [hs] at hJ hE
    dsimp only at hJ hE ⊢
    rcases hE with h0 | hE
    · exact Or.inl h0
    rcases hJ with h0 | ⟨⟨h1, h2⟩, hJ⟩
    · exact Or.inl h0
    refine Or.inr ⟨⟨h1, hEe, h2⟩, ?_⟩
    rcases ha : accPar params entropy slot e tBang (r.take i) f with _ | ⟨eStar, tStar, _, uStar⟩
    · trivial
    · rw [ha] at hJ hE
      exact allRes_of fuel _ _ _ _ _ hJ hE

end

/-! ## The per-block accumulation conditions and the footprint hypothesis -/

open Spec.Acc Refines.JamAccumulate.Seq Refines.JamAccumulate.SeqCap Aeneas.Std in
/-- **`BlockAccOK`**: per-block conditions on the block's accumulation, from σ over the prefix's **R**
    (none is implied by the chain invariant or the block limits):
    1. `AccGasOK`: `AccGasBound`, the block's accumulation gas is below $2^{63}$, and `AccStatsGasFit`,
       every service's accumulation gas statistic $G(s)$ is below $2^{64}$ (the paper's $\mathbb{N}_G$).
       Neither follows from `StateInv`: a privileged `bless` can set χ_Z values up to $2^{64} - 1$, and
       with deferred transfers to itself a service's $G(s)$ passes $2^{64}$ from about $g = 2^{37.1}$,
       where the Rust wraps it (`AccStatsGasFit`'s docstring has the case);
    2. `BlockRoom`: every Δ₁ run of every round has room for `new`'s service-id search (`IdRoom`,
       findings F8). The round balance totals below $2^{64}$ are not assumed: `accFits_of_total`
       derives them from `BlockRoom` and `StateInv`'s `BalanceBound` (`accFits_of`);
    3. `AllJ`: at every round, each needed service's inputs encoding fits a `usize` (`OneOKJ`) and the
       merged accounts' dictionaries have room for the round's provisions (`PreimageCap`, option B);
    4. the final accounts' dictionaries have room for the block's preimages ($+256$, `PreimageCap`).
    (The final accounts' entry counts below `usize::MAX` are derived, not assumed:
    `Refines.JamAccumulate.Seq.accumulate_entries_lt_usize`, in `preimageCap_of`.) -/
def BlockAccOK (P : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) : Prop :=
  ∀ p, throughGuarantees P c chain σ B = .ok p →
    let A := accPreOf σ p
    let slot := B.header.slot
    Refines.JamAccumulate.Stf.AccGasOK P A slot p.avail ∧ BlockRoom P A slot p.avail ∧
    AllJ P A.entropy slot (accPrep P A slot p.avail).2.2 (accPrep P A slot p.avail).2.1 []
      (accPrep P A slot p.avail).1 A.pstate A.pstate.alwaysAcc ∧
    ∀ res, JAM.accumulate P A slot p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.preimages.size + 256 ≤ Usize.max

open Spec.Acc in
/-- **`AcctCap`** (row (A′), a **capacity hypothesis**, undischarged): at every round's starting state of
    the block's accumulation, every account's storage-entry count plus $\lfloor(2^{64}-1)/2193\rfloor$
    is below $2^{64}-1$ (`Refines.JamAccumulate.Seq.EntriesFit`), i.e. no account holds more than about
    $1.8 \cdot 10^{19}$ entries. This is the only thing the proofs use it for. (Until 2026-12-01 it was
    `FootprintInv` at every round, which with `StateInv`'s former deposit and footprint fields implies
    this, `Refines.JamAccumulate.Seq.entriesFit_allRounds`; that form assumed an invariant nothing in
    Lean establishes.) -/
def AcctCap (P : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) : Prop :=
  ∀ p, throughGuarantees P c chain σ B = .ok p →
    let A := accPreOf σ p
    let slot := B.header.slot
    AllRounds P A.entropy slot Refines.JamAccumulate.Seq.EntriesFit (accPrep P A slot p.avail).2.2
      (accPrep P A slot p.avail).2.1 [] (accPrep P A slot p.avail).1 A.pstate A.pstate.alwaysAcc

section
variable {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}

theorem accFits_of (hI : StateInv P σ) (hB : BlockAccOK P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      Spec.Acc.AccFits P (accPreOf σ p) B.header.slot p.avail :=
  fun p hp => Spec.Acc.accFits_of_total P _ _ _ (hB p hp).2.1 hI.balance

theorem accGas_of (hB : BlockAccOK P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      Refines.JamAccumulate.Stf.AccGasOK P (accPreOf σ p) B.header.slot p.avail :=
  fun p hp => (hB p hp).1

theorem allRes_of_block (hB : BlockAccOK P c chain σ B) (hA : AcctCap P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      let A := accPreOf σ p; let slot := B.header.slot
      Refines.JamAccumulate.SeqCap.AllRes P A.entropy slot (Spec.Acc.accPrep P A slot p.avail).2.2
        (Spec.Acc.accPrep P A slot p.avail).2.1 [] (Spec.Acc.accPrep P A slot p.avail).1
        A.pstate A.pstate.alwaysAcc :=
  fun p hp => allRes_of P _ _ _ _ _ _ _ _ (hB p hp).2.2.1 (hA p hp)

theorem preimageCap_of (hB : BlockAccOK P c chain σ B) (hA : AcctCap P c chain σ B)
    (h64 : 2 ^ 32 < Aeneas.Std.Usize.max) :
    ∀ p res, throughGuarantees P c chain σ B = .ok p →
      JAM.accumulate P (accPreOf σ p) B.header.slot p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Aeneas.Std.Usize.max ∧ a.preimages.size + 256 ≤ Aeneas.Std.Usize.max :=
  fun p res hp hr k a h =>
    ⟨Refines.JamAccumulate.Seq.accumulate_entries_lt_usize_of_fit P _ _ _ (hA p hp) h64 res hr k a h,
      (hB p hp).2.2.2 res hr k a h⟩

end

/-! ## `import_block_with_spec` -/

private theorem flatMap_len_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- **`StateCap` from the chain invariant**: S2 (`PsiBound ψ τ`) at the Rust slot τ (a `u32`, so
    τ < 2^32) bounds each of ψ's sets well below $2^{64}$ (`Spec.StateInv.psiBound_cap`), which on a
    64-bit target (`h64`) is `Usize.max`; under `StateInvR` the Rust sets' lengths are jam-lean's sizes. -/
theorem stateCap_of_inv {P : Params} (s : jam_block.state.State) (hI : StateInv P (Bridge.Block.stateOf s))
    (hs : Bridge.Block.StateInvR s) (h64 : 2 ^ 32 < Aeneas.Std.Usize.max) : Bridge.StateCap s.disputes := by
  have ht : (Bridge.Block.stateOf s).tau < 2 ^ 32 := by
    have := s.tau.hBounds
    simpa [Bridge.Block.stateOf] using this
  obtain ⟨g, b, w, o⟩ := Spec.StateInv.psiBound_cap _ _ hI.psi ht
  have hU : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by
    rcases Aeneas.Std.Usize.bounds_eq with h | h <;>
      simp [h, Aeneas.Std.U32.max, Aeneas.Std.U64.max, Aeneas.Std.U32.numBits, Aeneas.Std.U64.numBits] at h64 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hs.disputes
  simp only [Bridge.Block.stateOf, Bridge.disputesState,
    Bridge.JamCollections.sortedSet_size _ _ h1, Bridge.JamCollections.sortedSet_size _ _ h2,
    Bridge.JamCollections.sortedSet_size _ _ h3, Bridge.JamCollections.sortedSet_size _ _ h4] at g b w o
  exact ⟨by omega, by omega, by omega, by omega⟩

open Aeneas Aeneas.Std in
/-- **`KnownFits` from the chain invariant**: the known-package lists hold at most
    $(\mathsf{H} + \mathsf{E}(\mathsf{E}+1) + \mathsf{E} + 1)\mathsf{C}$ hashes: β_H by L8, ξ by S4b, ω by S4, ρ by S1;
    `ParamsOK.knownLim` puts that below $2^{64}$. -/
theorem knownFits_of_inv {P : Params} (s : jam_block.state.State) (hI : StateInv P (Bridge.Block.stateOf s))
    (hs : Bridge.Block.StateInvR s) (hP : Refines.JamBlock.ParamsOK P) (h64 : 2 ^ 32 < Usize.max) : Refines.JamBlock.Import.KnownFits s := by
  have hH := hI.lengths.history
  have hR := hI.lengths.reported
  obtain ⟨hωl, hω⟩ := hI.ready
  obtain ⟨hξl, hξ⟩ := hI.accumulated
  obtain ⟨hρl, -⟩ := hI.rho
  simp only [Bridge.Block.stateOf, List.length_map, List.forall_mem_map, accView] at hH hR hωl hω hξl hξ
  simp only [Bridge.Block.stateOf, Bridge.availAssignments, List.length_map] at hρl
  have h1 : (s.recent_history.val.flatMap (fun b => b.reported.val.map (·.key))).length ≤
      s.recent_history.val.length * P.coreCount := by
    refine flatMap_len_le _ _ _ (fun b hb => ?_)
    have := hR b hb
    simp only [Bridge.recentBlock] at this
    rw [Bridge.JamCollections.sortedMap_size _ _ _ (hs.recent b hb)] at this
    simpa using this
  have h2 : (s.accumulated.val.flatMap (·.val)).length ≤
      s.accumulated.val.length * (P.coreCount * (P.epochLen + 1)) := by
    refine flatMap_len_le _ _ _ (fun x hx => ?_)
    have := hξ x hx
    have e : (Bridge.hashSet x).size = x.val.length := by
      unfold Bridge.hashSet
      rw [Std.ExtTreeSet.size_ofList, List.length_map]
      exact (hs.accumulated x hx).imp (fun hab => by rw [hab]; simp)
    omega
  have h3 : (s.ready.val.flatMap (fun q => q.val.map (·.report.spec.package_hash))).length ≤
      s.ready.val.length * P.coreCount := by
    refine flatMap_len_le _ _ _ (fun q hq => ?_)
    have := (hω q hq).1
    simpa using this
  have h4 : (s.avail.val.filterMap (·.map (·.guarantee.report.spec.package_hash))).length ≤
      s.avail.val.length := List.length_filterMap_le _ _
  have hL := hP.knownLim
  have hU : Usize.max = 2 ^ 64 - 1 := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits] at h64 ⊢
  unfold Refines.JamBlock.Import.KnownFits Refines.JamBlock.Import.pkList
  simp only [List.length_append]
  rw [hU, hωl] at *
  rw [hξl] at h2
  rw [hρl] at h4
  have : s.recent_history.val.length * P.coreCount ≤ P.recentHistoryLen * P.coreCount :=
    Nat.mul_le_mul_right _ hH
  have e : (P.recentHistoryLen + P.epochLen * (P.epochLen + 1) + P.epochLen + 1) * P.coreCount =
      P.recentHistoryLen * P.coreCount + P.epochLen * (P.coreCount * (P.epochLen + 1)) +
      P.epochLen * P.coreCount + P.coreCount := by ring
  omega

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Bridge.JamCollections Refines.JamBlock.Import in
/-- `import_block_with_spec` (below), also exporting that the Rust post-state keeps `StateInvR`
    (from `after_guarantees_spec`), for chaining blocks. -/
theorem import_block_with_spec_inv_tr {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hAC : AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with hB kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄ :=
  Assembly.import_block_with_spec_run_tr hB kI einst vinst rinst invI memI hHB rp ring inv c chain ancestors
    hanc root xh s b hfit hroot hxh hsort hs (knownFits_of_inv s hI hs hP h64) (stateCap_of_inv s hI hs h64) hE hR hV hu Rm hinv hok hK h64 hP hall
    (fun _ _ _ h => Spec.BlockImportAssembly.safroleStage_active_lt h hI.lengths hP.validators)
    (belt_lt_of_inv s hI h64) (accFits_of hI hBA) (accGas_of hBA) (readyBound_of_inv hI)
    (reportsBound_of_inv hI) (prepFits_of_inv hI hP) (alwaysAcc_lt_of_inv hI)
    (allRes_of_block hBA hAC) (preimageCap_of hBA hAC h64) hI.stats
    (fun _ h => (Spec.BlockImportAssembly.throughGuarantees_avail h hI.rho).1)
    (fun _ h => Spec.BlockImportAssembly.throughGuarantees_go h) hxfit

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Bridge.JamCollections Refines.JamBlock.Import in
/-- `import_block_with_spec_inv_tr` without the trace conjunct (the original statement). -/
theorem import_block_with_spec_inv {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hAC : AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with hB kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ⦄ :=
  WP.spec_mono (import_block_with_spec_inv_tr hB kI einst vinst rinst invI memI hHB rp ring inv c chain ancestors hanc root xh s b hfit hroot hxh hsort hs hE hR hV hu Rm hinv hok hK h64 hP hall hI hBA hAC hxfit) (fun _ h => ⟨h.1, fun st hst => (h.2 st hst).1⟩)

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Bridge.JamCollections Refines.JamBlock.Import in
/-- **Block import, from the chain invariant** (parametric crypto). `import_block_with_spec_run` with its
    run-level hypotheses discharged from `StateInv` (ω, ξ, ρ, χ_Z, β_B, balances, deposits),
    `ParamsOK`, the per-block `BlockAccOK` and the undischarged `AcctCap` row; the guarantees facts `hgo`
    (and with them π′_C's fit, from |𝐑| ≤ C by `throughGuarantees_avail`) come from the guarantees stage's success (`Spec.BlockImportAssembly.throughGuarantees_go`). -/
theorem import_block_with_spec {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hAC : AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with hB kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ⦄ :=
  WP.spec_mono (import_block_with_spec_inv hB kI einst vinst rinst invI memI hHB rp ring inv c chain ancestors hanc root xh s b hfit hroot hxh hsort hs hE hR hV hu Rm hinv hok hK h64 hP hall hI hBA hAC hxfit) (fun _ h => h.1)

end Refines.JamBlock.Discharge
