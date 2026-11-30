import Refines.JamBlock.Assembly
import Spec.StateInv.Def

/-! # Discharging `import_block_with_spec_run`'s run-level hypotheses from the chain invariant

Each lemma derives one run-level hypothesis of `Refines.JamBlock.Assembly.import_block_with_spec_run`
from jam-lean's `Spec.StateInv.StateInv` and `ParamsOK`:
* `readyBound_of_inv` (ω, S4), `reportsBound_of_inv` (**R**, from S1 through disputes and assurances),
  `alwaysAcc_lt_of_inv` (R-c);
* `prepFits_of_inv` (ξ from S4b, ω from S4, **R** and its dependency counts from S1), which also takes
  $\mathsf{J} < 2^{32}$. -/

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
    (hI : StateInv P σ) (hP : ParamsOK P) (hJ : P.maxReportDeps < 2 ^ 32) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Assembly.PrepFits (accPreOf σ p) p.avail := by
  intro p hp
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

/-! ## The per-block accumulation conditions and the trusted footprint row -/

open Spec.Acc Refines.JamAccumulate.Seq Refines.JamAccumulate.SeqCap Aeneas.Std in
/-- **`BlockAccOK`**: per-block conditions on the block's accumulation, from σ over the prefix's **R**
    (none is implied by the chain invariant or the block limits):
    1. `AccGasBound`: the block's accumulation gas is below $2^{32}$;
    2. `BlockRoom`: every round's balance growth leaves the total below $2^{64}$;
    3. `AllJ`: at every round, each needed service's inputs encoding fits a `usize` (`OneOKJ`) and the
       merged accounts' dictionaries have room for the round's provisions (`PreimageCap`, option B);
    4. the final accounts' dictionaries have room for the block's preimages ($+256$, `PreimageCap`) and
       fewer than `usize::MAX` entries. -/
def BlockAccOK (P : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) : Prop :=
  ∀ p, throughGuarantees P c chain σ B = .ok p →
    let A := accPreOf σ p
    let slot := B.header.slot
    Refines.JamAccumulate.Stf.AccGasBound P A slot p.avail ∧ BlockRoom P A slot p.avail ∧
    AllJ P A.entropy slot (accPrep P A slot p.avail).2.2 (accPrep P A slot p.avail).2.1 []
      (accPrep P A slot p.avail).1 A.pstate A.pstate.alwaysAcc ∧
    ∀ res, JAM.accumulate P A slot p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Usize.max ∧ a.preimages.size + 256 ≤ Usize.max

open Spec.Acc in
/-- **`AcctCap`** (the trusted row (A′)): `FootprintInv` (each account's dictionary has at most `items`
    entries) at every round's starting state of the block's accumulation. -/
def AcctCap (P : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) : Prop :=
  ∀ p, throughGuarantees P c chain σ B = .ok p →
    let A := accPreOf σ p
    let slot := B.header.slot
    AllRounds P A.entropy slot (fun e => FootprintInv e.accounts) (accPrep P A slot p.avail).2.2
      (accPrep P A slot p.avail).2.1 [] (accPrep P A slot p.avail).1 A.pstate A.pstate.alwaysAcc

section
variable {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}

theorem accFits_of (hI : StateInv P σ) (hB : BlockAccOK P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      Spec.Acc.AccFits P (accPreOf σ p) B.header.slot p.avail :=
  fun p hp => Spec.Acc.accFits_of_total P _ _ _ (hB p hp).2.1 hI.balance

theorem accGas_of (hB : BlockAccOK P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      Refines.JamAccumulate.Stf.AccGasBound P (accPreOf σ p) B.header.slot p.avail :=
  fun p hp => (hB p hp).1

theorem allRes_of_block (hI : StateInv P σ) (hB : BlockAccOK P c chain σ B) (hA : AcctCap P c chain σ B) :
    ∀ p, throughGuarantees P c chain σ B = .ok p →
      let A := accPreOf σ p; let slot := B.header.slot
      Refines.JamAccumulate.SeqCap.AllRes P A.entropy slot (Spec.Acc.accPrep P A slot p.avail).2.2
        (Spec.Acc.accPrep P A slot p.avail).2.1 [] (Spec.Acc.accPrep P A slot p.avail).1
        A.pstate A.pstate.alwaysAcc := by
  intro p hp
  have hfits := accFits_of hI hB p hp
  unfold Spec.Acc.AccFits at hfits
  exact allRes_of P _ _ _ _ _ _ _ _ (hB p hp).2.2.1
    (Refines.JamAccumulate.Seq.entriesFit_allRounds P _ _ _ _ _ _ _ _ hI.deposit (hA p hp) hfits)

theorem preimageCap_of (hB : BlockAccOK P c chain σ B) :
    ∀ p res, throughGuarantees P c chain σ B = .ok p →
      JAM.accumulate P (accPreOf σ p) B.header.slot p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Aeneas.Std.Usize.max ∧ a.preimages.size + 256 ≤ Aeneas.Std.Usize.max :=
  fun p res hp hr => (hB p hp).2.2.2 res hr

end

/-! ## `import_block_with_spec` -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Bridge.JamCollections Refines.JamBlock.Import in
/-- **Block import, from the chain invariant** (parametric crypto). `import_block_with_spec_run` with its
    run-level hypotheses discharged from `StateInv` (ω, ξ, ρ, χ_Z, β_B, balances, deposits),
    `ParamsOK`, J < 2^32, the per-block `BlockAccOK` and the trusted `AcctCap` row. -/
theorem import_block_with_spec {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H) (hS : jam_shuffle.Hasher H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s) (hk : KnownFits s) (hcap : Bridge.StateCap s.disputes)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (hHS : HashRefines hS.hash256) (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hJ : (Work.paramsOf rp).maxReportDeps < 2 ^ 32)
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    (hAC : AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b))
    -- still to be discharged (pending pieces)
    (hκ : ∀ d saf', Spec.BlockImport.disputesStage (Work.paramsOf rp) c (stateOf s) (blockOf b) = .ok d →
      Spec.BlockImport.safroleStage (Work.paramsOf rp) c (stateOf s) (blockOf b) d = .ok saf' →
      saf'.active.length < 2 ^ 32)
    (hSB : Spec.BlockStats.StatsBound (Work.paramsOf rp) (stateOf s))
    (hCR : ∀ p, throughGuarantees (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      ∀ r ∈ JAM.coreStats (Work.paramsOf rp) ((blockOf b).extrinsic.guarantees.map (·.report)) p.avail
        ((blockOf b).extrinsic.assurances.map (·.bitfield)), CFits r)
    (hSvR : ∀ p res, throughGuarantees (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      JAM.accumulate (Work.paramsOf rp) (accPreOf (stateOf s) p) (blockOf b).header.slot
        p.avail = .ok res →
      ∀ (sv : Nat) r, (JAM.serviceStats ((blockOf b).extrinsic.guarantees.map (·.report))
        ((blockOf b).extrinsic.preimages.map fun p => (p.requester, p.blob.toList)) res.stats)[sv]? = some r →
        SFits r) :
    import.import_block_with hB hS kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ⦄ :=
  Assembly.import_block_with_spec_run hB hS kI einst vinst rinst invI memI hHB rp ring inv c chain ancestors
    hanc root xh s b hfit hroot hxh hsort hs hk hcap hE hR hV hu hHS Rm hinv hok hK h64 hP hall hκ
    (belt_lt_of_inv s hI h64) (accFits_of hI hBA) (accGas_of hBA) (readyBound_of_inv hI)
    (reportsBound_of_inv hI) (prepFits_of_inv hI hP hJ) (alwaysAcc_lt_of_inv hI)
    (allRes_of_block hI hBA hAC) (preimageCap_of hBA) hSB hCR hSvR

end Refines.JamBlock.Discharge
