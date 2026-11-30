import JAM.BlockImport

/-! # Characterisation of jam-lean's block import (`JAM.importBlockWith`)

`importBlockWith` split at the guarantees transition: `throughGuarantees` runs the header checks,
disputes, Safrole and the seal, assurances and guarantees, and returns their outputs;
`afterGuarantees` runs accumulation, recent history, preimages, authorizations and statistics and
assembles σ′. `importBlockWith_eq` proves the composition is jam-lean's definition. The
refinement proofs in `Refines/JamBlock/` use jam-lean's block import only through this file. -/

namespace Spec.BlockImport

open JAM

/-- The outputs of block import up to and including the guarantees transition. -/
structure Pre where
  recentDagger : List RecentBlock
  dOut : DisputesOutput
  saf' : SafroleState
  avail : List WorkReport
  rhoDD : AvailAssignments
  gOut : ReportsOutput

/-- Block import up to and including the guarantees transition. -/
def throughGuarantees (params : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) :
    Except BlockError Pre := do
  let H := B.header
  let X := B.extrinsic
  let xh := X.hash
  let hdr (ok : Bool) (msg : String) : Except BlockError Unit :=
    if ok then pure () else throw (.header msg)
  match chain.ancestors.getLast? with
  | some p => hdr (H.parent.toList == p.hash) "H_P is not the parent header's hash"
  | none => pure ()
  hdr (H.priorStateRoot.toList == σ.root) "H_R ≠ M_σ(σ)"
  hdr (H.extrinsicHash.toList == xh) "H_X does not commit to the extrinsic"
  let slot := H.slot
  let recentDagger := Recent.withParentRoot σ.recent.history H.priorStateRoot.toList
  let dIn : DisputesInput :=
    { slot := σ.tau, activeEd := σ.active.map ValidatorKey.ed,
      previousEd := σ.prev.map ValidatorKey.ed }
  let dOut ← (disputesTransition params c dIn σ.disputes σ.avail X.disputes).mapError .disputes
  let psi' := dOut.state
  hdr (H.offendersMark.map (·.toList) == dOut.offendersMark) "H_O is not the offenders marker"
  let sIn : SafroleInput :=
    { slot, entropy := c.bsOut H.vrfSig.toList, tickets := X.tickets,
      offenders := psi'.offenders.toList }
  let (saf', sOut) ← (safrole params c σ.safrole sIn).mapError .safrole
  hdr (match H.epochMark, sOut.epochMark with
       | none, none => true
       | some a, some b => a.entropy == b.entropy && a.ticketsEntropy == b.ticketsEntropy &&
           a.validators.map (fun (x, y) => (x.toList, y.toList)) ==
             b.validators.map (fun (x, y) => (x.toList, y.toList))
       | _, _ => false) "H_E is not the epoch marker"
  hdr (match H.winnersMark, sOut.ticketsMark with
       | none, none => true
       | some a, some b => a.map (fun t => (t.id.toList, t.attempt)) ==
           b.map (fun t => (t.id.toList, t.attempt))
       | _, _ => false) "H_W is not the winning-tickets marker"
  hdr (H.authorIndex < saf'.active.length) "H_I is not an index of κ'"
  let author := (saf'.active.getD H.authorIndex ValidatorKey.null).bs
  hdr (sealValid params c saf'.sealKeys (saf'.eta.getD 3 []) author H)
    "the seal or the entropy source is invalid"
  let aIn : AssurancesInput :=
    { slot, parent := H.parent, activeEd := σ.active.map ValidatorKey.ed,
      postActiveCount := saf'.active.length }
  let (avail, rhoDD) ← (assurances params c aIn dOut.assignments X.assurances).mapError .assurances
  let anc := chain.ancestors ++ [H]
  let rIn : ReportsInput :=
    { slot, activeEd := saf'.active.map ValidatorKey.ed, previousEd := saf'.prev.map ValidatorKey.ed,
      entropy2 := ⟨(saf'.eta.getD 2 []).toArray⟩, entropy3 := ⟨(saf'.eta.getD 3 []).toArray⟩,
      offenders := psi'.offenders, recent := recentDagger, authPools := σ.authPools,
      known := knownPackages σ.recent.history σ.accumulated (σ.ready.flatten.map (·.1)) σ.avail,
      lookupAnchorKnown := lookupAnchorKnown anc }
  let gOut ← (guarantees params c rIn σ.accounts rhoDD X.guarantees).mapError .reports
  return { recentDagger, dOut, saf', avail, rhoDD, gOut }

/-- Block import after the guarantees transition: accumulation, history, preimages,
    authorizations, statistics, and σ′. -/
def afterGuarantees (params : Params) (σ : State) (B : Block) (pre : Pre) :
    Except BlockError (State × ImportTrace) := do
  let H := B.header
  let X := B.extrinsic
  let slot := H.slot
  let saf' := pre.saf'
  let avail := pre.avail
  let psi' := pre.dOut.state
  let accPre : AccState :=
    { slot := σ.tau, entropy := saf'.eta.getD 0 [], ready := σ.ready,
      accumulated := σ.accumulated, pstate := σ.partialState }
  let acc ← (accumulate params accPre slot avail).mapError .accumulation
  let ps := acc.state.pstate
  let accRoot := accOutRoot acc.outputs
  let recent' := recentHistoryOf params pre.recentDagger σ.recent.belt
    { headerHash := H.hash, parentStateRoot := H.priorStateRoot.toList, accRoot, slot,
      reported := X.guarantees.map fun g =>
        (g.report.spec.packageHash.toList, g.report.spec.segmentRoot.toList) }
  let xp := X.preimages.map fun p => (p.requester, p.blob.toList)
  let accounts' ← (preimages σ.accounts ps.accounts xp slot).mapError .preimages
  let authPools' := authorizations params σ.authPools ps.authQueue slot
    (X.guarantees.map fun g => (g.report.core, g.report.authorizerHash.toList))
  let incoming := X.guarantees.map (·.report)
  let (valStats', valStatsLast') := validatorStats params σ.valStats σ.valStatsLast
    { priorSlot := σ.tau, slot, author := H.authorIndex, ticketCount := X.tickets.length,
      preimages := xp, assurers := X.assurances.map (·.assurer),
      activeEd := saf'.active.map ValidatorKey.ed, reporters := pre.gOut.reporters }
  let σ' : State :=
    { authPools := authPools', authQueue := ps.authQueue, recent := recent',
      lastAccOut := acc.outputs, pending := saf'.pending, ringRoot := saf'.ringRoot,
      sealKeys := saf'.sealKeys, accumulator := saf'.accumulator, accounts := accounts',
      eta := saf'.eta, staging := ps.staging, active := saf'.active, prev := saf'.prev,
      avail := pre.gOut.assignments, tau := slot, manager := ps.manager, assigners := ps.assigners,
      delegator := ps.delegator, registrar := ps.registrar, alwaysAcc := ps.alwaysAcc,
      disputes := psi', valStats := valStats', valStatsLast := valStatsLast',
      coreStats := coreStats params incoming avail (X.assurances.map (·.bitfield)),
      serviceStats := serviceStats incoming xp acc.stats,
      ready := acc.state.ready, accumulated := acc.state.accumulated }
  return (σ', { available := avail, accRoot })

/-- **Block import is the guarantees prefix followed by the rest.** -/
theorem importBlockWith_eq (params : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block) :
    importBlockWith params c chain σ B =
      (throughGuarantees params c chain σ B).bind (afterGuarantees params σ B) := by
  unfold importBlockWith throughGuarantees afterGuarantees
  show _ = _ >>= _
  cases chain.ancestors.getLast? <;> simp only [bind_assoc, pure_bind] <;> rfl

/-- `knownPackages` (§11.4.1): the set of every package hash in the recent history, the accumulated
    history, the ready queue and ρ, read from their concatenation. -/
theorem knownPackages_eq (recent : List RecentBlock) (accumulated : List OctetSet)
    (ready : List WorkReport) (ρ : AvailAssignments) :
    knownPackages recent accumulated ready ρ =
      Std.ExtTreeSet.ofList (recent.flatMap (·.reported.keys) ++ accumulated.flatMap (·.toList) ++
        ready.map (·.spec.packageHash.toList) ++
        ρ.filterMap (·.map (·.guarantee.report.spec.packageHash.toList))) := rfl

/-- `lookupAnchorKnown` (GP v0.8.1 eq. 11.38): some retained header `h` has the anchor's slot and
    hash, and some retained header `h'` has `h` as parent and the anchor's posterior state root. -/
theorem lookupAnchorKnown_eq (anc : List Header) (x : RefineContext) :
    lookupAnchorKnown anc x =
      anc.any fun h =>
        h.slot == x.lookupAnchorSlot && h.hash == x.lookupAnchorHash.toList &&
          anc.any fun h' => h'.parent.toList == h.hash &&
            h'.priorStateRoot == x.lookupAnchorStateRoot := rfl

/-! ## The prefix in stages

`throughGuarantees` as six stages, each a definition of its own, so that the Rust prefix can be proved
stage by stage (`throughGuarantees_stages`). -/

/-- A header condition as a step: fail with jam-lean's message unless it holds. -/
def hdr (ok : Bool) (msg : String) : Except BlockError Unit :=
  if ok then pure () else throw (.header msg)

/-- Stage 1: $\mathbf{H}_P$, $\mathbf{H}_R$, $\mathbf{H}_X$. -/
def headerStage (chain : Chain) (σ : State) (B : Block) : Except BlockError Unit := do
  match chain.ancestors.getLast? with
  | some p => hdr (B.header.parent.toList == p.hash) "H_P is not the parent header's hash"
  | none => pure ()
  hdr (B.header.priorStateRoot.toList == σ.root) "H_R ≠ M_σ(σ)"
  hdr (B.header.extrinsicHash.toList == B.extrinsic.hash) "H_X does not commit to the extrinsic"

/-- Stage 2: disputes, then $\mathbf{H}_O$. -/
def disputesStage (params : Params) (c : Crypto) (σ : State) (B : Block) :
    Except BlockError DisputesOutput := do
  let dIn : DisputesInput :=
    { slot := σ.tau, activeEd := σ.active.map ValidatorKey.ed,
      previousEd := σ.prev.map ValidatorKey.ed }
  let dOut ← (disputesTransition params c dIn σ.disputes σ.avail B.extrinsic.disputes).mapError .disputes
  hdr (B.header.offendersMark.map (·.toList) == dOut.offendersMark) "H_O is not the offenders marker"
  return dOut

/-- Stage 3: Safrole, then $\mathbf{H}_E$ and $\mathbf{H}_W$. -/
def safroleStage (params : Params) (c : Crypto) (σ : State) (B : Block) (dOut : DisputesOutput) :
    Except BlockError SafroleState := do
  let H := B.header
  let sIn : SafroleInput :=
    { slot := H.slot, entropy := c.bsOut H.vrfSig.toList, tickets := B.extrinsic.tickets,
      offenders := dOut.state.offenders.toList }
  let (saf', sOut) ← (safrole params c σ.safrole sIn).mapError .safrole
  hdr (match H.epochMark, sOut.epochMark with
       | none, none => true
       | some a, some b => a.entropy == b.entropy && a.ticketsEntropy == b.ticketsEntropy &&
           a.validators.map (fun (x, y) => (x.toList, y.toList)) ==
             b.validators.map (fun (x, y) => (x.toList, y.toList))
       | _, _ => false) "H_E is not the epoch marker"
  hdr (match H.winnersMark, sOut.ticketsMark with
       | none, none => true
       | some a, some b => a.map (fun t => (t.id.toList, t.attempt)) ==
           b.map (fun t => (t.id.toList, t.attempt))
       | _, _ => false) "H_W is not the winning-tickets marker"
  return saf'

/-- Stage 4: $\mathbf{H}_I$ and the seal. -/
def sealStage (params : Params) (c : Crypto) (B : Block) (saf' : SafroleState) :
    Except BlockError Unit := do
  hdr (B.header.authorIndex < saf'.active.length) "H_I is not an index of κ'"
  let author := (saf'.active.getD B.header.authorIndex ValidatorKey.null).bs
  hdr (sealValid params c saf'.sealKeys (saf'.eta.getD 3 []) author B.header)
    "the seal or the entropy source is invalid"

/-- Stage 5: assurances. -/
def assurancesStage (params : Params) (c : Crypto) (σ : State) (B : Block) (dOut : DisputesOutput)
    (saf' : SafroleState) : Except BlockError (List WorkReport × AvailAssignments) :=
  let aIn : AssurancesInput :=
    { slot := B.header.slot, parent := B.header.parent, activeEd := σ.active.map ValidatorKey.ed,
      postActiveCount := saf'.active.length }
  (assurances params c aIn dOut.assignments B.extrinsic.assurances).mapError .assurances

/-- Stage 6: guarantees. -/
def guaranteesStage (params : Params) (c : Crypto) (chain : Chain) (σ : State) (B : Block)
    (dOut : DisputesOutput) (saf' : SafroleState) (rhoDD : AvailAssignments) :
    Except BlockError ReportsOutput :=
  let rIn : ReportsInput :=
    { slot := B.header.slot, activeEd := saf'.active.map ValidatorKey.ed,
      previousEd := saf'.prev.map ValidatorKey.ed,
      entropy2 := ⟨(saf'.eta.getD 2 []).toArray⟩, entropy3 := ⟨(saf'.eta.getD 3 []).toArray⟩,
      offenders := dOut.state.offenders,
      recent := Recent.withParentRoot σ.recent.history B.header.priorStateRoot.toList,
      authPools := σ.authPools,
      known := knownPackages σ.recent.history σ.accumulated (σ.ready.flatten.map (·.1)) σ.avail,
      lookupAnchorKnown := lookupAnchorKnown (chain.ancestors ++ [B.header]) }
  (guarantees params c rIn σ.accounts rhoDD B.extrinsic.guarantees).mapError .reports

/-- **The prefix is its six stages in sequence.** -/
theorem throughGuarantees_stages (params : Params) (c : Crypto) (chain : Chain) (σ : State)
    (B : Block) :
    throughGuarantees params c chain σ B = (do
      headerStage chain σ B
      let dOut ← disputesStage params c σ B
      let saf' ← safroleStage params c σ B dOut
      sealStage params c B saf'
      let (avail, rhoDD) ← assurancesStage params c σ B dOut saf'
      let gOut ← guaranteesStage params c chain σ B dOut saf' rhoDD
      return { recentDagger := Recent.withParentRoot σ.recent.history
                 B.header.priorStateRoot.toList,
               dOut, saf', avail, rhoDD, gOut }) := by
  unfold throughGuarantees headerStage disputesStage safroleStage sealStage assurancesStage
    guaranteesStage hdr
  cases chain.ancestors.getLast? <;> simp only [bind_assoc, pure_bind]

end Spec.BlockImport
