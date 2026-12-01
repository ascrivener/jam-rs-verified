import JAM.Reports
import Mathlib.Tactic.SplitIfs

/-! # Characterisation of jam-lean's guarantees transition (`JAM.guarantees`)

The only facts about `JAM/Reports.lean` that `lean/Refines/JamReports*.lean` use. -/

namespace Spec.Reports

open JAM

/-- $L(d_l)$: the size of an ok result's octets, 0 for an error. -/
theorem resultSize_ok (b : Blob) : JAM.resultSize (.ok b) = b.size := rfl
theorem resultSize_err (e : WorkError) : JAM.resultSize (.err e) = 0 := rfl

/-- The digests of a report checked in turn: each service present in δ with $d_g \ge$ its minimum
    accumulation gas. -/
def checkServices (δ : Accounts) : List WorkDigest → Except ReportsError Unit
  | [] => .ok ()
  | d :: ds =>
    match δ.get? d.service with
    | none => .error .badServiceId
    | some a => if d.gasLimit ≥ a.minAccGas then checkServices δ ds else .error .serviceItemGasTooLow

/-- A loop that throws `e` at the first element failing `P`. -/
theorem forIn_unless {α ε : Type} (l : List α) (P : α → Bool) (e : ε) :
    (forIn (m := Except ε) l PUnit.unit (fun a _ => do
      unless P a do throw e
      pure (ForInStep.yield PUnit.unit))) = (if l.all P then .ok PUnit.unit else .error e) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : P x
    · simp only [h, List.all_cons, Bool.true_and]; exact ih
    · simp [h]; rfl

/-- `checkReportShape`, restated as a chain of conditions. -/
theorem checkReportShape_eq (params : Params) (r : WorkReport) : checkReportShape params r =
    if ¬ (1 ≤ r.digests.length ∧ r.digests.length ≤ params.maxPackageItems) then .error .missingWorkResults
    else if ¬ (r.segmentRootLookup.size + r.context.prerequisites.size ≤ params.maxReportDeps) then
      .error .tooManyDependencies
    else if ¬ (r.authTrace.size + (r.digests.map (resultSize ·.result)).sum ≤ params.maxReportVarSize) then
      .error .workReportTooBig
    else .ok () := by
  unfold checkReportShape
  by_cases h1 : 1 ≤ r.digests.length ∧ r.digests.length ≤ params.maxPackageItems <;>
  by_cases h2 : r.segmentRootLookup.size + r.context.prerequisites.size ≤ params.maxReportDeps <;>
  by_cases h3 : r.authTrace.size + (r.digests.map (resultSize ·.result)).sum ≤ params.maxReportVarSize <;>
  simp [h1, h2, h3] <;> rfl

/-- `orderedUniqByNat`: the keys of consecutive elements strictly increase. -/
theorem orderedUniqByNat_iff {α : Type} (key : α → Nat) (l : List α) :
    orderedUniqByNat key l = true ↔ ∀ k (h : k + 1 < l.length), key l[k] < key l[k + 1] := by
  induction l with
  | nil => simp [orderedUniqByNat]
  | cons a l ih =>
    cases l with
    | nil => simp [orderedUniqByNat]
    | cons b rest =>
      simp only [orderedUniqByNat, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        cases k with
        | zero => simpa using h1
        | succ k =>
          have := h2 k (by simp at hk ⊢; omega)
          simp only [List.getElem_cons_succ] at this ⊢; exact this
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
        have := h (k + 1) (by simp at hk ⊢; omega)
        simp only [List.getElem_cons_succ] at this ⊢; exact this

/-- `orderedUniqByNat`: the keys strictly increase along the whole list. -/
theorem orderedUniqByNat_pairwise {α : Type} (key : α → Nat) (l : List α)
    (h : orderedUniqByNat key l = true) : (l.map key).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b rest =>
      simp only [orderedUniqByNat, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih' := ih h.2
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map] at ih' ⊢
      refine ⟨?_, ih'⟩
      rintro x (rfl | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact Nat.lt_trans h.1 (ih'.1 _ ⟨y, hy, rfl⟩)

theorem Xguarantee_eq : Xguarantee = [106, 97, 109, 95, 103, 117, 97, 114, 97, 110, 116, 101, 101] := by
  decide +kernel

/-- $\nullvalkey$'s Ed25519 part: [2, 0, …]. -/
theorem nullEdKey_eq : nullEdKey = 2 :: List.replicate 31 0 := rfl

theorem blacklist_eq (offenders : OctetSet) (k : List EdKey) :
    blacklist offenders k = k.map fun e => if offenders.contains e then nullEdKey else e := rfl

theorem rotate_eq (c : List Nat) (n : Nat) : rotate c n = c.map fun x => (x + n) % (c.length / 3) := rfl

theorem permute_eq (params : Params) (v : Nat) (e : Hash) (t : Nat) :
    permute params v e t = rotate (Shuffle.shuffleHash ((List.range v).map (· / 3)) e)
      ((t % params.epochLen) / params.rotationPeriod) := rfl

theorem assignments_eq (params : Params) (i : ReportsInput) :
    assignments params i = Assignments.mk (permute params i.activeEd.length i.entropy2 i.slot)
      (blacklist i.offenders i.activeEd) := rfl

theorem priorAssignments_eq (params : Params) (i : ReportsInput) :
    priorAssignments params i =
      if (i.slot - params.rotationPeriod) / params.epochLen = i.slot / params.epochLen then
        Assignments.mk (permute params i.activeEd.length i.entropy2 (i.slot - params.rotationPeriod))
          (blacklist i.offenders i.activeEd)
      else
        Assignments.mk (permute params i.previousEd.length i.entropy3 (i.slot - params.rotationPeriod))
          (blacklist i.offenders i.previousEd) := by
  unfold priorAssignments
  dsimp only
  split <;> rfl

theorem segmentfootprint_eq : Constants.Csegmentfootprint = 4488 := rfl
theorem maxbundlesize_eq : Constants.Cmaxbundlesize = 13904950 := rfl

/-- `checkReportLoad`, restated as a chain of conditions in the paper's order. -/
theorem checkReportLoad_eq (params : Params) (r : WorkReport) : checkReportLoad params r =
    let sum (f : WorkDigest → Nat) := (r.digests.map f).sum
    if ¬ sum (·.gasUsed) ≤ params.packageRefGas then .error .refineLoadTooHigh
    else if ¬ sum (·.importCount) ≤ params.maxPackageImports then .error .refineLoadTooHigh
    else if ¬ r.spec.segmentCount = sum (·.exportCount) then .error .badExportsCount
    else if ¬ sum (·.exportCount) ≤ params.maxPackageExports then .error .refineLoadTooHigh
    else if ¬ sum (·.extrinsicCount) ≤ params.maxPackageXts then .error .refineLoadTooHigh
    else if ¬ sum (fun d => d.extrinsicSize + d.importCount * Constants.Csegmentfootprint) ≤
        params.maxInputSize then .error .refineLoadTooHigh
    else if ¬ r.spec.bundleLength ≤ Constants.Cmaxbundlesize then .error .bundleTooBig
    else if ¬ r.authGasUsed ≤ params.packageAuthGas then .error .authGasTooHigh
    else .ok () := by
  unfold checkReportLoad
  dsimp only
  by_cases h1 : (r.digests.map (·.gasUsed)).sum ≤ params.packageRefGas
  · simp only [h1, ↓reduceIte, not_true_eq_false]
    by_cases h2 : (r.digests.map (·.importCount)).sum ≤ params.maxPackageImports
    · simp only [h2, ↓reduceIte, not_true_eq_false]
      by_cases h3 : r.spec.segmentCount = (r.digests.map (·.exportCount)).sum
      · simp only [h3, ↓reduceIte, not_true_eq_false]
        by_cases h4 : (r.digests.map (·.exportCount)).sum ≤ params.maxPackageExports
        · simp only [h4, ↓reduceIte, not_true_eq_false]
          by_cases h5 : (r.digests.map (·.extrinsicCount)).sum ≤ params.maxPackageXts
          · simp only [h5, ↓reduceIte, not_true_eq_false]
            by_cases h6 : (r.digests.map (fun d => d.extrinsicSize + d.importCount * Constants.Csegmentfootprint)).sum ≤ params.maxInputSize
            · simp only [h6, ↓reduceIte, not_true_eq_false]
              by_cases h7 : r.spec.bundleLength ≤ Constants.Cmaxbundlesize
              · simp only [h7, ↓reduceIte, not_true_eq_false]
                by_cases h8 : r.authGasUsed ≤ params.packageAuthGas
                · simp only [h8, ↓reduceIte, not_true_eq_false]
                  rfl
                · simp only [h8, ↓reduceIte, not_false_eq_true]; rfl
              · simp only [h7, ↓reduceIte, not_false_eq_true]; rfl
            · simp only [h6, ↓reduceIte, not_false_eq_true]; rfl
          · simp only [h5, ↓reduceIte, not_false_eq_true]; rfl
        · simp only [h4, ↓reduceIte, not_false_eq_true]; rfl
      · simp only [h3, ↓reduceIte, not_false_eq_true]; rfl
    · simp only [h2, ↓reduceIte, not_false_eq_true]; rfl
  · simp only [h1, ↓reduceIte, not_false_eq_true]; rfl

/-- `checkAnchor`, restated as a chain of conditions over the recent blocks with the anchor's hash. -/
theorem checkAnchor_eq (recent : List RecentBlock) (x : RefineContext) : checkAnchor recent x =
    let ys := recent.filter (·.headerHash == x.anchorHash.toList)
    if ys.isEmpty then .error .anchorNotRecent
    else if ¬ ys.any (·.stateRoot == x.anchorStateRoot.toList) then .error .badStateRoot
    else if ¬ ys.any (·.accRoot == x.anchorAccOutLog.toList) then .error .badBeefyMmrRoot
    else if ¬ ys.any (fun y => y.stateRoot == x.anchorStateRoot.toList &&
        y.accRoot == x.anchorAccOutLog.toList && y.slot == x.anchorSlot) then .error .badAnchorSlot
    else .ok () := by
  unfold checkAnchor
  dsimp only
  generalize recent.filter (·.headerHash == x.anchorHash.toList) = ys
  by_cases h1 : ys.isEmpty = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ys.any (·.stateRoot == x.anchorStateRoot.toList) = true
    · simp only [h2, not_true_eq_false, ↓reduceIte]
      by_cases h3 : ys.any (·.accRoot == x.anchorAccOutLog.toList) = true
      · simp only [h3, not_true_eq_false, ↓reduceIte]
        by_cases h4 : ys.any (fun y => y.stateRoot == x.anchorStateRoot.toList &&
            y.accRoot == x.anchorAccOutLog.toList && y.slot == x.anchorSlot) = true
        · simp only [h4, not_true_eq_false, ↓reduceIte]; rfl
        · simp only [h4, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]; rfl
      · simp only [h3, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]; rfl
    · simp only [h2, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]; rfl

/-- The signers' check for one credential entry $(v, s)$ (the `mapM` body of `checkGuarantee`):
    `m` is the assignment in force and `h` = $\mathcal{H}(r)$. -/
def credCheck (crypto : Crypto) (i : ReportsInput) (m : Assignments) (r : WorkReport) (h : List UInt8)
    (vs : Nat × Blob) : Except ReportsError EdKey := do
  unless vs.1 < m.keys.length do throw .badValidatorIndex
  unless m.cores.getD vs.1 0 = r.core do throw .wrongAssignment
  unless r.core < i.activeEd.length / 3 do throw .badCoreIndex
  let k := m.keys.getD vs.1 []
  if k == nullEdKey then throw .bannedValidator
  unless crypto.edVerify k (Xguarantee ++ h) vs.2.toList do throw .badSignature
  return k

/-- `credCheck`, as a chain of conditions. -/
theorem credCheck_eq (crypto : Crypto) (i : ReportsInput) (m : Assignments) (r : WorkReport)
    (h : List UInt8) (vs : Nat × Blob) : credCheck crypto i m r h vs =
    if ¬ vs.1 < m.keys.length then .error .badValidatorIndex
    else if ¬ m.cores.getD vs.1 0 = r.core then .error .wrongAssignment
    else if ¬ r.core < i.activeEd.length / 3 then .error .badCoreIndex
    else if (m.keys.getD vs.1 [] == nullEdKey) = true then .error .bannedValidator
    else if ¬ crypto.edVerify (m.keys.getD vs.1 []) (Xguarantee ++ h) vs.2.toList = true then
      .error .badSignature
    else .ok (m.keys.getD vs.1 []) := by
  unfold credCheck
  by_cases h1 : vs.1 < m.keys.length <;> simp only [h1, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    try rfl
  by_cases h2 : m.cores.getD vs.1 0 = r.core <;> simp only [h2, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> try rfl
  by_cases h3 : r.core < i.activeEd.length / 3 <;> simp only [h3, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> try rfl
  by_cases h4 : (m.keys.getD vs.1 [] == nullEdKey) = true <;> simp only [h4, ↓reduceIte] <;> try rfl
  by_cases h5 : crypto.edVerify (m.keys.getD vs.1 []) (Xguarantee ++ h) vs.2.toList = true <;>
    simp only [h5, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> rfl

/-- `checkGuarantee`, restated: the conditions on the guarantee, then the credential entries in
    turn under $\mathbf{M}$ or $\mathbf{M}^\ast$. -/
theorem checkGuarantee_eq (params : Params) (crypto : Crypto) (i : ReportsInput) (g : Guarantee) :
    checkGuarantee params crypto i g =
    if ¬ g.report.core < params.coreCount then .error .badCoreIndex
    else if ¬ (2 ≤ g.credential.length ∧ g.credential.length ≤ 3) then .error .insufficientGuarantees
    else if ¬ orderedUniqByNat (·.1) g.credential then .error .notSortedOrUniqueGuarantors
    else if g.slot > i.slot then .error .futureReportSlot
    else if ¬ params.rotationPeriod * (i.slot / params.rotationPeriod - 1) ≤ g.slot then
      .error .reportEpochBeforeLast
    else g.credential.mapM (credCheck crypto i
      (if i.slot / params.rotationPeriod = g.slot / params.rotationPeriod
        then assignments params i else priorAssignments params i) g.report
      (Blake2b.hash256 ⟨g.report.encode.toArray⟩).toList) := by
  unfold checkGuarantee
  by_cases h1 : g.report.core < params.coreCount <;> simp only [h1, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> try rfl
  by_cases h2 : 2 ≤ g.credential.length ∧ g.credential.length ≤ 3 <;> simp only [h2, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> try rfl
  by_cases h3 : orderedUniqByNat (·.1) g.credential = true <;> simp only [h3, not_true_eq_false,
    Bool.not_eq_true, ↓reduceIte] <;> try rfl
  by_cases h4 : g.slot > i.slot <;> simp only [h4, ↓reduceIte] <;> try rfl
  by_cases h5 : params.rotationPeriod * (i.slot / params.rotationPeriod - 1) ≤ g.slot <;>
    simp only [h5, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> try rfl

/-- One guarantee's conditions in the first pass of `guarantees`; returns the reporters with its
    signers added. -/
def guaranteeStep (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep : OctetSet) (g : Guarantee) : Except ReportsError OctetSet := do
  let r := g.report
  let ks ← checkGuarantee params crypto i g
  let rep := ks.foldl (·.insert ·) rep
  checkReportShape params r
  unless r.spec.erasureShards = i.activeEd.length do throw .badErasureShards
  unless (ρ.getD r.core none).isNone do throw .coreEngaged
  unless (i.authPools.getD r.core []).contains r.authorizerHash.toList do throw .coreUnauthorized
  checkServices δ r.digests
  unless (r.digests.map (·.gasLimit)).sum ≤ params.reportAccGas do throw .workReportGasTooHigh
  checkReportLoad params r
  return rep

/-- `guaranteeStep`, as a chain of conditions. -/
theorem guaranteeStep_eq (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep : OctetSet) (g : Guarantee) :
    guaranteeStep params crypto i δ ρ rep g =
    match checkGuarantee params crypto i g with
    | .error e => .error e
    | .ok ks =>
      match checkReportShape params g.report with
      | .error e => .error e
      | .ok () =>
        if ¬ g.report.spec.erasureShards = i.activeEd.length then .error .badErasureShards
        else if ¬ (ρ.getD g.report.core none).isNone = true then .error .coreEngaged
        else if ¬ (i.authPools.getD g.report.core []).contains g.report.authorizerHash.toList = true then
          .error .coreUnauthorized
        else match checkServices δ g.report.digests with
          | .error e => .error e
          | .ok () =>
            if ¬ (g.report.digests.map (·.gasLimit)).sum ≤ params.reportAccGas then
              .error .workReportGasTooHigh
            else match checkReportLoad params g.report with
              | .error e => .error e
              | .ok () => .ok (ks.foldl (·.insert ·) rep) := by
  unfold guaranteeStep
  dsimp only
  rcases checkGuarantee params crypto i g with e | ks
  · rfl
  rcases checkReportShape params g.report with e | u
  · rfl
  by_cases h1 : g.report.spec.erasureShards = i.activeEd.length <;> simp only [h1, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> try rfl
  by_cases h2 : (ρ.getD g.report.core none).isNone = true <;> simp only [h2, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> try rfl
  by_cases h3 : (i.authPools.getD g.report.core []).contains g.report.authorizerHash.toList = true <;>
    simp only [h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> try rfl
  rcases checkServices δ g.report.digests with e | u
  · rfl
  by_cases h4 : (g.report.digests.map (·.gasLimit)).sum ≤ params.reportAccGas <;>
    simp only [h4, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> try rfl
  rcases checkReportLoad params g.report with e | u <;> rfl

/-- The first pass of `guarantees`. -/
def firstPass (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) : OctetSet → List Guarantee → Except ReportsError OctetSet
  | rep, [] => .ok rep
  | rep, g :: gs =>
    match guaranteeStep params crypto i δ ρ rep g with
    | .error e => .error e
    | .ok rep' => firstPass params crypto i δ ρ rep' gs

theorem mapM_except_length {α β ε : Type} (f : α → Except ε β) (l : List α) (r : List β)
    (h : l.mapM f = .ok r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [ih bs hl]

/-- A guarantee that passes `checkGuarantee` names at most three signers. -/
theorem checkGuarantee_ok_length (params : Params) (crypto : Crypto) (i : ReportsInput) (g : Guarantee)
    (ks : List EdKey) (h : checkGuarantee params crypto i g = .ok ks) : ks.length ≤ 3 := by
  rw [checkGuarantee_eq] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ h2
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rw [mapM_except_length _ _ _ h]; omega

/-- A guarantee step that succeeds has passed `checkReportShape`. -/
theorem guaranteeStep_ok_shape (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (g : Guarantee)
    (h : guaranteeStep params crypto i δ ρ rep g = .ok rep') : checkReportShape params g.report = .ok () := by
  rw [guaranteeStep_eq] at h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hs; exact hs

/-- A first pass that succeeds has passed `checkReportShape` on every report. -/
theorem firstPass_ok_shape (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (xs : List Guarantee)
    (h : firstPass params crypto i δ ρ rep xs = .ok rep') :
    ∀ g ∈ xs, checkReportShape params g.report = .ok () := by
  induction xs generalizing rep with
  | nil => simp
  | cons g gs ih =>
    simp only [firstPass] at h
    split at h
    · cases h
    · rename_i r hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact guaranteeStep_ok_shape _ _ _ _ _ _ _ _ hr
      · exact ih r h g' hg'

/-- One report's conditions in the second pass of `guarantees`. -/
def reportStep (params : Params) (i : ReportsInput) (δ : Accounts) (p : OctetDict)
    (recentReported : List (List UInt8 × List UInt8)) (r : WorkReport) : Except ReportsError Unit := do
  checkAnchor i.recent r.context
  unless r.context.lookupAnchorSlot + params.maxLookupAnchorAge ≥ i.slot do throw .lookupAnchorNotRecent
  unless i.lookupAnchorKnown r.context do throw .lookupAnchorNotRecent
  if i.known.contains r.spec.packageHash.toList then throw .duplicatePackage
  unless r.segmentRootLookup.toList.all (fun e => p.get? e.1 == some e.2 || recentReported.contains e) do
    throw .segmentRootLookupInvalid
  unless r.context.prerequisites.toList.all (fun q => p.contains q || recentReported.any (·.1 == q)) do
    throw .dependencyMissing
  unless r.digests.all (fun d => (δ.get? d.service).map (·.codeHash) == some d.codeHash.toList) do
    throw .badCodeHash

/-- `reportStep`, as a chain of conditions. -/
theorem reportStep_eq (params : Params) (i : ReportsInput) (δ : Accounts) (p : OctetDict)
    (rr : List (List UInt8 × List UInt8)) (r : WorkReport) : reportStep params i δ p rr r =
    match checkAnchor i.recent r.context with
    | .error e => .error e
    | .ok () =>
      if ¬ r.context.lookupAnchorSlot + params.maxLookupAnchorAge ≥ i.slot then .error .lookupAnchorNotRecent
      else if ¬ i.lookupAnchorKnown r.context = true then .error .lookupAnchorNotRecent
      else if i.known.contains r.spec.packageHash.toList = true then .error .duplicatePackage
      else if ¬ r.segmentRootLookup.toList.all (fun e => p.get? e.1 == some e.2 || rr.contains e) = true then
        .error .segmentRootLookupInvalid
      else if ¬ r.context.prerequisites.toList.all (fun q => p.contains q || rr.any (·.1 == q)) = true then
        .error .dependencyMissing
      else if ¬ r.digests.all (fun d => (δ.get? d.service).map (·.codeHash) == some d.codeHash.toList) = true
        then .error .badCodeHash
      else .ok () := by
  unfold reportStep
  rcases checkAnchor i.recent r.context with e | u
  · rfl
  by_cases h1 : r.context.lookupAnchorSlot + params.maxLookupAnchorAge ≥ i.slot <;> simp only [h1,
    not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> try rfl
  by_cases h2 : i.lookupAnchorKnown r.context = true <;> simp only [h2, not_true_eq_false,
    not_false_eq_true, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h3 : i.known.contains r.spec.packageHash.toList = true <;> simp only [h3, ↓reduceIte,
    Bool.false_eq_true] <;> try rfl
  by_cases h4 : r.segmentRootLookup.toList.all (fun e => p.get? e.1 == some e.2 || rr.contains e) = true <;>
    simp only [h4, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h5 : r.context.prerequisites.toList.all (fun q => p.contains q || rr.any (·.1 == q)) = true <;>
    simp only [h5, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h6 : r.digests.all (fun d => (δ.get? d.service).map (·.codeHash) == some d.codeHash.toList) = true <;>
    simp only [h6, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- The second pass of `guarantees`. -/
def secondPass (params : Params) (i : ReportsInput) (δ : Accounts) (p : OctetDict)
    (recentReported : List (List UInt8 × List UInt8)) : List WorkReport → Except ReportsError Unit
  | [] => .ok ()
  | r :: rs =>
    match reportStep params i δ p recentReported r with
    | .error e => .error e
    | .ok () => secondPass params i δ p recentReported rs

theorem forIn_services_of (δ : Accounts) (ds : List WorkDigest)
    (f : WorkDigest → PUnit → Except ReportsError (ForInStep PUnit))
    (hf : ∀ d, f d PUnit.unit = match δ.get? d.service with
      | none => .error .badServiceId
      | some a => if d.gasLimit ≥ a.minAccGas then .ok (ForInStep.yield PUnit.unit)
                  else .error .serviceItemGasTooLow) :
    forIn ds PUnit.unit f = checkServices δ ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forIn_cons, hf]
    simp only [checkServices]
    cases δ.get? d.service with
    | none => rfl
    | some a =>
      by_cases hg : d.gasLimit ≥ a.minAccGas
      · simp only [hg, ↓reduceIte]; exact ih
      · simp only [hg, ↓reduceIte]; rfl

/-- `forIn_unless` in the shape the elaborator leaves it inside a larger `do` block. -/
theorem forIn_unless' {α ε : Type} (l : List α) (P : α → Bool) (e : ε) :
    (forIn (m := Except ε) l PUnit.unit (fun a _ =>
      if P a = true then pure (ForInStep.yield PUnit.unit)
      else (throw e : Except ε PUnit) >>= fun _ => pure (ForInStep.yield PUnit.unit))) =
      (if l.all P then .ok PUnit.unit else .error e) := by
  rw [← forIn_unless]

theorem forIn_firstPass (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (body : Guarantee → OctetSet → Except ReportsError (ForInStep OctetSet))
    (hbody : ∀ g rep, body g rep = (guaranteeStep params crypto i δ ρ rep g).map ForInStep.yield)
    (xs : List Guarantee) (rep : OctetSet) :
    forIn xs rep body = firstPass params crypto i δ ρ rep xs := by
  induction xs generalizing rep with
  | nil => rfl
  | cons g gs ih =>
    rw [List.forIn_cons, hbody, firstPass]
    cases guaranteeStep params crypto i δ ρ rep g with
    | error e => rfl
    | ok r => exact ih r

theorem forIn_secondPass (params : Params) (i : ReportsInput) (δ : Accounts) (p : OctetDict)
    (rr : List (List UInt8 × List UInt8)) (body : WorkReport → PUnit → Except ReportsError (ForInStep PUnit))
    (hbody : ∀ r u, body r u = (reportStep params i δ p rr r).map (fun _ => ForInStep.yield PUnit.unit))
    (rs : List WorkReport) :
    forIn rs PUnit.unit body = secondPass params i δ p rr rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forIn_cons, hbody, secondPass]
    cases reportStep params i δ p rr r with
    | error e => rfl
    | ok u => exact ih

/-- $\rho'$: each core with a guarantee in $\mathbf{E}_G$ takes $(g, \tau')$. -/
def postRho (ρ : AvailAssignments) (xs : List Guarantee) (slot : Nat) : AvailAssignments :=
  ρ.mapIdx fun c a =>
    match xs.find? (·.report.core == c) with
    | some g => some { guarantee := g, time := slot }
    | none => a

/-- `guarantees`, restated: the order of cores, the first pass, the duplicate-package check on $p$,
    the second pass, then the posterior. -/
theorem guarantees_eq (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (xs : List Guarantee) : guarantees params crypto i δ ρ xs =
    if ¬ orderedUniqByNat (·.report.core) xs then .error .outOfOrderGuarantee
    else match firstPass params crypto i δ ρ ∅ xs with
    | .error e => .error e
    | .ok reporters =>
      let p : OctetDict := Std.ExtTreeMap.ofList
        ((xs.map (·.report)).map fun r => (r.spec.packageHash.toList, r.spec.segmentRoot.toList))
      if ¬ p.size = (xs.map (·.report)).length then .error .duplicatePackage
      else match secondPass params i δ p (i.recent.flatMap (·.reported.toList)) (xs.map (·.report)) with
      | .error e => .error e
      | .ok () => .ok ⟨postRho ρ xs i.slot, reporters, p⟩ := by
  unfold guarantees
  dsimp only
  rw [forIn_firstPass params crypto i δ ρ _ (by
    intro g rep
    simp only [guaranteeStep]
    rw [forIn_services_of δ g.report.digests]
    rotate_left
    · intro d
      cases hd : δ.get? d.service with
      | none => simp only [hd]; rfl
      | some a =>
        by_cases hg : d.gasLimit ≥ a.minAccGas <;> simp only [hd, hg, ↓reduceIte] <;> rfl
    rcases checkGuarantee params crypto i g with e | ks
    · rfl
    rcases checkReportShape params g.report with e | u
    · rfl
    by_cases h1 : g.report.spec.erasureShards = i.activeEd.length <;> simp only [h1, ↓reduceIte] <;> try rfl
    by_cases h2 : (List.getD ρ g.report.core none).isNone = true <;> simp only [h2, ↓reduceIte] <;> try rfl
    by_cases h3 : (i.authPools.getD g.report.core []).contains g.report.authorizerHash.toList = true <;>
      simp only [h3, ↓reduceIte] <;> try rfl
    rcases checkServices δ g.report.digests with e | u
    · rfl
    by_cases h4 : (g.report.digests.map (·.gasLimit)).sum ≤ params.reportAccGas <;>
      simp only [h4, ↓reduceIte] <;> try rfl
    rcases checkReportLoad params g.report with e | u <;> rfl)]
  simp only [forIn_unless']
  rw [forIn_secondPass params i δ
    (Std.ExtTreeMap.ofList ((xs.map (·.report)).map fun r =>
      (r.spec.packageHash.toList, r.spec.segmentRoot.toList)))
    (i.recent.flatMap (·.reported.toList)) _ (by
    intro r u
    simp only [reportStep]
    rcases checkAnchor i.recent r.context with e | v
    · rfl
    by_cases h1 : r.context.lookupAnchorSlot + params.maxLookupAnchorAge ≥ i.slot <;>
      simp only [h1, ↓reduceIte] <;> try rfl
    by_cases h2 : i.lookupAnchorKnown r.context = true <;> simp only [h2, ↓reduceIte] <;> try rfl
    by_cases h3 : i.known.contains r.spec.packageHash.toList = true <;>
      simp only [h3, ↓reduceIte, Bool.false_eq_true] <;> try rfl
    have hb : ∀ {α β : Type} (x : α) (f : α → Except ReportsError β), (Except.ok x >>= f) = f x :=
      fun _ _ => rfl
    have hb2 : ∀ {α β : Type} (e : ReportsError) (f : α → Except ReportsError β),
        (Except.error e >>= f) = Except.error e := fun _ _ => rfl
    simp only [hb]
    repeat (split <;> rename_i hc <;> (try simp only [hc, hb, hb2, ↓reduceIte, Bool.false_eq_true]) <;>
      try rfl)
)]
  by_cases h0 : orderedUniqByNat (·.report.core) xs = true <;> simp only [h0, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true, not_true_eq_false, not_false_eq_true] <;> try rfl
  rcases firstPass params crypto i δ ρ ∅ xs with e | reporters
  · rfl
  by_cases hs : (Std.ExtTreeMap.ofList ((xs.map (·.report)).map fun r =>
      (r.spec.packageHash.toList, r.spec.segmentRoot.toList)) compare).size = (xs.map (·.report)).length <;>
    simp only [hs, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> try rfl
  all_goals rcases secondPass params i δ _ _ _ with e | u <;> rfl

/-- A guarantees transition that succeeds has passed `checkReportShape` on every report. -/
theorem guarantees_ok_shape (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (xs : List Guarantee) (o : ReportsOutput)
    (h : guarantees params crypto i δ ρ xs = .ok o) : ∀ g ∈ xs, checkReportShape params g.report = .ok () := by
  rw [guarantees_eq] at h
  split at h; · cases h
  split at h
  · cases h
  · rename_i rep hrep
    exact firstPass_ok_shape _ _ _ _ _ _ _ _ hrep

/-! ## The work-package limits of an accepted block (STF audit M2) -/

/-- The bounds `checkReportLoad` enforces on one report (GP v0.8.1 eq. `reportrefineload`). -/
def LoadOK (params : Params) (r : WorkReport) : Prop :=
  (r.digests.map (·.gasUsed)).sum ≤ params.packageRefGas ∧
  (r.digests.map (·.importCount)).sum ≤ params.maxPackageImports ∧
  (r.digests.map (·.exportCount)).sum ≤ params.maxPackageExports ∧
  (r.digests.map (·.extrinsicCount)).sum ≤ params.maxPackageXts ∧
  (r.digests.map fun d => d.extrinsicSize + d.importCount * Constants.Csegmentfootprint).sum ≤
    params.maxInputSize ∧
  r.spec.bundleLength ≤ Constants.Cmaxbundlesize

theorem checkReportLoad_ok (params : Params) (r : WorkReport) (h : checkReportLoad params r = .ok ()) :
    LoadOK params r := by
  rw [checkReportLoad_eq] at h
  dsimp only at h
  unfold LoadOK
  by_cases h1 : (r.digests.map (·.gasUsed)).sum ≤ params.packageRefGas
  · simp only [h1, not_true_eq_false, ↓reduceIte] at h
    by_cases h2 : (r.digests.map (·.importCount)).sum ≤ params.maxPackageImports
    · simp only [h2, not_true_eq_false, ↓reduceIte] at h
      by_cases h3 : r.spec.segmentCount = (r.digests.map (·.exportCount)).sum
      · simp only [h3, not_true_eq_false, ↓reduceIte] at h
        by_cases h4 : (r.digests.map (·.exportCount)).sum ≤ params.maxPackageExports
        · simp only [h4, not_true_eq_false, ↓reduceIte] at h
          by_cases h5 : (r.digests.map (·.extrinsicCount)).sum ≤ params.maxPackageXts
          · simp only [h5, not_true_eq_false, ↓reduceIte] at h
            by_cases h6 : (r.digests.map (fun d => d.extrinsicSize + d.importCount *
                Constants.Csegmentfootprint)).sum ≤ params.maxInputSize
            · simp only [h6, not_true_eq_false, ↓reduceIte] at h
              by_cases h7 : r.spec.bundleLength ≤ Constants.Cmaxbundlesize
              · exact ⟨h1, h2, h4, h5, h6, h7⟩
              · simp only [h7, not_false_eq_true, ↓reduceIte] at h; cases h
            · simp only [h6, not_false_eq_true, ↓reduceIte] at h; cases h
          · simp only [h5, not_false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h4, not_false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h3, not_false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h2, not_false_eq_true, ↓reduceIte] at h; cases h
  · simp only [h1, not_false_eq_true, ↓reduceIte] at h; cases h

theorem guaranteeStep_ok_load (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (g : Guarantee)
    (h : guaranteeStep params crypto i δ ρ rep g = .ok rep') : LoadOK params g.report := by
  rw [guaranteeStep_eq] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hl; exact checkReportLoad_ok _ _ hl

theorem firstPass_ok_load (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (xs : List Guarantee)
    (h : firstPass params crypto i δ ρ rep xs = .ok rep') : ∀ g ∈ xs, LoadOK params g.report := by
  induction xs generalizing rep with
  | nil => simp
  | cons g gs ih =>
    simp only [firstPass] at h
    split at h
    · cases h
    · rename_i r hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact guaranteeStep_ok_load _ _ _ _ _ _ _ _ hr
      · exact ih r h g' hg'

/-- **An accepted guarantees extrinsic respects the work-package limits**: on success, the
    guarantees are strictly ascending by core (so each core has at most one incoming report), and
    every report satisfies `LoadOK` (the sums `checkReportLoad` bounds). -/
theorem guarantees_ok_load (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (xs : List Guarantee) (o : ReportsOutput)
    (h : guarantees params crypto i δ ρ xs = .ok o) :
    orderedUniqByNat (·.report.core) xs = true ∧ ∀ g ∈ xs, LoadOK params g.report := by
  rw [guarantees_eq] at h
  split at h; · cases h
  rename_i h0
  refine ⟨by simpa using h0, ?_⟩
  split at h
  · cases h
  · rename_i rep hrep
    exact firstPass_ok_load _ _ _ _ _ _ _ _ hrep

theorem checkGuarantee_ok_core (params : Params) (crypto : Crypto) (i : ReportsInput) (g : Guarantee)
    (ks : List EdKey) (h : checkGuarantee params crypto i g = .ok ks) : g.report.core < params.coreCount := by
  unfold checkGuarantee at h
  refine Classical.byContradiction fun hc => ?_
  simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem checkReportShape_ok_digests (params : Params) (r : WorkReport)
    (h : checkReportShape params r = .ok ()) : r.digests.length ≤ params.maxPackageItems := by
  unfold checkReportShape at h
  refine Classical.byContradiction fun hc => ?_
  simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem guaranteeStep_ok_bounds (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (g : Guarantee)
    (h : guaranteeStep params crypto i δ ρ rep g = .ok rep') :
    g.report.core < params.coreCount ∧ g.report.digests.length ≤ params.maxPackageItems := by
  rw [guaranteeStep_eq] at h
  split at h; · cases h
  rename_i ks hks
  split at h; · cases h
  rename_i u hu
  exact ⟨checkGuarantee_ok_core _ _ _ _ _ hks, checkReportShape_ok_digests _ _ hu⟩

theorem firstPass_ok_bounds (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (rep rep' : OctetSet) (xs : List Guarantee)
    (h : firstPass params crypto i δ ρ rep xs = .ok rep') :
    ∀ g ∈ xs, g.report.core < params.coreCount ∧ g.report.digests.length ≤ params.maxPackageItems := by
  induction xs generalizing rep with
  | nil => simp
  | cons g gs ih =>
    simp only [firstPass] at h
    split at h
    · cases h
    · rename_i r hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact guaranteeStep_ok_bounds _ _ _ _ _ _ _ _ hr
      · exact ih r h g' hg'

/-- **An accepted guarantees extrinsic's reports are on valid cores and have at most I digests**:
    on success, every report's core is below $\mathsf{C}$ and it has at most $\mathsf{I}$ digests. -/
theorem guarantees_ok_bounds (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (xs : List Guarantee) (o : ReportsOutput)
    (h : guarantees params crypto i δ ρ xs = .ok o) :
    ∀ g ∈ xs, g.report.core < params.coreCount ∧ g.report.digests.length ≤ params.maxPackageItems := by
  rw [guarantees_eq] at h
  split at h; · cases h
  split at h
  · cases h
  · rename_i rep hrep
    exact firstPass_ok_bounds _ _ _ _ _ _ _ _ hrep

end Spec.Reports
