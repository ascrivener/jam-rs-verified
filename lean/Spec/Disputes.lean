import JAM.Disputes

/-! # Characterisation of jam-lean's disputes transition (`JAM.disputesTransition`)

The only facts about `JAM/Disputes.lean` that `lean/Refines/JamDisputes` uses:
- `checkVerdict_eq`: one verdict's checks as a chain of conditions in jam-lean's order, with the
  judgments' loop as `forM` of `checkVote`;
- `disputesTransition_eq`: the transition as a chain of conditions, with the culprits' and faults'
  loops as `forM` of `checkCulprit` and `checkFault`;
- the posterior's sets by membership (`mem_posterior_good`, …);
- `offenceKeys_contains`, `clearNonPositive_eq`, `offendersMark_eq` and the context strings. -/

namespace Spec.Disputes

open JAM
theorem forIn_yield {α ε : Type} (l : List α) (g : α → PUnit → Except ε (ForInStep PUnit))
    (f : α → Except ε Unit)
    (hg : ∀ a, g a PUnit.unit = match f a with | .error e => .error e | .ok () => .ok (.yield PUnit.unit)) :
    forIn l PUnit.unit g = (match l.forM f with | .error e => .error e | .ok () => .ok PUnit.unit) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hg]
    show _ = (match (do f a; l.forM f : Except ε Unit) with | .error e => Except.error e | .ok () => Except.ok PUnit.unit)
    cases f a with
    | error e => rfl
    | ok u => cases u; exact ih

def checkVote (crypto : Crypto) (k : List (List UInt8)) (r : List UInt8) (j : Judgment) :
    Except DisputesError Unit :=
  if ¬ j.index < k.length then .error .badValidatorIndex
  else if ¬ crypto.edVerify (k.getD j.index []) (Xvalidif j.valid ++ r) j.signature.toList then
    .error .badSignature
  else .ok ()

def alreadyJudged (ψ : DisputesState) (r : List UInt8) : Bool :=
  ψ.good.contains r || ψ.bad.contains r || ψ.wonky.contains r

theorem checkVerdict_eq (params : Params) (crypto : Crypto) (i : DisputesInput) (ψ : DisputesState)
    (v : Verdict) : checkVerdict params crypto i ψ v =
    if ¬ (v.age = i.slot / params.epochLen ∨ v.age + 1 = i.slot / params.epochLen) then
      .error .badJudgementAge
    else if orderedUniqByNat (·.index) v.votes = false then .error .judgementsNotSortedUnique
    else if ¬ v.votes.length = 2 * (judgeKeys params i v.age).length / 3 + 1 then
      .error .badVotesCount
    else match v.votes.forM (checkVote crypto (judgeKeys params i v.age) v.target.toList) with
      | .error e => .error e
      | .ok () =>
        if alreadyJudged ψ v.target.toList then .error .alreadyJudged
        else if (verdictOutcome (judgeKeys params i v.age).length v.votes).isNone then
          .error .badVoteSplit
        else .ok () := by
  unfold checkVerdict
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  rw [forIn_yield _ _ (checkVote crypto (judgeKeys params i v.age) v.target.toList)]
  · by_cases h1 : (v.age = i.slot / params.epochLen ∨ v.age + 1 = i.slot / params.epochLen)
    · simp only [h1, not_true_eq_false, ↓reduceIte]
      cases h2 : orderedUniqByNat (·.index) v.votes
      · simp
      · simp only [↓reduceIte, Bool.true_eq_false]
        by_cases h3 : v.votes.length = 2 * (judgeKeys params i v.age).length / 3 + 1
        · simp only [h3, not_true_eq_false, ↓reduceIte]
          cases v.votes.forM (checkVote crypto (judgeKeys params i v.age) v.target.toList) with
          | error e => rfl
          | ok u => simp [alreadyJudged]
        · simp [h3]
    · simp [h1]
  · intro j
    unfold checkVote
    by_cases h1 : j.index < (judgeKeys params i v.age).length
    · by_cases h2 : crypto.edVerify ((judgeKeys params i v.age).getD j.index []) (Xvalidif j.valid ++ v.target.toList) j.signature.toList = true
      · simp only [h1, h2, not_true_eq_false, ↓reduceIte]
      · simp only [h1, h2, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

def offenceKeyError (ψ : DisputesState) (f : List UInt8) (e : DisputesError) : DisputesError :=
  if ψ.offenders.contains f then .offenderAlreadyReported else e

def checkCulprit (crypto : Crypto) (k : List (List UInt8)) (ψ ψ' : DisputesState) (c : Culprit) :
    Except DisputesError Unit :=
  if ¬ ψ'.bad.contains c.target.toList then .error .culpritsVerdictNotBad
  else if ¬ k.contains c.key.toList then .error (offenceKeyError ψ c.key.toList .badGuarantorKey)
  else if ¬ crypto.edVerify c.key.toList (Xguarantee ++ c.target.toList) c.signature.toList then
    .error .badSignature
  else .ok ()

def checkFault (crypto : Crypto) (k : List (List UInt8)) (ψ ψ' : DisputesState) (f : Fault) :
    Except DisputesError Unit :=
  if ¬ ((ψ'.bad.contains f.target.toList == !ψ'.good.contains f.target.toList) &&
      ((!ψ'.good.contains f.target.toList) == f.valid)) then .error .faultVerdictWrong
  else if ¬ k.contains f.key.toList then .error (offenceKeyError ψ f.key.toList .badAuditorKey)
  else if ¬ crypto.edVerify f.key.toList (Xvalidif f.valid ++ f.target.toList) f.signature.toList then
    .error .badSignature
  else .ok ()

def goodWithoutFault (x : Disputes) (p : List UInt8 × Outcome) : Bool :=
  p.2 == .good && !x.faults.any (·.target.toList == p.1)

theorem forM_any {α ε : Type} (l : List α) (p : α → Bool) (e : ε) :
    l.forM (fun a => if p a then (Except.error e : Except ε Unit) else .ok ()) =
      if l.any p then .error e else .ok () := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (do (if p a then (Except.error e : Except ε Unit) else .ok ()); l.forM _) = _
    by_cases h : p a
    · simp [h]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or]
      exact ih

/-- `disputesTransition`, restated as a chain of conditions in jam-lean's order. -/
theorem disputesTransition_eq (params : Params) (crypto : Crypto) (i : DisputesInput)
    (ψ : DisputesState) (ρ : AvailAssignments) (x : Disputes) :
    disputesTransition params crypto i ψ ρ x =
    if x.verdicts.length > 16 then .error .tooManyVerdicts
    else if x.culprits.length > 16 then .error .tooManyCulprits
    else if x.faults.length > 16 then .error .tooManyFaults
    else if orderedUniqBy (·.target.toList) x.verdicts = false then .error .verdictsNotSortedUnique
    else match x.verdicts.forM (checkVerdict params crypto i ψ) with
    | .error e => .error e
    | .ok () => match verdicts params i x.verdicts with
      | none => .error .badVoteSplit
      | some v =>
        if orderedUniqBy (·.key.toList) x.culprits = false then .error .culpritsNotSortedUnique
        else match x.culprits.forM (checkCulprit crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x)) with
        | .error e => .error e
        | .ok () =>
          if orderedUniqBy (·.key.toList) x.faults = false then .error .faultsNotSortedUnique
          else match x.faults.forM (checkFault crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x)) with
          | .error e => .error e
          | .ok () =>
            if v.any (goodWithoutFault x) then .error .notEnoughFaults
            else .ok { state := disputesPosterior ψ v x, assignments := clearNonPositive ρ v,
                       offendersMark := offendersMark x } := by
  unfold disputesTransition
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  simp only [show Constants.Cmaxextrinsicverdicts = 16 from rfl, show Constants.Cmaxextrinsicoffenses = 16 from rfl]
  by_cases h1 : x.verdicts.length > 16
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  by_cases h2 : x.culprits.length > 16
  · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte]
  by_cases h3 : x.faults.length > 16
  · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte]
  cases h4 : orderedUniqBy (·.target.toList) x.verdicts
  · simp only [h4]; rfl
  simp only [Bool.true_eq_false, ↓reduceIte]
  cases x.verdicts.forM (checkVerdict params crypto i ψ) with
  | error e => rfl
  | ok u =>
  simp only
  cases verdicts params i x.verdicts with
  | none => rfl
  | some v =>
  simp only
  cases h5 : orderedUniqBy (·.key.toList) x.culprits
  · simp only [h5]; rfl
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [forIn_yield _ _ (checkCulprit crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x))]
  rotate_right
  · intro c; unfold checkCulprit offenceKeyError
    by_cases a1 : (disputesPosterior ψ v x).bad.contains c.target.toList = true
    · by_cases a2 : (offenceKeys i ψ).contains c.key.toList = true
      · by_cases a3 : crypto.edVerify c.key.toList (Xguarantee ++ c.target.toList) c.signature.toList = true
        · simp only [a1, a2, a3, not_true_eq_false, ↓reduceIte]
        · simp only [a1, a2, a3, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
      · simp only [a1, a2, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
    · simp only [a1, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
  cases x.culprits.forM (checkCulprit crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x)) with
  | error e => rfl
  | ok u =>
  simp only
  cases h6 : orderedUniqBy (·.key.toList) x.faults
  · simp only [h6]; rfl
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [forIn_yield _ _ (checkFault crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x))]
  rotate_right
  · intro f; unfold checkFault offenceKeyError
    by_cases a1' : ((disputesPosterior ψ v x).bad.contains f.target.toList == !(disputesPosterior ψ v x).good.contains f.target.toList &&
      (!(disputesPosterior ψ v x).good.contains f.target.toList) == f.valid) = true
    · by_cases a2 : (offenceKeys i ψ).contains f.key.toList = true
      · by_cases a3 : crypto.edVerify f.key.toList (Xvalidif f.valid ++ f.target.toList) f.signature.toList = true
        · simp only [a1', a2, a3, not_true_eq_false, ↓reduceIte]
        · simp only [a1', a2, a3, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
      · simp only [a1', a2, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
    · simp only [a1', ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
  cases x.faults.forM (checkFault crypto (offenceKeys i ψ) ψ (disputesPosterior ψ v x)) with
  | error e => rfl
  | ok u =>
  simp only
  rw [forIn_yield _ _ (fun p => if goodWithoutFault x p then .error .notEnoughFaults else .ok ()), forM_any]
  rotate_right
  · intro p; unfold goodWithoutFault
    by_cases a : (p.snd == Outcome.good && !x.faults.any fun y => y.target.toList == p.fst) = true
    · simp only [a, ↓reduceIte]
    · simp only [a, ↓reduceIte, Bool.false_eq_true]
  by_cases a : v.any (goodWithoutFault x) = true
  · simp only [a, ↓reduceIte]
  · simp only [a, ↓reduceIte, Bool.false_eq_true]

theorem outcome_beq (a b : Outcome) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp <;> rfl

theorem mem_judgedAs (v : List (List UInt8 × Outcome)) (o : Outcome) (a : List UInt8) :
    a ∈ judgedAs v o ↔ (a, o) ∈ v := by
  unfold judgedAs
  rw [Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]
  simp only [List.mem_map, List.mem_filter, outcome_beq]
  constructor
  · rintro ⟨⟨r, o'⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
  · intro h; exact ⟨(a, o), ⟨h, rfl⟩, rfl⟩

theorem mem_posterior_good (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes)
    (a : List UInt8) : a ∈ (disputesPosterior ψ v x).good ↔ a ∈ ψ.good ∨ (a, .good) ∈ v := by
  show a ∈ ψ.good ∪ judgedAs v .good ↔ _
  rw [Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_bad (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes)
    (a : List UInt8) : a ∈ (disputesPosterior ψ v x).bad ↔ a ∈ ψ.bad ∨ (a, .bad) ∈ v := by
  show a ∈ ψ.bad ∪ judgedAs v .bad ↔ _
  rw [Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_wonky (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes)
    (a : List UInt8) : a ∈ (disputesPosterior ψ v x).wonky ↔ a ∈ ψ.wonky ∨ (a, .wonky) ∈ v := by
  show a ∈ ψ.wonky ∪ judgedAs v .wonky ↔ _
  rw [Std.ExtTreeSet.mem_union_iff, mem_judgedAs]

theorem mem_posterior_offenders (ψ : DisputesState) (v : List (List UInt8 × Outcome)) (x : Disputes)
    (a : List UInt8) : a ∈ (disputesPosterior ψ v x).offenders ↔
      a ∈ ψ.offenders ∨ a ∈ x.culprits.map (·.key.toList) ∨ a ∈ x.faults.map (·.key.toList) := by
  show a ∈ (ψ.offenders ∪ (.ofList (x.culprits.map (·.key.toList)))) ∪
    (.ofList (x.faults.map (·.key.toList))) ↔ _
  rw [Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_ofList,
    Std.ExtTreeSet.mem_ofList, List.contains_iff_mem, List.contains_iff_mem, or_assoc]

theorem offenceKeys_contains (i : DisputesInput) (ψ : DisputesState) (f : List UInt8) :
    (offenceKeys i ψ).contains f =
      ((i.previousEd.contains f || i.activeEd.contains f) && !ψ.offenders.contains f) := by
  unfold offenceKeys
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, List.mem_append, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']

theorem judgeKeys_eq (params : Params) (i : DisputesInput) (a : Nat) :
    judgeKeys params i a = if a = i.slot / params.epochLen then i.activeEd else i.previousEd := rfl

theorem verdictOutcome_eq (k : Nat) (votes : List Judgment) : verdictOutcome k votes =
    if (votes.filter (·.valid)).length = 2 * k / 3 + 1 then some .good
    else if (votes.filter (·.valid)).length = 0 then some .bad
    else if (votes.filter (·.valid)).length = k / 3 then some .wonky
    else none := rfl

theorem verdicts_eq (params : Params) (i : DisputesInput) (xv : List Verdict) :
    verdicts params i xv = xv.mapM fun v =>
      (verdictOutcome (judgeKeys params i v.age).length v.votes).map (v.target.toList, ·) := rfl

/-- Some verdict on `h` is bad or wonky. -/
def negative (v : List (List UInt8 × Outcome)) (h : List UInt8) : Bool :=
  v.any fun (r, o) => r == h && (o == .bad || o == .wonky)

theorem clearNonPositive_eq (ρ : AvailAssignments) (v : List (List UInt8 × Outcome)) :
    clearNonPositive ρ v = ρ.map fun
      | none => none
      | some a => if negative v (Blake2b.hash256 ⟨a.guarantee.report.encode.toArray⟩).toList then none
          else some a := rfl

theorem offendersMark_eq (x : Disputes) :
    offendersMark x = x.culprits.map (·.key.toList) ++ x.faults.map (·.key.toList) := rfl

theorem Xvalid_eq : Xvalid = [106, 97, 109, 95, 118, 97, 108, 105, 100] := by decide +kernel
theorem Xinvalid_eq : Xinvalid = [106, 97, 109, 95, 105, 110, 118, 97, 108, 105, 100] := by decide +kernel
theorem Xguarantee_eq : Xguarantee = [106, 97, 109, 95, 103, 117, 97, 114, 97, 110, 116, 101, 101] := by
  decide +kernel
theorem Xvalidif_eq (b : Bool) : Xvalidif b = if b then Xvalid else Xinvalid := rfl

theorem orderedUniqBy_cons_cons {α : Type} (key : α → List UInt8) (a b : α) (rest : List α) :
    orderedUniqBy key (a :: b :: rest) = (decide (key a < key b) && orderedUniqBy key (b :: rest)) :=
  rfl

theorem orderedUniqBy_short {α : Type} (key : α → List UInt8) (l : List α) (h : l.length ≤ 1) :
    orderedUniqBy key l = true := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem orderedUniqByNat_cons_cons {α : Type} (key : α → Nat) (a b : α) (rest : List α) :
    orderedUniqByNat key (a :: b :: rest) = (decide (key a < key b) && orderedUniqByNat key (b :: rest)) :=
  rfl

theorem orderedUniqByNat_short {α : Type} (key : α → Nat) (l : List α) (h : l.length ≤ 1) :
    orderedUniqByNat key l = true := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

end Spec.Disputes
