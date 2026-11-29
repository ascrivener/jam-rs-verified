import JAM.Safrole
import JAM.Theorems.Safrole

/-! # Characterisation of jam-lean's Safrole (`JAM.safrole`, `JAM.sealValid`)

The only facts about `JAM/Safrole.lean` that `lean/Refines/JamSafrole.lean` uses.

* `safrole_eq`: the transition as a chain of checks in jam-lean's order, then the posterior state and
  markers, each part named (`pendingP`, `ringP`, `etaP`, `newT`, `accP`, `sealP`, …).
* `mergeSort_cons_ins`: stable sorting by identifier inserts each ticket before the first ticket it
  is not above (`ins`), the step the Rust accumulator repeats; `take_ins_take` lets it truncate as it
  goes.
* Characterisations of the helpers: `offendersFilter_eq`, `outsideIn_eq`, `fallbackKeys_eq`,
  `maxAttempts_eq`, `strictlyOrdered_eq`, `octetLt` on equal-length lists, `ticketContext_eq`,
  `sealValid_eq`. -/

namespace Spec.Safrole

open JAM

/-! ## The transition, restated -/

/-- An epoch change: $e' > e$. -/
abbrev change (params : Params) (s : SafroleState) (i : SafroleInput) : Prop :=
  i.slot / params.epochLen > s.tau / params.epochLen

/-- $\gamma'_P$. -/
def pendingP (params : Params) (s : SafroleState) (i : SafroleInput) : List ValidatorKey :=
  if change params s i then offendersFilter i.offenders s.staging else s.pending
/-- $\kappa'$. -/
def activeP (params : Params) (s : SafroleState) (i : SafroleInput) : List ValidatorKey :=
  if change params s i then s.pending else s.active
/-- $\lambda'$. -/
def prevP (params : Params) (s : SafroleState) (i : SafroleInput) : List ValidatorKey :=
  if change params s i then s.active else s.prev
/-- $\gamma'_Z$. -/
def ringP (params : Params) (c : Crypto) (s : SafroleState) (i : SafroleInput) : List UInt8 :=
  if change params s i then c.bsRingRoot ((offendersFilter i.offenders s.staging).map ValidatorKey.bs)
  else s.ringRoot
/-- $\eta'_1$, $\eta'_2$, $\eta'_3$ (by index 1, 2, 3). -/
def etaP (params : Params) (s : SafroleState) (i : SafroleInput) (k : Nat) : List UInt8 :=
  if change params s i then s.eta.getD (k - 1) [] else s.eta.getD k []
/-- $\mathbf{n}$, the new tickets. -/
def newT (c : Crypto) (i : SafroleInput) : List Ticket :=
  i.tickets.map fun t => ({ id := ⟨(c.bsRingOut t.proof.toList).toArray⟩, attempt := t.attempt } : Ticket)
/-- The tickets that join: $\mathbf{n}$, and $\gamma_A$ unless the epoch changes. -/
def baseP (params : Params) (s : SafroleState) (i : SafroleInput) : List Ticket :=
  if change params s i then [] else s.accumulator
/-- jam-lean's sorting order on tickets: by identifier, non-strict. -/
def tle (a b : Ticket) : Bool := !octetLt b.id.toList a.id.toList
/-- $\gamma'_A$. -/
def accP (params : Params) (c : Crypto) (s : SafroleState) (i : SafroleInput) : List Ticket :=
  ((newT c i ++ baseP params s i).mergeSort tle).take params.epochLen
/-- $\gamma'_S$. -/
def sealP (params : Params) (s : SafroleState) (i : SafroleInput) : SealKeys :=
  if i.slot / params.epochLen = s.tau / params.epochLen + 1 ∧
      s.tau % params.epochLen ≥ params.epochTailStart ∧ s.accumulator.length = params.epochLen then
    .tickets (outsideIn s.accumulator)
  else if i.slot / params.epochLen = s.tau / params.epochLen then s.sealKeys
  else .keys (fallbackKeys params (etaP params s i 2) (activeP params s i))
/-- $\mathbf{H}_E$. -/
def epochMarkP (params : Params) (s : SafroleState) (i : SafroleInput) : Option EpochMark :=
  if change params s i then
    some { entropy := ⟨(s.eta.getD 0 []).toArray⟩, ticketsEntropy := ⟨(s.eta.getD 1 []).toArray⟩,
           validators := (pendingP params s i).map fun k => (⟨k.bs.toArray⟩, ⟨k.ed.toArray⟩) }
  else none
/-- $\mathbf{H}_W$. -/
def ticketsMarkP (params : Params) (s : SafroleState) (i : SafroleInput) : Option (List Ticket) :=
  if i.slot / params.epochLen = s.tau / params.epochLen ∧ s.tau % params.epochLen < params.epochTailStart ∧
      params.epochTailStart ≤ i.slot % params.epochLen ∧ s.accumulator.length = params.epochLen then
    some (outsideIn s.accumulator)
  else none
/-- The posterior state. -/
def postState (params : Params) (c : Crypto) (s : SafroleState) (i : SafroleInput) : SafroleState :=
  { tau := i.slot,
    eta := [blake (s.eta.getD 0 [] ++ i.entropy), etaP params s i 1, etaP params s i 2, etaP params s i 3],
    prev := prevP params s i, active := activeP params s i, pending := pendingP params s i,
    staging := s.staging, accumulator := accP params c s i, sealKeys := sealP params s i,
    ringRoot := ringP params c s i }

/-- Two tickets have the same identifier. -/
def sameId (a b : Ticket) : Bool := a.id.toList == b.id.toList

/-- A loop that throws `e` at the first element satisfying `p`. -/
theorem forIn_throw {α ε : Type} (l : List α) (p : α → Bool) (e : ε) :
    forIn (m := Except ε) l PUnit.unit (fun t _ =>
        if p t = true then do
          throw e
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) =
      (if l.any p then .error e else .ok PUnit.unit) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : p x
    · simp [h]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or] at ih ⊢
      exact ih

/-- `forIn_throw` for a decidable condition. -/
theorem forIn_throw_dec {α ε : Type} (l : List α) (p : α → Prop) [DecidablePred p] (e : ε) :
    forIn (m := Except ε) l PUnit.unit (fun t _ =>
        if p t then do
          throw e
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) =
      (if l.any (fun t => decide (p t)) then .error e else .ok PUnit.unit) := by
  have := forIn_throw l (fun t => decide (p t)) e
  simpa only [decide_eq_true_eq] using this

/-- `safrole`, restated: the checks in jam-lean's order, then the posterior state and markers. -/
theorem safrole_eq (params : Params) (c : Crypto) (s : SafroleState) (i : SafroleInput) :
    safrole params c s i =
      if i.slot ≤ s.tau then .error .badSlot
      else if i.tickets.length >
          (if i.slot % params.epochLen < params.epochTailStart then params.maxBlockTickets else 0) then
        .error .unexpectedTicket
      else if i.tickets.any (fun t => decide (t.attempt ≥ maxAttempts params (pendingP params s i))) then
        .error .badTicketAttempt
      else if i.tickets.any (fun t => !c.bsRingVerify (ringP params c s i)
          (ticketContext (etaP params s i 2) t.attempt) [] t.proof.toList) then
        .error .badTicketProof
      else if !strictlyOrdered (newT c i) then .error .badTicketOrder
      else if (newT c i).any (fun t => s.accumulator.any (sameId t)) then .error .duplicateTicket
      else if !(newT c i).all (fun t => (accP params c s i).any (sameId t)) then .error .uselessTicket
      else .ok (postState params c s i,
        { epochMark := epochMarkP params s i, ticketsMark := ticketsMarkP params s i }) := by
  unfold safrole
  by_cases h0 : i.slot ≤ s.tau
  · simp only [h0, ↓reduceIte]; rfl
  simp only [h0, ↓reduceIte]
  have hT : ∀ {α : Type} (e : SafroleError) (x : Except SafroleError α),
      (do throw e; x : Except SafroleError α) = .error e := fun _ _ => rfl
  have hB : ∀ {α : Type} (b : Bool) (e : SafroleError) (f : PUnit → Except SafroleError α),
      ((if b = true then .error e else .ok PUnit.unit : Except SafroleError PUnit) >>= f) =
        if b = true then .error e else f PUnit.unit := by
    intro _ b _ _; cases b <;> rfl
  by_cases hc : change params s i
  · simp only [change] at hc
    simp only [pendingP, activeP, prevP, ringP, etaP, baseP, accP, newT, sealP, epochMarkP,
      ticketsMarkP, postState, change, hc, ↓reduceIte, forIn_throw, forIn_throw_dec]
    simp only [hT, hB, Nat.reduceSub]
    rfl
  · simp only [change] at hc
    simp only [pendingP, activeP, prevP, ringP, etaP, baseP, accP, newT, sealP, epochMarkP,
      ticketsMarkP, postState, change, hc, ↓reduceIte, forIn_throw, forIn_throw_dec]
    simp only [hT, hB]
    rfl

/-! ## Sorting tickets by identifier -/

/-- Strictly below, by identifier. -/
def tlt (a b : Ticket) : Bool := octetLt a.id.toList b.id.toList

theorem tle_eq (a b : Ticket) : tle a b = !tlt b a := rfl

theorem tle_trans (a b c : Ticket) (h1 : tle a b = true) (h2 : tle b c = true) : tle a c = true := by
  simp only [tle, Bool.not_eq_true'] at *
  cases h : octetLt c.id.toList a.id.toList
  · rfl
  · rcases octetLt_trichotomy b.id.toList a.id.toList with h3 | h3 | h3
    · rw [h1] at h3; exact absurd h3 (by simp)
    · rw [h3, h] at h2; exact absurd h2 (by simp)
    · rw [octetLt_trans _ _ _ h h3] at h2; exact absurd h2 (by simp)

theorem tle_total (a b : Ticket) : (tle a b || tle b a) = true := by
  simp only [tle, Bool.or_eq_true, Bool.not_eq_true']
  cases h : octetLt b.id.toList a.id.toList
  · exact .inl rfl
  · exact .inr (octetLt_asymm h)

/-- Insert `a` into `l` before the first ticket it is not above. -/
def ins (a : Ticket) (l : List Ticket) : List Ticket :=
  l.takeWhile (fun b => tlt b a) ++ a :: l.dropWhile (fun b => tlt b a)

theorem ins_nil (a : Ticket) : ins a [] = [a] := rfl

theorem ins_cons (a b : Ticket) (l : List Ticket) :
    ins a (b :: l) = if tlt b a then b :: ins a l else a :: b :: l := by
  unfold ins
  by_cases h : tlt b a <;> simp [h]

theorem takeWhile_append_of_all {p : Ticket → Bool} {l₁ l₂ : List Ticket}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂.head?, p x = false) :
    (l₁ ++ l₂).takeWhile p = l₁ ∧ (l₁ ++ l₂).dropWhile p = l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons y ys =>
      have := h₂ y rfl
      simp [this]
  | cons x xs ih =>
    have hx := h₁ x (by simp)
    have := ih (fun y hy => h₁ y (by simp [hy]))
    simp [hx, this.1, this.2]

/-- Stable sorting by identifier inserts the head before the first ticket it is not above
    (`List.mergeSort_cons`). -/
theorem mergeSort_cons_ins (a : Ticket) (l : List Ticket) :
    (a :: l).mergeSort tle = ins a (l.mergeSort tle) := by
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons tle_trans tle_total a l
  have hs := List.pairwise_mergeSort (le := tle) tle_trans tle_total (a :: l)
  rw [h1] at hs
  have hl₂ : ∀ x ∈ l₂, tle a x = true := fun x hx =>
    (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 x hx
  obtain ⟨ht, hd⟩ := takeWhile_append_of_all (p := fun b => tlt b a) (l₁ := l₁) (l₂ := l₂)
    (fun x hx => by have := h3 x hx; simpa [tle, tlt] using this)
    (fun x hx => by
      have hx' : x ∈ l₂ := List.mem_of_mem_head? hx
      have := hl₂ x hx'; simpa [tle, tlt] using this)
  rw [h1, h2, ins, ht, hd]

/-- Truncating before inserting does not change the first `n`. -/
theorem take_ins_take (n : Nat) (a : Ticket) (l : List Ticket) :
    (ins a (l.take n)).take n = (ins a l).take n := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, ins_cons, ins_cons]
      by_cases h : tlt b a
      · simp only [h, ↓reduceIte, List.take_succ_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        cases k with
        | zero => simp
        | succ j => simp [List.take_take]

/-! ## The helpers -/

theorem outsideIn_eq_filterMap {α : Type} (s : List α) : outsideIn s =
    (List.range s.length).filterMap fun i => if i % 2 = 0 then s[i / 2]? else s[s.length - 1 - i / 2]? := rfl

theorem length_outsideIn' {α : Type} (s : List α) : (outsideIn s).length = s.length := length_outsideIn s

theorem offendersFilter_eq (o : List (List UInt8)) (k : List ValidatorKey) :
    offendersFilter o k = k.map fun v => if o.contains v.ed then ValidatorKey.null else v := rfl

theorem bs_eq (k : ValidatorKey) : k.bs = k.take 32 := rfl
theorem ed_eq (k : ValidatorKey) : k.ed = (k.drop 32).take 32 := rfl

theorem null_eq : ValidatorKey.null =
    List.replicate 32 0 ++ (2 :: List.replicate 31 0) ++ List.replicate 272 0 := by
  simp only [ValidatorKey.null, nullValidatorKey, keySize, nullEdKey, List.append_assoc,
    List.cons_append, List.replicate_append_replicate]

theorem decodeLE_four (b0 b1 b2 b3 : UInt8) (r : List UInt8) :
    PVM.Num.decodeLE ((b0 :: b1 :: b2 :: b3 :: r).take 4) =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  simp only [List.take_succ_cons, List.take_zero, PVM.Num.decodeLE]; omega

theorem encodeLE_four (i : Nat) : PVM.Num.encodeLE 4 i =
    [UInt8.ofNat (i % 256), UInt8.ofNat (i / 256 % 256), UInt8.ofNat (i / 256 / 256 % 256),
     UInt8.ofNat (i / 256 / 256 / 256 % 256)] := rfl

theorem fallbackKeys_eq (params : Params) (r : List UInt8) (k : List ValidatorKey) :
    fallbackKeys params r k = (List.range params.epochLen).map fun i =>
      (k.getD (PVM.Num.decodeLE ((blake (r ++ PVM.Num.encodeLE 4 i)).take 4) % k.length)
        ValidatorKey.null).bs := rfl

theorem blake_eq (m : List UInt8) : blake m = (Blake2b.hash256 ⟨m.toArray⟩).toList := rfl

/-- $n$, computed without overflow: $(2\mathsf{E} - 1)/|\gamma'_P| + 1$, and 0 if either is 0. -/
theorem maxAttempts_eq (params : Params) (p : List ValidatorKey) :
    maxAttempts params p =
      if p.length = 0 ∨ params.epochLen = 0 then 0 else (2 * params.epochLen - 1) / p.length + 1 := by
  unfold maxAttempts
  by_cases h0 : p.length = 0
  · simp [h0]
  by_cases hE : params.epochLen = 0
  · simp only [hE, Nat.mul_zero, Nat.zero_add, h0, or_true, ↓reduceIte]
    exact Nat.div_eq_of_lt (by omega)
  simp only [h0, hE, or_self, ↓reduceIte]
  have : 2 * params.epochLen + p.length - 1 = (2 * params.epochLen - 1) + p.length := by omega
  rw [this, Nat.add_div_right _ (by omega)]

theorem Xticket_eq : Xticket = [106, 97, 109, 95, 116, 105, 99, 107, 101, 116, 95, 115, 101, 97, 108] := by
  decide +kernel
theorem Xfallback_eq :
    Xfallback = [106, 97, 109, 95, 102, 97, 108, 108, 98, 97, 99, 107, 95, 115, 101, 97, 108] := by
  decide +kernel
theorem Xentropy_eq : Xentropy = [106, 97, 109, 95, 101, 110, 116, 114, 111, 112, 121] := by
  decide +kernel

theorem ticketContext_eq (eta : List UInt8) (a : Nat) :
    ticketContext eta a = Xticket ++ eta ++ [UInt8.ofNat a] := rfl

theorem octetLt_nil_nil : octetLt [] [] = false := rfl
theorem octetLt_cons_cons (x y : UInt8) (xs ys : List UInt8) :
    octetLt (x :: xs) (y :: ys) = (x < y || (x == y && octetLt xs ys)) := rfl

theorem strictlyOrdered_nil : strictlyOrdered [] = true := rfl
theorem strictlyOrdered_single (a : Ticket) : strictlyOrdered [a] = true := rfl
theorem strictlyOrdered_cons_cons (a b : Ticket) (r : List Ticket) :
    strictlyOrdered (a :: b :: r) = (tlt a b && strictlyOrdered (b :: r)) := rfl

/-- The seal and entropy-source conditions, on the header's parts. -/
def sealCheck (params : Params) (c : Crypto) (sealKeys' : SealKeys) (eta3' author : List UInt8)
    (slot : Nat) (unsigned sealSig vrfSig : List UInt8) : Bool :=
  let sealOk := match sealKeys' with
    | .tickets t =>
      match t[slot % params.epochLen]? with
      | some tk => tk.id.toList == c.bsOut sealSig &&
          c.bsVerify author (ticketContext eta3' tk.attempt) unsigned sealSig
      | none => false
    | .keys k =>
      k.getD (slot % params.epochLen) [] == author &&
        c.bsVerify author (Xfallback ++ eta3') unsigned sealSig
  sealOk && c.bsVerify author (Xentropy ++ c.bsOut sealSig) [] vrfSig

theorem sealValid_eq (params : Params) (c : Crypto) (sk : SealKeys) (eta3' author : List UInt8)
    (h : Header) : sealValid params c sk eta3' author h =
      sealCheck params c sk eta3' author h.slot h.encodeUnsigned h.sealSig.toList h.vrfSig.toList := rfl

end Spec.Safrole
