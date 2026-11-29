import JAM.Account

/-! # Characterisations of jam-lean's service accounts (GP v0.8.1 §9)

The refinement proofs in `Refines/JamAccount.lean` use only the lemmas here, never jam-lean's
definitions in `JAM/Account.lean` directly. Each lemma is a paper-level statement of what the
function computes. -/

namespace Spec.Account

open JAM JAM.ServiceAccount

/-- The state-key hash: the first 27 octets of $\mathcal{H}(\mathbf{x})$. -/
theorem stateKeyHash_eq (x : List UInt8) :
    stateKeyHash x = ((Blake2b.hash256 ⟨x.toArray⟩).toList).take 27 := rfl

/-- $C(s, \mathcal{E}_4(2^{32}-1) \frown \mathbf{k})$'s hash part. -/
theorem storageKey_eq (k : List UInt8) :
    storageKey k = stateKeyHash (Codec.fixed 4 (2 ^ 32 - 1) ++ k) := rfl

/-- $C(s, \mathcal{E}_4(z) \frown h)$'s hash part. -/
theorem requestKey_eq (h : List UInt8) (z : Nat) :
    requestKey h z = stateKeyHash (Codec.fixed 4 z ++ h) := rfl

/-- $\mathcal{E}(\updownarrow[\mathcal{E}_4(x) \mid x \leftarrow \mathbf{t}])$: the length, then each timeslot in 4 octets. -/
theorem encodeSlots_eq (t : List Nat) :
    encodeSlots t = Codec.nat t.length ++ (t.map (Codec.fixed 4)).flatten := rfl

/-- The request-history decoder: a length octet $c \le 3$ followed by exactly $c$ 4-octet
    little-endian timeslots; anything else is not a history. -/
theorem decodeSlots_eq (v : List UInt8) :
    decodeSlots v = match v with
      | [] => none
      | c :: _ =>
        if v.length = 1 + 4 * c.toNat ∧ c.toNat ≤ 3 then
          some ((List.range c.toNat).map fun i => PVM.Num.decodeLE ((v.drop (1 + 4 * i)).take 4))
        else none := by
  rcases v with _ | ⟨c, _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ |
    ⟨b3, _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨e, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    by_cases h : c = 0
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => h (UInt8.toNat_inj.mp (by simp; omega)))]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    by_cases h : c = 1
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => h (UInt8.toNat_inj.mp (by simp; omega)))]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    by_cases h : c = 2
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => h (UInt8.toNat_inj.mp (by simp; omega)))]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => by omega)]
  · simp only [decodeSlots, List.length_cons, List.length_nil]
    by_cases h : c = 3
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, _⟩ => h (UInt8.toNat_inj.mp (by simp; omega)))]
  · have hc := c.toNat_lt
    simp only [decodeSlots, List.length_cons]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, h2⟩ => by omega)]

/-- $\mathbf{s}[\mathbf{k}]$: the `entries` value under $\mathbf{k}$'s state key. -/
theorem storageGet_eq (a : ServiceAccount) (k : List UInt8) :
    a.storageGet k = a.entries.get? (storageKey k) := rfl

/-- The footprint $(a_i, a_o)$ once the old value under $\mathbf{k}$, if any, is taken out (GP eq.
    `deposits`, natural subtraction). -/
def writeBase (a : ServiceAccount) (k : List UInt8) : Nat × Nat :=
  match a.entries.get? (storageKey k) with
  | some old => (a.items - 1, a.octets - (34 + k.length + old.length))
  | none => (a.items, a.octets)

/-- $\Omega_W$'s account change: an empty $\mathbf{v}$ removes $\mathbf{k}$; otherwise $\mathbf{k}$ is set to
    $\mathbf{v}$, with $a_i$, $a_o$ changed by exactly the change to GP eq. `deposits`' sums. -/
theorem storageWrite_eq (a : ServiceAccount) (k v : List UInt8) :
    a.storageWrite k v =
      if v.length = 0 then
        { a with entries := a.entries.erase (storageKey k), items := (writeBase a k).1,
                 octets := (writeBase a k).2 }
      else
        { a with entries := a.entries.insert (storageKey k) v, items := (writeBase a k).1 + 1,
                 octets := (writeBase a k).2 + (34 + k.length + v.length) } := by
  unfold storageWrite writeBase
  simp only [storageGet]
  split <;> rfl

/-- $\mathbf{l}[h, z]$: none for $z \notin \preimagelen$, else the decoded `entries` value. -/
theorem requestGet_eq (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    a.requestGet h z =
      if z < 2 ^ 32 - 2 then (a.entries.get? (requestKey h z)).bind decodeSlots else none := rfl

/-- Setting $\mathbf{l}[h, z]$: a new request adds 2 items and $81 + z$ octets. -/
theorem requestSet_eq (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    a.requestSet h z t =
      { a with entries := a.entries.insert (requestKey h z) (encodeSlots t),
               items := if (a.requestGet h z).isSome then a.items else a.items + 2,
               octets := if (a.requestGet h z).isSome then a.octets else a.octets + (81 + z) } := by
  unfold requestSet
  cases hr : a.requestGet h z <;> simp

/-- Erasing $\mathbf{l}[h, z]$: if present, removes it, 2 items and $81 + z$ octets; else nothing. -/
theorem requestErase_eq (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    a.requestErase h z =
      if (a.requestGet h z).isSome then
        { a with entries := a.entries.erase (requestKey h z), items := a.items - 2,
                 octets := a.octets - (81 + z) }
      else a := by
  unfold requestErase
  cases hr : a.requestGet h z <;> simp

/-- $a_t = \max(0, \mathsf{B}_S + \mathsf{B}_I a_i + \mathsf{B}_L a_o - f)$ with
    $\mathsf{B}_S = 100$, $\mathsf{B}_I = 10$, $\mathsf{B}_L = 1$. -/
theorem minBalance_eq (a : ServiceAccount) :
    a.minBalance = 100 + 10 * a.items + 1 * a.octets - a.gratis := rfl

/-- $I(\mathbf{l}, t)$ for histories of length 0–3; longer ones are not available (jam-lean note A45). -/
theorem availableAt_eq (l : List Nat) (t : Nat) :
    availableAt l t =
      if l.length = 1 then decide (l[0]! ≤ t)
      else if l.length = 2 then decide (l[0]! ≤ t) && decide (t < l[1]!)
      else if l.length = 3 then (decide (l[0]! ≤ t) && decide (t < l[1]!)) || decide (l[2]! ≤ t)
      else false := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;> simp [availableAt]

/-- $\Lambda(a, t, h)$: the preimage of $h$, if its request (at the preimage's length) is available at $t$. -/
theorem historicalLookup_eq (a : ServiceAccount) (t : Nat) (h : List UInt8) :
    a.historicalLookup t h =
      match a.preimages.get? h with
      | none => none
      | some p =>
        match a.requestGet h p.length with
        | none => none
        | some l => if availableAt l t then some p else none := by
  unfold historicalLookup
  cases hp : a.preimages.get? h with
  | none => rfl
  | some p =>
    show (a.requestGet h p.length).bind (fun l => if availableAt l t then some p else none) = _
    cases hr : a.requestGet h p.length <;> simp [hr]

/-- The effective supervisor (GP v0.8.1 eq. `effectivesupervisor`). -/
theorem effectiveSupervisor_eq (d : Accounts) (s : Nat) :
    effectiveSupervisor d s =
      match d.get? s with
      | none => s
      | some a =>
        match d.get? a.supervisor with
        | some su => if su.created = a.supervisorCreated then a.supervisor else s
        | none => s := rfl

end Spec.Account
