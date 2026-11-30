import Spec.BlockImport

/-! # Validator statistics stay bounded (StatsBound)

π_V accumulates within an epoch and is reset when the epoch changes; π_L is the previous epoch's π_V†.
Each block adds a bounded amount to each counter (`StatInc`), and the timeslot strictly increases, so
a counter of π_V is at most `(τ % E + 1)` blocks' worth and one of π_L at most `(E + 1)` blocks' worth
(`RecBound`). `validatorStats_bound` proves the bound is preserved by jam-lean's `validatorStats`. -/

namespace Spec.BlockStats

open JAM

/-- A validator record's counters are at most `n` blocks' worth: per block, one block, `mt` tickets,
    256 preimages of 2^25 octets in all, one guarantee and one assurance. -/
structure RecBound (mt n : Nat) (r : ValidatorRecord) : Prop where
  blocks : r.blocks ≤ n
  tickets : r.tickets ≤ n * mt
  preimages : r.preimages ≤ n * 256
  preimagesSize : r.preimagesSize ≤ n * 2 ^ 25
  guarantees : r.guarantees ≤ n
  assurances : r.assurances ≤ n

theorem RecBound.mono {mt n m : Nat} {r : ValidatorRecord} (h : RecBound mt n r) (hnm : n ≤ m) :
    RecBound mt m r :=
  ⟨by have := h.1; omega, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hnm),
   Nat.le_trans h.3 (Nat.mul_le_mul_right _ hnm), Nat.le_trans h.4 (Nat.mul_le_mul_right _ hnm),
   by have := h.5; omega, by have := h.6; omega⟩

theorem recBound_default (mt n : Nat) : RecBound mt n {} := ⟨Nat.zero_le _, Nat.zero_le _,
  Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- What one block may add (the checks of Safrole and the preimage transition). -/
structure StatInc (mt : Nat) (i : ValidatorStatsInput) : Prop where
  slot : i.priorSlot < i.slot
  tickets : i.ticketCount ≤ mt
  preimages : i.preimages.length ≤ 256
  preimagesSize : (i.preimages.map (·.2.length)).sum ≤ 2 ^ 25

/-- Within an epoch the position in the epoch strictly increases (also for `E = 0`, where Lean's
    `τ / 0 = 0` keeps every slot in one epoch and `τ % 0 = τ`). -/
theorem mod_lt_of_same_epoch {E a b : Nat} (hab : a < b) (he : a / E = b / E) : a % E < b % E := by
  have h1 := Nat.div_add_mod a E
  have h2 := Nat.div_add_mod b E
  rw [he] at h1
  omega

/-- If the epoch changes, `E > 0`. -/
theorem epoch_pos_of_change {E a b : Nat} (he : a / E ≠ b / E) : 0 < E := by
  rcases Nat.eq_zero_or_pos E with h | h
  · subst h; simp at he
  · exact h

theorem getD_prop {α : Type} (P : α → Prop) (l : List α) (v : Nat) (d : α) (hl : ∀ x ∈ l, P x)
    (hd : P d) : P (l.getD v d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[v]? with
  | none => exact hd
  | some x => exact hl x (List.mem_of_getElem? h)

/-- The bound with assurances allowed one more (π_V† before the reset). -/
def DagBound (mt n : Nat) (r : ValidatorRecord) : Prop :=
  r.blocks ≤ n ∧ r.tickets ≤ n * mt ∧ r.preimages ≤ n * 256 ∧ r.preimagesSize ≤ n * 2 ^ 25 ∧
    r.guarantees ≤ n ∧ r.assurances ≤ n + 1

set_option maxRecDepth 8192 in
/-- **`validatorStats` preserves the bound.** -/
theorem validatorStats_bound (params : Params) (curr last : List ValidatorRecord)
    (i : ValidatorStatsInput) (mt : Nat) (hi : StatInc mt i)
    (hc : ∀ r ∈ curr, RecBound mt (i.priorSlot % params.epochLen + 1) r)
    (hl : ∀ r ∈ last, RecBound mt (params.epochLen + 1) r) :
    (∀ r ∈ (validatorStats params curr last i).1, RecBound mt (i.slot % params.epochLen + 1) r) ∧
    (∀ r ∈ (validatorStats params curr last i).2, RecBound mt (params.epochLen + 1) r) := by
  -- π_V†: one assurance more.
  have hdag : ∀ r ∈ curr.mapIdx (fun v r =>
      { r with assurances := r.assurances + if i.assurers.contains v then 1 else 0 }),
      DagBound mt (i.priorSlot % params.epochLen + 1) r := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_mapIdx.mp hr
    have h := hc _ (List.getElem_mem hv)
    refine ⟨h.1, h.2, h.3, h.4, h.5, ?_⟩
    have := h.6
    dsimp only
    split <;> omega
  -- One block's increments on a record bounded by `n` (assurances by `a`).
  have hstep : ∀ (n : Nat) (r : ValidatorRecord) (a : Prop) [Decidable a] (g : Bool),
      r.blocks ≤ n → r.tickets ≤ n * mt → r.preimages ≤ n * 256 → r.preimagesSize ≤ n * 2 ^ 25 →
      r.guarantees ≤ n → r.assurances ≤ n + 1 →
      RecBound mt (n + 1) { r with
        blocks := r.blocks + if a then 1 else 0
        tickets := r.tickets + if a then i.ticketCount else 0
        preimages := r.preimages + if a then i.preimages.length else 0
        preimagesSize := r.preimagesSize + if a then (i.preimages.map (·.2.length)).sum else 0
        guarantees := r.guarantees + if g then 1 else 0 } := by
    intro n r a _ g h1 h2 h3 h4 h5 h6
    have t := hi.tickets
    have p := hi.preimages
    have q := hi.preimagesSize
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · clear h4 q; split <;> omega
    · clear h4 q; rw [Nat.add_mul, Nat.one_mul]; split <;> omega
    · clear h4 q; rw [Nat.add_mul, Nat.one_mul]; split <;> omega
    · rw [Nat.add_mul, Nat.one_mul]
      generalize (2:Nat) ^ 25 = K at *
      split <;> omega
    · clear h4 q; split <;> omega
    · clear h4 q; omega
  unfold validatorStats
  by_cases he : i.priorSlot / params.epochLen = i.slot / params.epochLen
  · simp only [he, ↓reduceIte]
    have hlt := mod_lt_of_same_epoch hi.slot he
    refine ⟨?_, hl⟩
    intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    have hd := getD_prop (DagBound mt (i.priorSlot % params.epochLen + 1)) _ v {} hdag
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    exact (hstep _ _ _ _ h1 h2 h3 h4 h5 h6).mono (by omega)
  · simp only [he, ↓reduceIte]
    have hE := epoch_pos_of_change he
    have hm := Nat.mod_lt i.priorSlot hE
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      have hd := getD_prop (fun r : ValidatorRecord => r = {}) (List.replicate i.activeEd.length {})
        v {} (fun x hx => List.eq_of_mem_replicate hx) rfl
      rw [hd]
      exact (hstep 0 {} _ _ (Nat.zero_le _) (by simp) (by simp) (by simp) (Nat.zero_le _)
        (Nat.zero_le _)).mono (by omega)
    · intro r hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdag r hr
      exact ⟨by omega, Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)),
        Nat.le_trans h3 (Nat.mul_le_mul_right _ (by omega)),
        Nat.le_trans h4 (Nat.mul_le_mul_right _ (by omega)), by omega, by omega⟩

open Spec.BlockImport

theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : x.bind f = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem bind_ok' {ε α β} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := bind_ok h

theorem mapError_ok {ε ε' α} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

theorem afterGuarantees_ok {params σ B pre σ' t}
    (h : afterGuarantees params σ B pre = .ok (σ', t)) :
    (∃ ps accs, preimages σ.accounts ps (B.extrinsic.preimages.map fun p => (p.requester, p.blob.toList))
        B.header.slot = .ok accs) ∧
    σ'.tau = B.header.slot ∧
    (σ'.valStats, σ'.valStatsLast) = validatorStats params σ.valStats σ.valStatsLast
      { priorSlot := σ.tau, slot := B.header.slot, author := B.header.authorIndex,
        ticketCount := B.extrinsic.tickets.length,
        preimages := B.extrinsic.preimages.map fun p => (p.requester, p.blob.toList),
        assurers := B.extrinsic.assurances.map (·.assurer),
        activeEd := pre.saf'.active.map ValidatorKey.ed, reporters := pre.gOut.reporters } := by
  unfold afterGuarantees at h
  obtain ⟨acc, -, h⟩ := bind_ok' h
  obtain ⟨accs, hp, h⟩ := bind_ok' h
  split at h
  rename_i vs vl hv
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨⟨_, _, mapError_ok hp⟩, rfl, hv.symm⟩

theorem safroleStage_ok {params c σ B dOut saf'} (h : safroleStage params c σ B dOut = .ok saf') :
    ∃ r, safrole params c σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
        tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList } = .ok r := by
  unfold safroleStage at h
  obtain ⟨r, hr, -⟩ := bind_ok' h
  cases hs : safrole params c σ.safrole _ with
  | error e => rw [hs] at hr; cases hr
  | ok r' => exact ⟨r', rfl⟩

theorem safrole_ok_slot {params c s i r} (h : safrole params c s i = .ok r) : s.tau < i.slot := by
  rcases Nat.lt_or_ge s.tau i.slot with h' | h'
  · exact h'
  · unfold safrole at h
    simp [h', bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
theorem safrole_ok_tickets {params c s i r} (h : safrole params c s i = .ok r) :
    i.tickets.length ≤ params.maxBlockTickets := by
  have hs := safrole_ok_slot h
  rcases Nat.lt_or_ge params.maxBlockTickets i.tickets.length with h' | h'
  · exfalso
    have hb : (if i.slot % params.epochLen < params.epochTailStart then params.maxBlockTickets else 0)
        < i.tickets.length := by split <;> omega
    unfold safrole at h
    simp [Nat.not_le.mpr hs, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · exact h'
theorem preimages_ok {prior post xs slot r} (h : preimages prior post xs slot = .ok r) :
    xs.length ≤ 256 ∧ (xs.map (·.2.length)).sum ≤ 2 ^ 25 := by
  unfold preimages at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  simp only [Constants.Cmaxxtpreimageslen, Constants.Cmaxxtpreimagesdatasize] at h1 h2
  constructor <;> omega

theorem throughGuarantees_safrole {params c chain σ B pre}
    (h : throughGuarantees params c chain σ B = .ok pre) :
    ∃ (dOut : DisputesOutput) (r : SafroleState × SafroleOutput), safrole params c σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
        tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList } = .ok r := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := bind_ok' h
  obtain ⟨dOut, -, h⟩ := bind_ok' h
  obtain ⟨saf', hs, -⟩ := bind_ok' h
  obtain ⟨r, hr⟩ := safroleStage_ok hs
  exact ⟨dOut, r, hr⟩

/-- **StatsBound**: every counter of π_V is at most `τ % E + 1` blocks' worth, and every counter of π_L
    at most `E + 1` blocks' worth (`RecBound`, with `maxBlockTickets` tickets per block). -/
def StatsBound (params : Params) (σ : State) : Prop :=
  (∀ r ∈ σ.valStats, RecBound params.maxBlockTickets (σ.tau % params.epochLen + 1) r) ∧
    (∀ r ∈ σ.valStatsLast, RecBound params.maxBlockTickets (params.epochLen + 1) r)

/-- **Block import preserves StatsBound.** -/
theorem statsBound_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hs : StatsBound params σ) : StatsBound params σ' := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, hafter⟩ := bind_ok h
  obtain ⟨_, _, hsaf⟩ := throughGuarantees_safrole hpre
  obtain ⟨⟨_, _, hp⟩, htau, hv⟩ := afterGuarantees_ok hafter
  have hslot : σ.tau < B.header.slot := safrole_ok_slot hsaf
  have htk := safrole_ok_tickets hsaf
  have hpi := preimages_ok hp
  have hinc : StatInc params.maxBlockTickets
      { priorSlot := σ.tau, slot := B.header.slot, author := B.header.authorIndex,
        ticketCount := B.extrinsic.tickets.length,
        preimages := B.extrinsic.preimages.map fun p => (p.requester, p.blob.toList),
        assurers := B.extrinsic.assurances.map (·.assurer),
        activeEd := pre.saf'.active.map ValidatorKey.ed, reporters := pre.gOut.reporters } :=
    ⟨hslot, htk, hpi.1, hpi.2⟩
  have hb := validatorStats_bound params σ.valStats σ.valStatsLast _ _ hinc hs.1 hs.2
  rw [← hv] at hb
  rw [StatsBound, htau]
  exact hb

/-- StatsBound holds when every record is zero (e.g. at genesis). -/
theorem statsBound_of_zero (params : Params) (σ : State) (h1 : ∀ r ∈ σ.valStats, r = {})
    (h2 : ∀ r ∈ σ.valStatsLast, r = {}) : StatsBound params σ :=
  ⟨fun r hr => h1 r hr ▸ recBound_default _ _, fun r hr => h2 r hr ▸ recBound_default _ _⟩

/-- A bounded record fits u64 when at most `2^32` blocks' worth and `mt < 2^32`. -/
theorem RecBound.lt_u64 {mt n : Nat} {r : ValidatorRecord} (h : RecBound mt n r) (hn : n ≤ 2 ^ 32)
    (hmt : mt < 2 ^ 32) :
    r.blocks < 2 ^ 64 ∧ r.tickets < 2 ^ 64 ∧ r.preimages < 2 ^ 64 ∧ r.preimagesSize < 2 ^ 64 ∧
      r.guarantees < 2 ^ 64 ∧ r.assurances < 2 ^ 64 := by
  have k1 : n * mt < 2 ^ 64 := by
    calc n * mt ≤ 2 ^ 32 * mt := Nat.mul_le_mul_right _ hn
      _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hmt (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have k2 : n * 256 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide)
  have k3 : n * 2 ^ 25 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide)
  have k0 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  exact ⟨Nat.lt_of_le_of_lt h.1 k0, Nat.lt_of_le_of_lt h.2 k1, Nat.lt_of_le_of_lt h.3 k2,
    Nat.lt_of_le_of_lt h.4 k3, Nat.lt_of_le_of_lt h.5 k0, Nat.lt_of_le_of_lt h.6 k0⟩

end Spec.BlockStats
