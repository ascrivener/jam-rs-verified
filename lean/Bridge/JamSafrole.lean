import Generated.JamSafrole.Funs
import Bridge.JamCodec
import Bridge.Hash
import JAM.Safrole

/-! # Safrole's Rust types read as jam-lean's, and its Bandersnatch parameters

The bridges map `crates/jam-safrole`'s types to `JAM.SafroleState`, `JAM.SafroleInput`,
`JAM.SafroleOutput` and `JAM.SafroleError` field by field (octet arrays as their octets, integers by
`.val`); each is proved injective.

The Bandersnatch primitives enter through the traits `BsVrf` and `BsRing`. `BsVrfRefines V c` and
`BsRingRefines R c` are the hypotheses on an instance: each method returns, without panicking,
jam-lean's corresponding `JAM.Crypto` field on the same octets. Verification is required only for a
context and message with 300 octets to spare below `usize::MAX` (a real verifier builds vectors
`|ctx| + 156` and `|msg| + 300` long); every call site discharges this guard. Since Rust returns 32-octet outputs,
an instance can satisfy them only for a `c` whose outputs are 32 octets (`BsShape c`);
`bsVrfRefines_model` and `bsRingRefines_model` show both hypotheses satisfiable for every such `c`. -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The octets of an Aeneas `u8` array, as a list (a validator key, a hash). -/
def alist {n : Usize} (a : Std.Array Std.U8 n) : List UInt8 := (ablob a).toList

theorem alist_injective {n : Usize} : Function.Injective (alist (n := n)) := by
  intro a b h
  apply ablob_injective
  have := congrArg (fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray)) h
  simpa [alist, ablob] using this

theorem alist_eq_hashList (h : Std.Array Std.U8 32#usize) : alist h = hashList h := rfl

/-! ## The Bandersnatch parameters -/

/-- The hypothesis on a Rust `BsVrf` instance: verification and output are `c.bsVerify` and `c.bsOut`
    on the same octets, and never panic. -/
def BsVrfRefines {T : Type} (V : jam_safrole.BsVrf T) (c : JAM.Crypto) : Prop :=
  (∀ k x m s : Slice U8, x.val.length + 300 ≤ Usize.max → m.val.length + 300 ≤ Usize.max →
    V.bs_verify k x m s ⦃ b => b = c.bsVerify (sbytes k) (sbytes x) (sbytes m) (sbytes s) ⦄) ∧
  (∀ s : Slice U8, V.bs_output s ⦃ o => alist o = c.bsOut (sbytes s) ⦄)

/-- The hypothesis on a Rust `BsRing` instance value `ring` (which holds, e.g., the parsed SRS): the
    ring root, verification and output are `c.bsRingRoot`, `c.bsRingVerify` and `c.bsRingOut` on the
    same octets, and never panic. -/
def BsRingRefines {T : Type} (R : jam_safrole.BsRing T) (ring : T) (c : JAM.Crypto) : Prop :=
  (∀ ks : Slice (Std.Array U8 32#usize),
    R.ring_root ring ks ⦃ r => bytes r = c.bsRingRoot (ks.val.map alist) ⦄) ∧
  (∀ r x m p : Slice U8, x.val.length + 300 ≤ Usize.max → m.val.length + 300 ≤ Usize.max →
    R.ring_verify ring r x m p ⦃ b => b = c.bsRingVerify (sbytes r) (sbytes x) (sbytes m) (sbytes p) ⦄) ∧
  (∀ p : Slice U8, R.ring_output ring p ⦃ o => alist o = c.bsRingOut (sbytes p) ⦄)

/-- The shape a crypto parameter must have for a Rust instance to refine it: VRF outputs of 32
    octets, and ring roots that fit a `Vec`. -/
def BsShape (c : JAM.Crypto) : Prop :=
  (∀ s, (c.bsOut s).length = 32) ∧ (∀ p, (c.bsRingOut p).length = 32) ∧
  (∀ ks, (c.bsRingRoot ks).length ≤ Usize.max)

/-- The Aeneas `u8`s of a list of octets. -/
def u8l (l : List UInt8) : List U8 := l.map fun x => (⟨BitVec.ofNat 8 x.toNat⟩ : U8)

theorem map_ofNat_u8l (l : List UInt8) : (u8l l).map (fun b => UInt8.ofNat b.val) = l := by
  simp only [u8l, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x _
  show UInt8.ofNat (BitVec.ofNat 8 x.toNat).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt, UInt8.ofNat_toNat]

/-- A 32-octet output as an Aeneas array (when it has 32 octets). -/
def out32 (l : List UInt8) : Result (Std.Array U8 32#usize) :=
  if h : (u8l l).length = (32#usize).val then ok (Std.Array.make 32#usize (u8l l) h) else fail .panic

theorem out32_spec (l : List UInt8) (h : l.length = 32) : out32 l ⦃ o => alist o = l ⦄ := by
  have h' : (u8l l).length = (32#usize).val := by simp [u8l, h]
  simp only [out32, h', _root_.dite_true, WP.spec_ok]
  simp [alist, Std.Array.make, map_ofNat_u8l]

/-- A model `BsVrf` instance computing `c`'s own primitives. -/
def modelVrf (c : JAM.Crypto) : jam_safrole.BsVrf Unit where
  bs_verify k x m s := ok (c.bsVerify (sbytes k) (sbytes x) (sbytes m) (sbytes s))
  bs_output s := out32 (c.bsOut (sbytes s))

/-- A model `BsRing` instance computing `c`'s own primitives. -/
def modelRing (c : JAM.Crypto) : jam_safrole.BsRing Unit where
  ring_root _ ks :=
    let l := u8l (c.bsRingRoot (ks.val.map alist))
    if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic
  ring_verify _ r x m p := ok (c.bsRingVerify (sbytes r) (sbytes x) (sbytes m) (sbytes p))
  ring_output _ p := out32 (c.bsRingOut (sbytes p))

/-- `BsVrfRefines` is satisfiable: for every crypto parameter of the right shape, the model. -/
theorem bsVrfRefines_model (c : JAM.Crypto) (hc : BsShape c) : BsVrfRefines (modelVrf c) c :=
  ⟨fun _ _ _ _ _ _ => by simp [modelVrf, WP.spec_ok], fun s => out32_spec _ (hc.1 _)⟩

/-- `BsRingRefines` is satisfiable: for every crypto parameter of the right shape, the model. -/
theorem bsRingRefines_model (c : JAM.Crypto) (hc : BsShape c) : BsRingRefines (modelRing c) () c := by
  refine ⟨fun ks => ?_, fun _ _ _ _ _ _ => by simp [modelRing, WP.spec_ok], fun p => out32_spec _ (hc.2.1 _)⟩
  have h : (u8l (c.bsRingRoot (ks.val.map alist))).length ≤ Usize.max := by
    simpa [u8l] using hc.2.2 _
  simp only [modelRing, h, _root_.dite_true, WP.spec_ok]
  simp [bytes, alloc.vec.Vec.from_val, map_ofNat_u8l]

/-- A crypto parameter of the right shape exists (all-zero outputs, rejecting verifiers).
    `shapeWitness` only inhabits `BsShape`; the accepting paths are covered by `safrole_real` /
    `seal_valid_real` with the proved instances (the crypto child's instances module, to come). -/
def shapeWitness : JAM.Crypto where
  edVerify _ _ _ := false
  bsOut _ := List.replicate 32 0
  bsRingOut _ := List.replicate 32 0

theorem shapeWitness_shape : BsShape shapeWitness :=
  ⟨fun _ => by simp [shapeWitness], fun _ => by simp [shapeWitness],
   fun _ => by simp [shapeWitness]⟩

/-! ## Safrole's types -/

namespace JamSafrole

open jam_safrole

/-- $\gamma_S$: tickets or fallback keys, constructor by constructor. -/
def sealKeys : SealKeys → JAM.SealKeys
  | .Tickets t => .tickets (t.val.map ticket)
  | .Keys k => .keys (k.val.map alist)

/-- The Safrole state, field by field. -/
def state (s : SafroleState) : JAM.SafroleState where
  tau := s.tau.val
  eta := s.eta.val.map alist
  prev := s.prev.val.map alist
  active := s.active.val.map alist
  pending := s.pending.val.map alist
  staging := s.staging.val.map alist
  accumulator := s.accumulator.val.map ticket
  sealKeys := sealKeys s.seal_keys
  ringRoot := bytes s.ring_root

/-- The transition's input, field by field. -/
def input (i : SafroleInput) : JAM.SafroleInput where
  slot := i.slot.val
  entropy := alist i.entropy
  tickets := i.tickets.val.map ticketProof
  offenders := i.offenders.val.map alist

/-- The markers, field by field. -/
def output (o : SafroleOutput) : JAM.SafroleOutput where
  epochMark := o.epoch_mark.map epochMark
  ticketsMark := o.tickets_mark.map fun t => t.val.map ticket

/-- The errors, constructor by constructor. -/
def error : SafroleError → JAM.SafroleError
  | .BadSlot => .badSlot
  | .UnexpectedTicket => .unexpectedTicket
  | .BadTicketOrder => .badTicketOrder
  | .BadTicketProof => .badTicketProof
  | .BadTicketAttempt => .badTicketAttempt
  | .DuplicateTicket => .duplicateTicket
  | .UselessTicket => .uselessTicket

/-- The transition's result: the posterior state and markers, or the error. -/
def result : core.result.Result (SafroleState × SafroleOutput) SafroleError →
    Except JAM.SafroleError (JAM.SafroleState × JAM.SafroleOutput)
  | .Ok (s, o) => .ok (state s, output o)
  | .Err e => .error (error e)

/-! ### Injectivity -/

theorem vec_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    {v w : alloc.vec.Vec α} (h : v.val.map f = w.val.map f) : v = w :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hf h)

theorem sealKeys_injective : Function.Injective sealKeys := by
  intro a b h
  cases a <;> cases b <;> simp only [sealKeys, reduceCtorEq, JAM.SealKeys.tickets.injEq,
    JAM.SealKeys.keys.injEq] at h
  · rw [vec_map_injective ticket_injective h]
  · rw [vec_map_injective alist_injective h]

theorem state_injective : Function.Injective state := by
  rintro ⟨_, e1, _, _, _, _, _, _, _⟩ ⟨_, e2, _, _, _, _, _, _, _⟩ h
  simp only [state, JAM.SafroleState.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have he : e1 = e2 := Std.Array.ext _ _ (List.map_injective_iff.mpr alist_injective h2)
  rw [he, scalar_val_injective h1, vec_map_injective alist_injective h3,
    vec_map_injective alist_injective h4, vec_map_injective alist_injective h5,
    vec_map_injective alist_injective h6, vec_map_injective ticket_injective h7,
    sealKeys_injective h8, bytes_injective h9]

theorem input_injective : Function.Injective input := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [input, JAM.SafroleInput.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [scalar_val_injective h1, alist_injective h2, vec_map_injective ticketProof_injective h3,
    vec_map_injective alist_injective h4]

theorem output_injective : Function.Injective output := by
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  simp only [output, JAM.SafroleOutput.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Option.map_injective epochMark_injective h1,
    Option.map_injective (fun _ _ e => vec_map_injective ticket_injective e) h2]

theorem error_injective : Function.Injective error := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [error] at h)

theorem result_injective : Function.Injective result := by
  intro a b h
  rcases a with ⟨s1, o1⟩ | e1 <;> rcases b with ⟨s2, o2⟩ | e2 <;>
    simp only [result, Except.ok.injEq, Except.error.injEq, reduceCtorEq, Prod.mk.injEq] at h
  · rw [state_injective h.1, output_injective h.2]
  · rw [error_injective h]

end JamSafrole

end Bridge
