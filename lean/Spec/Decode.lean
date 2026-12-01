import JAM.Block
import Spec.ByteArray

/-! # Characterisation lemmas for jam-lean's decoder (`JAM/Decode.lean`, `JAM/Block.lean`)

jam-lean's `Decoder` reads a term from a `ByteArray` at a position, or fails with a message. The
refinement proofs (`Refines/JamCodec/Decode.lean`) compare only acceptance, value and the position
after the term, not the message, through `at? d b pos`: `d` run at offset `pos`, with the error
forgotten. They use jam-lean's decoders only through the lemmas here. -/

namespace Spec.Decode

open JAM JAM.Decoder

/-- `d` run on `b` at offset `pos`: the term and the offset after it, or `none` when `d` fails. -/
def at? {α : Type} (d : Decoder α) (b : ByteArray) (pos : Nat) : Option (α × Nat) :=
  match StateT.run (ReaderT.run d b) pos with
  | .ok r => some r
  | .error _ => none

attribute [local simp] at? ReaderT.run StateT.run bind ReaderT.bind StateT.bind read readThe
  MonadReaderOf.read ReaderT.read get getThe MonadStateOf.get StateT.get set StateT.set pure ReaderT.pure
  StateT.pure Except.bind Except.pure MonadState.get MonadStateOf.set liftM monadLift MonadLift.monadLift
  StateT.lift fail throw throwThe MonadExceptOf.throw ReaderT.instMonadExceptOf

/-- `Decoder.run d b` accepts exactly when `d` reads a term from offset 0 that ends at the end of `b`. -/
theorem run_toOption {α : Type} (d : Decoder α) (b : ByteArray) :
    (Decoder.run d b).toOption =
      match at? d b 0 with
      | some (x, p) => if p = b.size then some x else none
      | none => none := by
  unfold Decoder.run at?
  rcases h : StateT.run (ReaderT.run d b) 0 with e | ⟨x, p⟩
  · simp [bind, Except.bind, Except.toOption]
  · by_cases hp : p = b.size
    · simp [hp, bind, Except.bind, Except.toOption, pure, Except.pure]
    · simp [hp, bind, Except.bind, Except.toOption, throw, throwThe, MonadExceptOf.throw]

theorem at?_pure {α : Type} (x : α) (b : ByteArray) (pos : Nat) :
    at? (pure x : Decoder α) b pos = some (x, pos) := rfl

theorem at?_bind {α β : Type} (d : Decoder α) (f : α → Decoder β) (b : ByteArray) (pos : Nat) :
    at? (d >>= f) b pos = (at? d b pos).bind (fun r => at? (f r.1) b r.2) := by
  unfold at?
  show (match (StateT.run (ReaderT.run d b) pos >>= fun r => StateT.run (ReaderT.run (f r.1) b) r.2) with
    | .ok r => some r | .error _ => none) = _
  rcases StateT.run (ReaderT.run d b) pos with e | r <;> rfl

theorem at?_fail {α : Type} (m : String) (b : ByteArray) (pos : Nat) :
    at? (Decoder.fail m : Decoder α) b pos = none := rfl

theorem at?_bytes (n : Nat) (b : ByteArray) (pos : Nat) :
    at? (bytes n) b pos = if pos + n ≤ b.size then some (b.extract pos (pos + n), pos + n) else none := by
  by_cases h : pos + n ≤ b.size <;> simp [bytes, h]

theorem at?_byte (b : ByteArray) (pos : Nat) :
    at? byte b pos = if h : pos + 1 ≤ b.size then some (b[pos], pos + 1) else none := by
  by_cases h : pos + 1 ≤ b.size <;> simp [byte, h]

theorem at?_fixed (l : Nat) (b : ByteArray) (pos : Nat) :
    at? (fixed l) b pos =
      if pos + l ≤ b.size then some (PVM.Num.decodeLE (b.extract pos (pos + l)).toList, pos + l)
      else none := by
  unfold fixed; rw [at?_bind, at?_bytes]; split <;> rfl

theorem at?_nat (b : ByteArray) (pos : Nat) : at? nat b pos = PVM.Blob.decodeNat? b pos := by
  rcases h : PVM.Blob.decodeNat? b pos with _ | ⟨x, p⟩ <;> simp [nat, h]

theorem at?_seqN_zero {α : Type} (d : Decoder α) (b : ByteArray) (pos : Nat) :
    at? (seqN 0 d) b pos = some ([], pos) := rfl

/-- `(List.range n).mapM` of a function that ignores its argument depends only on `n`. -/
private theorem mapM_const {α : Type} (d : Decoder α) (l : List Nat) :
    l.mapM (fun _ => d) = (List.replicate l.length ()).mapM (fun _ => d) := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [List.mapM_cons, List.length_cons, List.replicate_succ, ih]

theorem at?_seqN_succ {α : Type} (k : Nat) (d : Decoder α) (b : ByteArray) (pos : Nat) :
    at? (seqN (k + 1) d) b pos =
      (at? d b pos).bind (fun r => (at? (seqN k d) b r.2).map (fun s => (r.1 :: s.1, s.2))) := by
  unfold seqN
  rw [mapM_const, mapM_const, List.length_range, List.length_range, List.replicate_succ,
    List.mapM_cons, at?_bind]
  congr 1; funext r
  rw [at?_bind]
  rcases at? (List.mapM (fun _ => d) (List.replicate k ())) b r.2 with _ | ⟨s, q⟩ <;> rfl

/-- $\updownarrow$ prefix: the length must not exceed the octets left. -/
theorem at?_varSeq {α : Type} (d : Decoder α) (b : ByteArray) (pos : Nat) :
    at? (varSeq d) b pos =
      (PVM.Blob.decodeNat? b pos).bind (fun r =>
        if r.1 > b.size - r.2 then none else at? (seqN r.1 d) b r.2) := by
  rcases h : PVM.Blob.decodeNat? b pos with _ | ⟨n, p⟩
  · simp [varSeq, nat, h]
  · by_cases hn : n > b.size - p
    · simp [varSeq, nat, remaining, h, hn]
    · simp [varSeq, nat, remaining, h, hn]

theorem at?_opt {α : Type} (d : Decoder α) (b : ByteArray) (pos : Nat) :
    at? (opt d) b pos =
      (at? byte b pos).bind (fun r =>
        if r.1 = 0 then some (none, r.2)
        else if r.1 = 1 then (at? d b r.2).map (fun s => (some s.1, s.2))
        else none) := by
  by_cases h : pos + 1 ≤ b.size
  · by_cases h0 : b[pos] = 0
    · simp [opt, byte, h, h0]
    · by_cases h1 : b[pos] = 1
      · simp [opt, byte, h, h1]
        rcases d b (pos + 1) with _ | ⟨x, q⟩ <;> rfl
      · simp [opt, byte, h, h0, h1]
  · simp [opt, byte, h]

/-! ## Header terms (`JAM/Block.lean`) -/

theorem at?_ticket (b : ByteArray) (pos : Nat) :
    at? Ticket.decode b pos =
      (at? (bytes 32) b pos).bind (fun r =>
        (at? (fixed 1) b r.2).map (fun s => ({ id := r.1, attempt := s.1 }, s.2))) := by
  simp only [Ticket.decode, hashSize, at?_bind, at?_pure]
  rcases at? (bytes 32) b pos with _ | ⟨i, p⟩
  · rfl
  · simp only [Option.bind_some]
    rcases at? (fixed 1) b p with _ | ⟨e, q⟩ <;> rfl

/-- A validator's key pair in the epoch marker. -/
def keyPair : Decoder (Hash × Hash) := do return (← bytes keySize, ← bytes keySize)

theorem at?_keyPair (b : ByteArray) (pos : Nat) :
    at? keyPair b pos =
      (at? (bytes 32) b pos).bind (fun r =>
        (at? (bytes 32) b r.2).map (fun s => ((r.1, s.1), s.2))) := by
  simp only [keyPair, keySize, at?_bind, at?_pure]
  rcases at? (bytes 32) b pos with _ | ⟨i, p⟩
  · rfl
  · simp only [Option.bind_some]
    rcases at? (bytes 32) b p with _ | ⟨e, q⟩ <;> rfl

theorem at?_epochMark (b : ByteArray) (pos : Nat) :
    at? decodeEpochMark b pos =
      (PVM.Blob.decodeNat? b pos).bind (fun r =>
        if r.1 = 0 then some (none, r.2)
        else if r.1 = 1 then
          (at? (bytes 32) b r.2).bind (fun r1 =>
            (at? (bytes 32) b r1.2).bind (fun r2 =>
              (at? (varSeq keyPair) b r2.2).map (fun r3 =>
                (some { entropy := r1.1, ticketsEntropy := r2.1, validators := r3.1 }, r3.2))))
        else none) := by
  unfold decodeEpochMark
  rw [at?_bind, at?_nat]
  congr 1; funext r
  rcases r with ⟨k, p⟩
  by_cases h0 : k = 0
  · subst h0; rfl
  by_cases h1 : k = 1
  · subst h1
    simp only [hashSize, at?_bind, at?_pure, show ((1 : Nat) = 0) = False by decide, ite_false, ite_true]
    rcases at? (bytes 32) b p with _ | ⟨e, p1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases at? (bytes 32) b p1 with _ | ⟨t, p2⟩
      · rfl
      · simp only [Option.bind_some]
        show (at? (varSeq keyPair) b p2).bind _ = _
        rcases at? (varSeq keyPair) b p2 with _ | ⟨v, p3⟩ <;> rfl
  · simp only [h0, h1, ite_false]
    match k, h0, h1 with
    | k + 2, _, _ => rfl

set_option maxHeartbeats 2000000 in
/-- $\mathcal{E}^{-1}$ for $\mathbf{H}$, field by field in the order of $\mathcal{E}(\mathbf{H})$. -/
theorem at?_header (p : Params) (b : ByteArray) (pos : Nat) :
    at? (Header.decode p) b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (bytes 32) b r1.2).bind fun r2 =>
      (at? (bytes 32) b r2.2).bind fun r3 =>
      (at? (fixed 4) b r3.2).bind fun r4 =>
      (at? decodeEpochMark b r4.2).bind fun r5 =>
      (at? (opt (seqN p.epochLen Ticket.decode)) b r5.2).bind fun r6 =>
      (at? (fixed 2) b r6.2).bind fun r7 =>
      (at? (bytes 96) b r7.2).bind fun r8 =>
      (at? (varSeq (bytes 32)) b r8.2).bind fun r9 =>
      (at? (bytes 96) b r9.2).map fun r10 =>
        ({ parent := r1.1, priorStateRoot := r2.1, extrinsicHash := r3.1, slot := r4.1,
           epochMark := r5.1, winnersMark := r6.1, authorIndex := r7.1, vrfSig := r8.1,
           offendersMark := r9.1, sealSig := r10.1 }, r10.2) := by
  simp only [Header.decode, hashSize, keySize, bsSigSize, at?_bind, at?_pure]
  rcases at? (bytes 32) b pos with _ | ⟨x1, p1⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (bytes 32) b p1 with _ | ⟨x2, p2⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (bytes 32) b p2 with _ | ⟨x3, p3⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (fixed 4) b p3 with _ | ⟨x4, p4⟩; · rfl
  simp only [Option.bind_some]
  rcases at? decodeEpochMark b p4 with _ | ⟨x5, p5⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (opt (seqN p.epochLen Ticket.decode)) b p5 with _ | ⟨x6, p6⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (fixed 2) b p6 with _ | ⟨x7, p7⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (bytes 96) b p7 with _ | ⟨x8, p8⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (varSeq (bytes 32)) b p8 with _ | ⟨x9, p9⟩; · rfl
  simp only [Option.bind_some]
  rcases at? (bytes 96) b p9 with _ | ⟨x10, p10⟩ <;> rfl

/-! ## Decode then encode: lengths

A term read from `b` at `pos` ending at `q` encodes to exactly `q - pos` octets. Every decoder here
is canonical (`decodeNat?` checks its octets against `encodeNat`), so nothing read is shortened by
re-encoding. Used to bound a decoded term's encoding by the input's length. -/

/-- `d` reads exactly as many octets as `e` writes for the value it read. -/
def EncLen {α : Type} (d : Decoder α) (e : α → List UInt8) : Prop :=
  ∀ b pos x q, at? d b pos = some (x, q) → (e x).length + pos = q

theorem length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [Spec.toList_eq_data, Array.length_toList]; rfl

theorem length_encodeLE (l x : Nat) : (PVM.Num.encodeLE l x).length = l := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp [PVM.Num.encodeLE, ih]

theorem decodeNat?_length {b : ByteArray} {pos x q : Nat}
    (h : PVM.Blob.decodeNat? b pos = some (x, q)) : (PVM.Blob.encodeNat x).length + pos = q := by
  unfold PVM.Blob.decodeNat? at h
  cases hb : b[pos]? with
  | none => simp [hb] at h
  | some c =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    all_goals
      obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨enc, henc, h⟩ := Option.bind_eq_some_iff.mp h
      unfold PVM.Blob.slice? at henc
      split at henc
      · split at h
        · rename_i heq
          simp only [Option.some.injEq, Prod.mk.injEq] at henc h
          obtain ⟨rfl, rfl⟩ := h
          rw [beq_iff_eq.mp heq, ← henc]
          simp only [length_toList, ByteArray.size_extract]
          omega
        · simp at h
      · simp at henc

theorem encLen_bytes (n : Nat) : EncLen (bytes n) JAM.Codec.blob := by
  intro b pos x q h
  rw [at?_bytes] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [JAM.Codec.blob, length_toList, ByteArray.size_extract]; omega
  · simp at h

theorem encLen_fixed (l : Nat) : EncLen (fixed l) (JAM.Codec.fixed l) := by
  intro b pos x q h
  rw [at?_fixed] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [JAM.Codec.fixed, length_encodeLE]; omega
  · simp at h

theorem encLen_nat : EncLen nat JAM.Codec.nat := by
  intro b pos x q h
  rw [at?_nat] at h
  exact decodeNat?_length h

/-- `seqN n d` reads `n` terms, and as many octets as their concatenated encodings. -/
theorem encLen_seqN {α : Type} {d : Decoder α} {e : α → List UInt8} (hd : EncLen d e) (n : Nat) :
    ∀ b pos xs q, at? (seqN n d) b pos = some (xs, q) → (JAM.Codec.seq e xs).length + pos = q ∧ xs.length = n := by
  induction n with
  | zero =>
    intro b pos xs q h
    rw [at?_seqN_zero] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [JAM.Codec.seq]
  | succ n ih =>
    intro b pos xs q h
    rw [at?_seqN_succ] at h
    obtain ⟨⟨x, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ys, p2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 := hd b pos x p1 h1
    obtain ⟨e2, l2⟩ := ih b p1 ys p2 h2
    simp only [JAM.Codec.seq, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at e2 ⊢
    omega

theorem encLen_varSeq {α : Type} {d : Decoder α} {e : α → List UInt8} (hd : EncLen d e) :
    EncLen (varSeq d) (JAM.Codec.varSeq e) := by
  intro b pos xs q h
  rw [at?_varSeq] at h
  obtain ⟨⟨n, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp at h
  · obtain ⟨e2, l2⟩ := encLen_seqN hd n b p1 xs q h
    have e1 := decodeNat?_length h1
    simp only [JAM.Codec.varSeq, JAM.Codec.seq, JAM.Codec.nat, List.length_append, l2] at e2 ⊢
    omega

theorem encLen_opt {α : Type} {d : Decoder α} {e : α → List UInt8} (hd : EncLen d e) :
    EncLen (opt d) (JAM.Codec.opt e) := by
  intro b pos x q h
  rw [at?_opt, at?_byte] at h
  split at h
  · simp only [Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [JAM.Codec.opt, List.length_singleton]; omega
    · split at h
      · obtain ⟨⟨y, p1⟩, h1, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := hd b (pos + 1) y p1 h1
        simp only [JAM.Codec.opt, List.length_cons]; omega
      · simp at h
  · simp at h

theorem encLen_ticket : EncLen Ticket.decode Ticket.encode := by
  intro b pos t q h
  rw [at?_ticket] at h
  obtain ⟨⟨i, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a, p2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e1 := encLen_bytes 32 b pos i p1 h1
  have e2 := encLen_fixed 1 b p1 a p2 h2
  simp only [Ticket.encode, List.length_append]; omega

theorem encLen_keyPair :
    EncLen keyPair (fun (k : Hash × Hash) => match k with | (b, e) => JAM.Codec.blob b ++ JAM.Codec.blob e) := by
  intro b pos k q h
  rw [at?_keyPair] at h
  obtain ⟨⟨i, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a, p2⟩, h2, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e1 := encLen_bytes 32 b pos i p1 h1
  have e2 := encLen_bytes 32 b p1 a p2 h2
  simp only [List.length_append]; omega

theorem encLen_epochMark : EncLen decodeEpochMark encodeEpochMark := by
  intro b pos m q h
  rw [at?_epochMark] at h
  obtain ⟨⟨k, p0⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  have e0 := decodeNat?_length h0
  dsimp only at h
  split at h
  · rename_i hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hk
    simpa [encodeEpochMark, JAM.Codec.nat] using e0
  · split at h
    · rename_i _ hk
      subst hk
      obtain ⟨⟨x1, p1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨x2, p2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨x3, p3⟩, h3, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e1 := encLen_bytes 32 b p0 x1 p1 h1
      have e2 := encLen_bytes 32 b p1 x2 p2 h2
      have e3 := encLen_varSeq encLen_keyPair b p2 x3 p3 h3
      simp only [encodeEpochMark, List.length_append, JAM.Codec.nat] at e0 e3 ⊢
      omega
    · simp at h

/-- A header read from `b` at `pos`, ending at `q`, encodes to exactly `q - pos` octets. -/
theorem encLen_header (p : Params) : EncLen (Header.decode p) Header.encode := by
  intro b pos h q hh
  rw [at?_header] at hh
  obtain ⟨⟨x1, p1⟩, h1, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x2, p2⟩, h2, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x3, p3⟩, h3, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x4, p4⟩, h4, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x5, p5⟩, h5, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x6, p6⟩, h6, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x7, p7⟩, h7, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x8, p8⟩, h8, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x9, p9⟩, h9, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨x10, p10⟩, h10, hh⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have e1 := encLen_bytes 32 b _ _ _ h1
  have e2 := encLen_bytes 32 b _ _ _ h2
  have e3 := encLen_bytes 32 b _ _ _ h3
  have e4 := encLen_fixed 4 b _ _ _ h4
  have e5 := encLen_epochMark b _ _ _ h5
  have e6 := encLen_opt (fun b pos xs q h => (encLen_seqN encLen_ticket p.epochLen b pos xs q h).1) b _ _ _ h6
  have e7 := encLen_fixed 2 b _ _ _ h7
  have e8 := encLen_bytes 96 b _ _ _ h8
  have e9 := encLen_varSeq (encLen_bytes 32) b _ _ _ h9
  have e10 := encLen_bytes 96 b _ _ _ h10
  simp only [Header.encode, Header.encodeUnsigned, List.length_append] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢
  omega

end Spec.Decode
