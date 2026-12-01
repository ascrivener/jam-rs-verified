import Spec.Decode
import Spec.Sets
import Spec.BlockEncode

/-! # Characterisation lemmas for jam-lean's extrinsic and block decoders

`JAM/Decode.lean` (the work-report family) and `JAM/Block.lean` (the extrinsic and the block). Like
`Spec/Decode.lean`, each lemma states a decoder run at an offset (`Spec.Decode.at?`) field by field, in
terms of the primitives' `at?`. The decoders of sequence elements, which jam-lean writes inline, are
named here (`ticketProofD`, `preimageD`, …) and shown equal to jam-lean's by `rfl`.
`Refines/JamCodec/DecodeExtrinsic.lean` uses jam-lean's decoders only through these lemmas. -/

namespace Spec.Decode

open JAM JAM.Decoder

/-! ## Primitives -/

theorem at?_var (b : ByteArray) (pos : Nat) :
    at? var b pos = (PVM.Blob.decodeNat? b pos).bind (fun r => at? (bytes r.1) b r.2) := by
  unfold var
  rw [at?_bind, at?_nat]

theorem at?_bool (b : ByteArray) (pos : Nat) :
    at? Decoder.bool b pos =
      (at? byte b pos).bind (fun r =>
        if r.1 = 0 then some (false, r.2) else if r.1 = 1 then some (true, r.2) else none) := by
  unfold Decoder.bool
  rw [at?_bind]
  congr 1; funext r
  rcases r with ⟨k, p⟩
  by_cases h0 : k = 0
  · subst h0; rfl
  by_cases h1 : k = 1
  · subst h1; rfl
  simp only [h0, h1, ite_false]
  first | rfl | (split <;> first | rfl | (rename_i h; exact absurd h h0) | (rename_i h; exact absurd h h1))

theorem at?_bits (n : Nat) (b : ByteArray) (pos : Nat) :
    at? (bits n) b pos =
      (at? (bytes ((n + 7) / 8)) b pos).bind (fun r =>
        (PVM.Blob.decodeBits? r.1.toList n).map (fun a => (a.toList, r.2))) := by
  unfold bits
  rw [at?_bind]
  congr 1; funext r
  rcases h : PVM.Blob.decodeBits? r.1.toList n with _ | a <;> simp [at?_pure, at?_fail]

/-- jam-lean's order test on a decoded set (adjacent elements ascending) is strict ascent. -/
theorem zip_all_iff_pairwise (ls : List (List UInt8)) :
    (ls.zip (ls.drop 1)).all (fun (a, b) => decide (a < b)) = true ↔
      ls.Pairwise (fun a b => compare a b = .lt) := by
  induction ls with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y u =>
      simp only [List.drop_one, List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hxy, hp⟩
        refine List.Pairwise.cons ?_ hp
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Std.compare_eq_lt.mpr hxy
        · exact Spec.compare_lt_trans (Std.compare_eq_lt.mpr hxy) ((List.pairwise_cons.mp hp).1 a ha)
      · intro h
        exact ⟨Std.compare_eq_lt.mp ((List.pairwise_cons.mp h).1 y (by simp)), (List.pairwise_cons.mp h).2⟩

theorem at?_varHashSet (b : ByteArray) (pos : Nat) :
    at? varHashSet b pos =
      (at? (varSeq (bytes 32)) b pos).bind (fun r =>
        if (r.1.map (·.toList)).Pairwise (fun a b => compare a b = .lt) then
          some (Std.ExtTreeSet.ofList (r.1.map (·.toList)), r.2)
        else none) := by
  unfold varHashSet
  rw [at?_bind]
  congr 1; funext r
  by_cases h : (r.1.map (·.toList)).Pairwise (fun a b => compare a b = .lt)
  · have h' := (zip_all_iff_pairwise _).mpr h
    simp only [h, h', ↓reduceIte]; rfl
  · have h' : ¬ _ := fun h' => h ((zip_all_iff_pairwise _).mp h')
    simp only [h, h', ↓reduceIte]; rfl

/-- A dictionary entry: two 32-octet hashes, as octet lists. -/
def hashPairD : Decoder (List UInt8 × List UInt8) :=
  do return ((← bytes 32).toList, (← bytes 32).toList)

theorem at?_hashPairD (b : ByteArray) (pos : Nat) :
    at? hashPairD b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (bytes 32) b r1.2).bind fun r2 => some ((r1.1.toList, r2.1.toList), r2.2) := by
  simp only [hashPairD, at?_bind, at?_pure]

/-- jam-lean's key-order test on a decoded dictionary is strict ascent of the keys. -/
theorem keys_zip_all_iff_pairwise (kvs : List (List UInt8 × List UInt8)) :
    ((kvs.map (·.1)).zip ((kvs.map (·.1)).drop 1)).all (fun (a, b) => decide (a < b)) = true ↔
      kvs.Pairwise (fun a b => compare a.1 b.1 = .lt) := by
  rw [zip_all_iff_pairwise, List.pairwise_map]

theorem at?_varHashDict (b : ByteArray) (pos : Nat) :
    at? varHashDict b pos =
      (at? (varSeq hashPairD) b pos).bind (fun r =>
        if r.1.Pairwise (fun a b => compare a.1 b.1 = .lt) then some (Std.ExtTreeMap.ofList r.1, r.2)
        else none) := by
  unfold varHashDict
  rw [at?_bind]
  congr 1; funext r
  by_cases h : r.1.Pairwise (fun a b => compare a.1 b.1 = .lt)
  · have h' := (keys_zip_all_iff_pairwise _).mpr h
    simp only [h, h', ↓reduceIte]; rfl
  · have h' : ¬ _ := fun h' => h ((keys_zip_all_iff_pairwise _).mp h')
    simp only [h, h', ↓reduceIte]; rfl

/-! ## The work-report family (`JAM/Decode.lean`) -/

theorem at?_refineContext (b : ByteArray) (pos : Nat) :
    at? RefineContext.decode b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (fixed 4) b r1.2).bind fun r2 =>
      (at? (bytes 32) b r2.2).bind fun r3 =>
      (at? (bytes 32) b r3.2).bind fun r4 =>
      (at? (bytes 32) b r4.2).bind fun r5 =>
      (at? (fixed 4) b r5.2).bind fun r6 =>
      (at? (bytes 32) b r6.2).bind fun r7 =>
      (at? varHashSet b r7.2).bind fun r8 =>
        some ({ anchorHash := r1.1, anchorSlot := r2.1, anchorStateRoot := r3.1, anchorAccOutLog := r4.1,
                lookupAnchorHash := r5.1, lookupAnchorSlot := r6.1, lookupAnchorStateRoot := r7.1,
                prerequisites := r8.1 }, r8.2) := by
  simp only [RefineContext.decode, at?_bind, at?_pure]

theorem at?_workResult (b : ByteArray) (pos : Nat) :
    at? WorkResult.decode b pos =
      (PVM.Blob.decodeNat? b pos).bind (fun r =>
        if r.1 = 0 then (at? var b r.2).bind (fun s => some (.ok s.1, s.2))
        else if r.1 = 1 then some (.err .outOfGas, r.2)
        else if r.1 = 2 then some (.err .panic, r.2)
        else if r.1 = 3 then some (.err .badExports, r.2)
        else if r.1 = 4 then some (.err .oversize, r.2)
        else if r.1 = 5 then some (.err .bad, r.2)
        else if r.1 = 6 then some (.err .big, r.2)
        else none) := by
  unfold WorkResult.decode
  rw [at?_bind, at?_nat]
  congr 1; funext r
  rcases r with ⟨k, p⟩
  match k with
  | 0 => simp only [at?_bind, at?_pure, ite_true]
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | k + 7 => simp only [show k + 7 ≠ 0 by omega, show k + 7 ≠ 1 by omega, show k + 7 ≠ 2 by omega,
      show k + 7 ≠ 3 by omega, show k + 7 ≠ 4 by omega, show k + 7 ≠ 5 by omega, show k + 7 ≠ 6 by omega,
      ite_false]; rfl

theorem at?_workDigest (b : ByteArray) (pos : Nat) :
    at? WorkDigest.decode b pos =
      (at? (fixed 4) b pos).bind fun r1 =>
      (at? (bytes 32) b r1.2).bind fun r2 =>
      (at? (bytes 32) b r2.2).bind fun r3 =>
      (at? (fixed 8) b r3.2).bind fun r4 =>
      (at? WorkResult.decode b r4.2).bind fun r5 =>
      (PVM.Blob.decodeNat? b r5.2).bind fun r6 =>
      (PVM.Blob.decodeNat? b r6.2).bind fun r7 =>
      (PVM.Blob.decodeNat? b r7.2).bind fun r8 =>
      (PVM.Blob.decodeNat? b r8.2).bind fun r9 =>
      (PVM.Blob.decodeNat? b r9.2).bind fun r10 =>
        some ({ service := r1.1, codeHash := r2.1, payloadHash := r3.1, gasLimit := r4.1, result := r5.1,
                gasUsed := r6.1, importCount := r7.1, extrinsicCount := r8.1, extrinsicSize := r9.1,
                exportCount := r10.1 }, r10.2) := by
  simp only [WorkDigest.decode, at?_bind, at?_pure, at?_nat]

theorem at?_availabilitySpec (b : ByteArray) (pos : Nat) :
    at? AvailabilitySpec.decode b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (fixed 4) b r1.2).bind fun r2 =>
      (at? (bytes 32) b r2.2).bind fun r3 =>
      (at? (fixed 2) b r3.2).bind fun r4 =>
      (at? (bytes 32) b r4.2).bind fun r5 =>
      (at? (fixed 2) b r5.2).bind fun r6 =>
        some ({ packageHash := r1.1, bundleLength := r2.1, erasureRoot := r3.1, erasureShards := r4.1,
                segmentRoot := r5.1, segmentCount := r6.1 }, r6.2) := by
  simp only [AvailabilitySpec.decode, at?_bind, at?_pure]

theorem at?_workReport (b : ByteArray) (pos : Nat) :
    at? WorkReport.decode b pos =
      (at? AvailabilitySpec.decode b pos).bind fun r1 =>
      (at? RefineContext.decode b r1.2).bind fun r2 =>
      (PVM.Blob.decodeNat? b r2.2).bind fun r3 =>
      (at? (bytes 32) b r3.2).bind fun r4 =>
      (PVM.Blob.decodeNat? b r4.2).bind fun r5 =>
      (at? var b r5.2).bind fun r6 =>
      (at? varHashDict b r6.2).bind fun r7 =>
      (at? (varSeq WorkDigest.decode) b r7.2).bind fun r8 =>
        some ({ spec := r1.1, context := r2.1, core := r3.1, authorizerHash := r4.1, authGasUsed := r5.1,
                authTrace := r6.1, segmentRootLookup := r7.1, digests := r8.1 }, r8.2) := by
  simp only [WorkReport.decode, at?_bind, at?_pure, at?_nat]

/-! ## The extrinsic (`JAM/Block.lean`) -/

/-- An element of $\mathcal{E}_T$. -/
def ticketProofD : Decoder TicketProof := do return { attempt := ← fixed 1, proof := ← bytes ringProofSize }

theorem decodeTickets_eq : decodeTickets = varSeq ticketProofD := rfl

theorem at?_ticketProofD (b : ByteArray) (pos : Nat) :
    at? ticketProofD b pos =
      (at? (fixed 1) b pos).bind fun r1 =>
      (at? (bytes 784) b r1.2).bind fun r2 => some ({ attempt := r1.1, proof := r2.1 }, r2.2) := by
  simp only [ticketProofD, ringProofSize, at?_bind, at?_pure]

/-- An element of $\mathcal{E}_P$. -/
def preimageD : Decoder Preimage := do return { requester := ← fixed 4, blob := ← var }

theorem decodePreimages_eq : decodePreimages = varSeq preimageD := rfl

theorem at?_preimageD (b : ByteArray) (pos : Nat) :
    at? preimageD b pos =
      (at? (fixed 4) b pos).bind fun r1 =>
      (at? var b r1.2).bind fun r2 => some ({ requester := r1.1, blob := r2.1 }, r2.2) := by
  simp only [preimageD, at?_bind, at?_pure]

/-- An element of a guarantee's credential. -/
def credentialD : Decoder (Nat × Blob) := do return (← fixed 2, ← bytes edSigSize)

theorem at?_credentialD (b : ByteArray) (pos : Nat) :
    at? credentialD b pos =
      (at? (fixed 2) b pos).bind fun r1 =>
      (at? (bytes 64) b r1.2).bind fun r2 => some ((r1.1, r2.1), r2.2) := by
  simp only [credentialD, edSigSize, at?_bind, at?_pure]

theorem at?_guarantee (b : ByteArray) (pos : Nat) :
    at? Guarantee.decode b pos =
      (at? WorkReport.decode b pos).bind fun r1 =>
      (at? (fixed 4) b r1.2).bind fun r2 =>
      (at? (varSeq credentialD) b r2.2).bind fun r3 =>
        some ({ report := r1.1, slot := r2.1, credential := r3.1 }, r3.2) := by
  simp only [Guarantee.decode, at?_bind, at?_pure]
  rfl

theorem decodeGuarantees_eq : decodeGuarantees = varSeq Guarantee.decode := rfl

/-- An element of $\mathcal{E}_A$, with `n` bits in its bit field. -/
def assuranceD (n : Nat) : Decoder Assurance :=
  do return { bitfield := ← bits n, assurer := ← fixed 2, signature := ← bytes edSigSize }

theorem decodeAssurances_eq (p : Params) : decodeAssurances p = varSeq (assuranceD p.coreCount) := rfl

theorem at?_assuranceD (n : Nat) (b : ByteArray) (pos : Nat) :
    at? (assuranceD n) b pos =
      (at? (bits n) b pos).bind fun r1 =>
      (at? (fixed 2) b r1.2).bind fun r2 =>
      (at? (bytes 64) b r2.2).bind fun r3 =>
        some ({ bitfield := r1.1, assurer := r2.1, signature := r3.1 }, r3.2) := by
  simp only [assuranceD, edSigSize, at?_bind, at?_pure]

/-- A judgment of a verdict. -/
def judgmentD : Decoder Judgment :=
  do return { valid := ← Decoder.bool, index := ← fixed 2, signature := ← bytes edSigSize }

theorem at?_judgmentD (b : ByteArray) (pos : Nat) :
    at? judgmentD b pos =
      (at? Decoder.bool b pos).bind fun r1 =>
      (at? (fixed 2) b r1.2).bind fun r2 =>
      (at? (bytes 64) b r2.2).bind fun r3 =>
        some ({ valid := r1.1, index := r2.1, signature := r3.1 }, r3.2) := by
  simp only [judgmentD, edSigSize, at?_bind, at?_pure]

/-- A verdict. -/
def verdictD : Decoder Verdict :=
  do return { target := ← bytes hashSize, age := ← fixed 4, votes := ← varSeq judgmentD }

theorem at?_verdictD (b : ByteArray) (pos : Nat) :
    at? verdictD b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (fixed 4) b r1.2).bind fun r2 =>
      (at? (varSeq judgmentD) b r2.2).bind fun r3 =>
        some ({ target := r1.1, age := r2.1, votes := r3.1 }, r3.2) := by
  simp only [verdictD, hashSize, at?_bind, at?_pure]

/-- A culprit. -/
def culpritD : Decoder Culprit :=
  do return { target := ← bytes hashSize, key := ← bytes keySize, signature := ← bytes edSigSize }

theorem at?_culpritD (b : ByteArray) (pos : Nat) :
    at? culpritD b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? (bytes 32) b r1.2).bind fun r2 =>
      (at? (bytes 64) b r2.2).bind fun r3 =>
        some ({ target := r1.1, key := r2.1, signature := r3.1 }, r3.2) := by
  simp only [culpritD, hashSize, keySize, edSigSize, at?_bind, at?_pure]

/-- A fault. -/
def faultD : Decoder Fault :=
  do return { target := ← bytes hashSize, valid := ← Decoder.bool, key := ← bytes keySize,
              signature := ← bytes edSigSize }

theorem at?_faultD (b : ByteArray) (pos : Nat) :
    at? faultD b pos =
      (at? (bytes 32) b pos).bind fun r1 =>
      (at? Decoder.bool b r1.2).bind fun r2 =>
      (at? (bytes 32) b r2.2).bind fun r3 =>
      (at? (bytes 64) b r3.2).bind fun r4 =>
        some ({ target := r1.1, valid := r2.1, key := r3.1, signature := r4.1 }, r4.2) := by
  simp only [faultD, hashSize, keySize, edSigSize, at?_bind, at?_pure]

theorem at?_disputes (b : ByteArray) (pos : Nat) :
    at? Disputes.decode b pos =
      (at? (varSeq verdictD) b pos).bind fun r1 =>
      (at? (varSeq culpritD) b r1.2).bind fun r2 =>
      (at? (varSeq faultD) b r2.2).bind fun r3 =>
        some ({ verdicts := r1.1, culprits := r2.1, faults := r3.1 }, r3.2) := by
  simp only [Disputes.decode, at?_bind, at?_pure]
  rfl

theorem at?_extrinsic (p : Params) (b : ByteArray) (pos : Nat) :
    at? (Extrinsic.decode p) b pos =
      (at? (varSeq ticketProofD) b pos).bind fun r1 =>
      (at? (varSeq preimageD) b r1.2).bind fun r2 =>
      (at? (varSeq Guarantee.decode) b r2.2).bind fun r3 =>
      (at? (varSeq (assuranceD p.coreCount)) b r3.2).bind fun r4 =>
      (at? Disputes.decode b r4.2).bind fun r5 =>
        some ({ tickets := r1.1, preimages := r2.1, guarantees := r3.1, assurances := r4.1,
                disputes := r5.1 }, r5.2) := by
  simp only [Extrinsic.decode, at?_bind, at?_pure]
  rfl

theorem at?_block (p : Params) (b : ByteArray) (pos : Nat) :
    at? (Block.decode p) b pos =
      (at? (Header.decode p) b pos).bind fun r1 =>
      (at? (Extrinsic.decode p) b r1.2).bind fun r2 =>
        some ({ header := r1.1, extrinsic := r2.1 }, r2.2) := by
  simp only [Block.decode, at?_bind, at?_pure]

/-! ## Core indices below $2^{16}$

The Rust work report holds its core index in a `u16`. These lemmas restate jam-lean's decoders filtered by
"the core index is below $2^{16}$", with the test moved to where the index is read. -/

theorem filter_bind {β γ : Type} (A : Option β) (f : β → Option γ) (P : γ → Bool) :
    (A.bind f).filter P = A.bind (fun a => (f a).filter P) := by
  cases A <;> rfl

/-- A filter on the result of a computation whose results all have the same verdict `c`. -/
theorem filter_eq_ite {γ : Type} (X : Option γ) (P : γ → Bool) (c : Bool)
    (h : ∀ v, X = some v → P v = c) : X.filter P = if c then X else none := by
  rcases X with _ | v
  · simp
  · rw [Option.filter_some, h v rfl]

/-- A filter on `A.bind R`, where every result of `R a` has the verdict `Q a`, filters `A` by `Q`. -/
theorem filter_bind_of {β γ : Type} (A : Option β) (R : β → Option γ) (P : γ → Bool) (Q : β → Bool)
    (h : ∀ a v, R a = some v → P v = Q a) : (A.bind R).filter P = (A.filter Q).bind R := by
  rcases A with _ | a
  · rfl
  · simp only [Option.bind_some, Option.filter_some]
    rw [filter_eq_ite (R a) P (Q a) (h a)]
    split <;> rfl

theorem at?_workReport_filter (b : ByteArray) (pos : Nat) :
    (at? WorkReport.decode b pos).filter (fun q => decide (q.1.core < 2 ^ 16)) =
      (at? AvailabilitySpec.decode b pos).bind fun r1 =>
      (at? RefineContext.decode b r1.2).bind fun r2 =>
      (PVM.Blob.decodeNat? b r2.2).bind fun r3 =>
      if r3.1 < 2 ^ 16 then
        (at? (bytes 32) b r3.2).bind fun r4 =>
        (PVM.Blob.decodeNat? b r4.2).bind fun r5 =>
        (at? var b r5.2).bind fun r6 =>
        (at? varHashDict b r6.2).bind fun r7 =>
        (at? (varSeq WorkDigest.decode) b r7.2).bind fun r8 =>
          some ({ spec := r1.1, context := r2.1, core := r3.1, authorizerHash := r4.1, authGasUsed := r5.1,
                  authTrace := r6.1, segmentRootLookup := r7.1, digests := r8.1 }, r8.2)
      else none := by
  rw [at?_workReport, filter_bind]
  congr 1; funext r1
  rw [filter_bind]
  congr 1; funext r2
  rw [filter_bind]
  congr 1; funext r3
  rw [filter_eq_ite _ _ (decide (r3.1 < 2 ^ 16))]
  · simp only [decide_eq_true_eq]
  · intro v hv
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := hv
    rfl

theorem at?_guarantee_filter (b : ByteArray) (pos : Nat) :
    (at? Guarantee.decode b pos).filter (fun q => decide (q.1.report.core < 2 ^ 16)) =
      ((at? WorkReport.decode b pos).filter (fun q => decide (q.1.core < 2 ^ 16))).bind fun r1 =>
      (at? (fixed 4) b r1.2).bind fun r2 =>
      (at? (varSeq credentialD) b r2.2).bind fun r3 =>
        some ({ report := r1.1, slot := r2.1, credential := r3.1 }, r3.2) := by
  rw [at?_guarantee, filter_bind_of]
  intro a v hv
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hv
  obtain ⟨_, -, _, -, rfl⟩ := hv
  rfl

end Spec.Decode
