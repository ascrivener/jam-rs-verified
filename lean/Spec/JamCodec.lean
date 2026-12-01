import JAM.Codec
import JAM.Work
import JAM.Block
import Spec.ByteArray

/-! # Characterisations of jam-lean's codec (GP v0.8.1 Appendix C)

The refinement proofs in `Refines/` use only the lemmas here, never jam-lean's definitions
directly. If jam-lean refactors a definition, only the lemma here needs re-proving. Each lemma is a
paper-level statement of what the function computes. -/

namespace Spec.Codec

/-- $\mathcal{E}_0(x) = []$. -/
theorem fixed_zero (x : Nat) : JAM.Codec.fixed 0 x = [] := rfl

/-- $\mathcal{E}_{l+1}(x) = [x \bmod 256] \frown \mathcal{E}_l(\lfloor x / 256 \rfloor)$: the low octet first. -/
theorem fixed_succ (l x : Nat) :
    JAM.Codec.fixed (l + 1) x = UInt8.ofNat (x % 256) :: JAM.Codec.fixed l (x / 256) := rfl

/-- $|\mathcal{E}_l(x)| = l$. -/
theorem length_fixed (l x : Nat) : (JAM.Codec.fixed l x).length = l := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp [fixed_succ, ih]

/-- The length-band predicate inside `PVM.Blob.encodeNat`. -/
private abbrev band (x l : Nat) : Bool := decide (2 ^ (7 * l) ≤ x) && decide (x < 2 ^ (7 * (l + 1)))

private theorem find_band_some (x l : Nat) (hl : l < 8) (hlo : 2 ^ (7 * l) ≤ x)
    (hhi : x < 2 ^ (7 * (l + 1))) : (List.range 8).find? (band x) = some l := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [band, hlo, hhi], l, by simpa using hl, by simp, fun j hj => ?_⟩
  have : 2 ^ (7 * (j + 1)) ≤ 2 ^ (7 * l) := Nat.pow_le_pow_right (by decide) (by omega)
  simp [band]; omega

private theorem find_band_none (x : Nat) (h : 2 ^ 56 ≤ x) : (List.range 8).find? (band x) = none := by
  rw [List.find?_eq_none]
  intro k hk
  have hk : k < 8 := by simpa using hk
  have : 2 ^ (7 * (k + 1)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  simp [band]; omega

/-- $\mathcal{E}(x)$ for $x < 2^{56}$: with `l < 8` the number of extra octets, $2^{7l} \le x < 2^{7(l+1)}$
    (or `l = 0`, covering `x = 0`), $\mathcal{E}(x) = [2^8 - 2^{8-l} + \lfloor x / 2^{8l} \rfloor] \frown \mathcal{E}_l(x \bmod 2^{8l})$. -/
theorem nat_of_lt (x l : Nat) (hl : l < 8) (hlo : l = 0 ∨ 2 ^ (7 * l) ≤ x)
    (hhi : x < 2 ^ (7 * (l + 1))) :
    JAM.Codec.nat x =
      UInt8.ofNat (2 ^ 8 - 2 ^ (8 - l) + x / 2 ^ (8 * l)) :: JAM.Codec.fixed l (x % 2 ^ (8 * l)) := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  by_cases hx : x = 0
  · subst hx
    rcases hlo with rfl | h
    · rfl
    · have : 1 ≤ 2 ^ (7 * l) := Nat.one_le_two_pow; omega
  · have hlo' : 2 ^ (7 * l) ≤ x := by rcases hlo with rfl | h <;> simp_all; omega
    have := find_band_some x l hl hlo' hhi
    simp only [hx, ite_false, this, JAM.Codec.fixed]

/-- $\mathcal{E}(x) = [255] \frown \mathcal{E}_8(x)$ for $x \ge 2^{56}$. -/
theorem nat_of_ge (x : Nat) (h : 2 ^ 56 ≤ x) : JAM.Codec.nat x = 255 :: JAM.Codec.fixed 8 x := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  have := find_band_none x h
  simp only [show x ≠ 0 by omega, ite_false, this, JAM.Codec.fixed]

/-- $|\mathcal{E}(x)| \le 9$. -/
theorem length_nat_le (x : Nat) : (JAM.Codec.nat x).length ≤ 9 := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  split
  · simp
  · split
    · rename_i l hl
      have : l < 8 := by simpa using List.mem_of_find?_eq_some hl
      have := length_fixed l (x % 2 ^ (8 * l))
      simp only [JAM.Codec.fixed] at this
      simp [this]; omega
    · have := length_fixed 8 x
      simp only [JAM.Codec.fixed] at this
      simp [this]

/-- $\mathcal{E}(\updownarrow b) = \mathcal{E}(|b|) \frown b$. -/
theorem var_eq (b : ByteArray) : JAM.Codec.var b = JAM.Codec.nat b.size ++ b.toList := rfl

/-- $\mathcal{E}([]) = []$. -/
theorem seq_nil {α : Type} (e : α → List UInt8) : JAM.Codec.seq e [] = [] := rfl

/-- $\mathcal{E}([x] \frown xs) = \mathcal{E}(x) \frown \mathcal{E}(xs)$. -/
theorem seq_cons {α : Type} (e : α → List UInt8) (x : α) (xs : List α) :
    JAM.Codec.seq e (x :: xs) = e x ++ JAM.Codec.seq e xs := rfl

/-- $\mathcal{E}(\updownarrow xs) = \mathcal{E}(|xs|) \frown \mathcal{E}(xs)$. -/
theorem varSeq_eq {α : Type} (e : α → List UInt8) (xs : List α) :
    JAM.Codec.varSeq e xs = JAM.Codec.nat xs.length ++ JAM.Codec.seq e xs := rfl

/-- $\mathcal{E}(b) = b$ for an octet sequence. -/
theorem blob_eq (b : ByteArray) : JAM.Codec.blob b = b.toList := rfl

/-- $\mathcal{E}(\updownarrow s)$ for a set of hashes: its elements in ascending order, length-prefixed. -/
theorem varHashSet_eq (s : JAM.OctetSet) : JAM.Codec.varHashSet s = JAM.Codec.varSeq id s.toList := rfl

/-- Encoding the images of a sequence with `id` is encoding the sequence with the map. -/
theorem varSeq_map {α : Type} (f : α → List UInt8) (xs : List α) :
    JAM.Codec.varSeq id (xs.map f) = JAM.Codec.varSeq f xs := by
  simp [JAM.Codec.varSeq]

/-- Encoding the images of a sequence is encoding the sequence with the composed encoder. -/
theorem varSeq_map_comp {α β : Type} (e : β → List UInt8) (f : α → β) (xs : List α) :
    JAM.Codec.varSeq e (xs.map f) = JAM.Codec.varSeq (fun x => e (f x)) xs := by
  simp [JAM.Codec.varSeq]; rfl

/-- $I((h, i)) = h \frown \mathcal{E}_2(i)$ for a segment root. -/
theorem encodeImport_root (h : ByteArray) (i : Nat) :
    JAM.encodeImport (.root h, i) = JAM.Codec.blob h ++ JAM.Codec.fixed 2 i := rfl

/-- $I((r^\boxplus, i)) = r \frown \mathcal{E}_2(i + 2^{15})$ for a work-package hash. -/
theorem encodeImport_package (r : ByteArray) (i : Nat) :
    JAM.encodeImport (.package r, i) = JAM.Codec.blob r ++ JAM.Codec.fixed 2 (i + 2 ^ 15) := rfl

/-- $\mathcal{E}(w \in \mathbb{W}) = \mathcal{E}_4(s) \frown c \frown \mathcal{E}_8(g) \frown \mathcal{E}_8(a) \frown \mathcal{E}_2(e) \frown
    \mathcal{E}(\updownarrow \mathbf{y}) \frown \mathcal{E}(\updownarrow I(\mathbf{i})) \frown \mathcal{E}(\updownarrow \mathbf{x})$. -/
theorem workItem_eq (w : JAM.WorkItem) :
    w.encode = JAM.Codec.fixed 4 w.service ++ JAM.Codec.blob w.codeHash ++
      JAM.Codec.fixed 8 w.refineGasLimit ++ JAM.Codec.fixed 8 w.accumulateGasLimit ++
      JAM.Codec.fixed 2 w.exportCount ++ JAM.Codec.var w.payload ++
      JAM.Codec.varSeq JAM.encodeImport w.importSegments ++
      JAM.Codec.varSeq (fun (h, i) => JAM.Codec.blob h ++ JAM.Codec.fixed 4 i) w.extrinsics := rfl

/-- $\mathcal{E}(x \in \mathbb{C}) = a \frown \mathcal{E}_4(n) \frown s \frown b \frown l \frown \mathcal{E}_4(t) \frown r \frown
    \mathcal{E}(\updownarrow \mathbf{p})$. -/
theorem refineContext_eq (x : JAM.RefineContext) :
    x.encode = JAM.Codec.blob x.anchorHash ++ JAM.Codec.fixed 4 x.anchorSlot ++
      JAM.Codec.blob x.anchorStateRoot ++ JAM.Codec.blob x.anchorAccOutLog ++
      JAM.Codec.blob x.lookupAnchorHash ++ JAM.Codec.fixed 4 x.lookupAnchorSlot ++
      JAM.Codec.blob x.lookupAnchorStateRoot ++ JAM.Codec.varHashSet x.prerequisites := rfl

/-- $\mathcal{E}(\updownarrow d)$ for a dictionary of hashes: its entries in ascending key order, each key then
    value, length-prefixed. -/
theorem varHashDict_eq (d : JAM.OctetDict) :
    JAM.Codec.varHashDict d = JAM.Codec.varSeq (fun p => p.1 ++ p.2) d.toList := rfl

/-- $\mathcal{E}(s \in \mathbb{Y}) = p \frown \mathcal{E}_4(l) \frown u \frown \mathcal{E}_2(\text{shards}) \frown e \frown \mathcal{E}_2(n)$. -/
theorem availabilitySpec_eq (s : JAM.AvailabilitySpec) :
    s.encode = JAM.Codec.blob s.packageHash ++ JAM.Codec.fixed 4 s.bundleLength ++
      JAM.Codec.blob s.erasureRoot ++ JAM.Codec.fixed 2 s.erasureShards ++
      JAM.Codec.blob s.segmentRoot ++ JAM.Codec.fixed 2 s.segmentCount := rfl

/-- $\mathcal{E}(r \in \mathbb{R}) = \mathcal{E}(\mathbf{s}) \frown \mathcal{E}(\mathbf{c}) \frown \mathcal{E}(c) \frown a \frown \mathcal{E}(g) \frown
    \mathcal{E}(\updownarrow \mathbf{t}) \frown \mathcal{E}(\updownarrow \mathbf{l}) \frown \mathcal{E}(\updownarrow \mathbf{d})$. -/
theorem workReport_eq (r : JAM.WorkReport) :
    r.encode = r.spec.encode ++ r.context.encode ++ JAM.Codec.nat r.core ++
      JAM.Codec.blob r.authorizerHash ++ JAM.Codec.nat r.authGasUsed ++ JAM.Codec.var r.authTrace ++
      JAM.Codec.varHashDict r.segmentRootLookup ++ JAM.Codec.varSeq JAM.WorkDigest.encode r.digests :=
  rfl

/-! ## The header (GP Appendix C) -/

/-- $\mathcal{E}(¿x) = [0]$ for no value. -/
theorem opt_none {α : Type} (e : α → List UInt8) : JAM.Codec.opt e none = [0] := rfl

/-- $\mathcal{E}(¿x) = 1 \frown \mathcal{E}(x)$ for a value. -/
theorem opt_some {α : Type} (e : α → List UInt8) (x : α) : JAM.Codec.opt e (some x) = 1 :: e x := rfl

/-- $\mathcal{E}(t \in \mathbb{T}) = y \frown \mathcal{E}_1(e)$. -/
theorem ticket_eq (t : JAM.Ticket) : t.encode = JAM.Codec.blob t.id ++ JAM.Codec.fixed 1 t.attempt := rfl

/-- $\mathcal{E}_E(\emptyset) = \mathcal{E}(0)$. -/
theorem encodeEpochMark_none : JAM.encodeEpochMark none = JAM.Codec.nat 0 := rfl

/-- $\mathcal{E}_E(m) = \mathcal{E}(1) \frown \eta_0 \frown \eta_1 \frown \mathcal{E}(\updownarrow \mathbf{k})$. -/
theorem encodeEpochMark_some (m : JAM.EpochMark) :
    JAM.encodeEpochMark (some m) = JAM.Codec.nat 1 ++ JAM.Codec.blob m.entropy ++
      JAM.Codec.blob m.ticketsEntropy ++
      JAM.Codec.varSeq (fun p => JAM.Codec.blob p.1 ++ JAM.Codec.blob p.2) m.validators := rfl

/-- $\mathcal{E}_U(\mathbf{H})$, the unsigned header. -/
theorem header_encodeUnsigned_eq (h : JAM.Header) :
    h.encodeUnsigned = JAM.Codec.blob h.parent ++ JAM.Codec.blob h.priorStateRoot ++
      JAM.Codec.blob h.extrinsicHash ++ JAM.Codec.fixed 4 h.slot ++ JAM.encodeEpochMark h.epochMark ++
      JAM.Codec.opt (JAM.Codec.seq JAM.Ticket.encode) h.winnersMark ++ JAM.Codec.fixed 2 h.authorIndex ++
      JAM.Codec.blob h.vrfSig ++ JAM.Codec.varSeq JAM.Codec.blob h.offendersMark := rfl

/-- $\mathcal{E}(\mathbf{H}) = \mathcal{E}_U(\mathbf{H}) \frown \mathbf{H}_S$. -/
theorem header_eq (h : JAM.Header) : h.encode = h.encodeUnsigned ++ JAM.Codec.blob h.sealSig := rfl

/-- Encoding the images of a sequence without a length prefix is encoding it with the composition. -/
theorem seq_map_comp {α β : Type} (e : β → List UInt8) (f : α → β) (xs : List α) :
    JAM.Codec.seq e (xs.map f) = JAM.Codec.seq (fun x => e (f x)) xs := by
  simp [JAM.Codec.seq]; rfl

/-! ## Work results and digests (GP Appendix C) -/

/-- $O(o) = \mathcal{E}(0) \frown \mathcal{E}(\updownarrow o)$ for an output `o`. -/
theorem workResult_ok (o : ByteArray) :
    (JAM.WorkResult.ok o).encode = JAM.Codec.nat 0 ++ JAM.Codec.var o := rfl

/-- $O(e)$ for an error `e`: its discriminator, 1 to 6 in the order $\infty$, panic, bad exports,
    oversize, BAD, BIG. -/
theorem workResult_err (e : JAM.WorkError) :
    (JAM.WorkResult.err e).encode = JAM.Codec.nat (match e with
      | .outOfGas => 1 | .panic => 2 | .badExports => 3 | .oversize => 4 | .bad => 5 | .big => 6) := by
  cases e <;> rfl

/-- $\mathcal{E}(d \in \mathbb{D}) = \mathcal{E}_4(s) \frown c \frown y \frown \mathcal{E}_8(g) \frown O(\mathbf{l}) \frown
    \mathcal{E}(u) \frown \mathcal{E}(i) \frown \mathcal{E}(x) \frown \mathcal{E}(z) \frown \mathcal{E}(e)$. -/
theorem workDigest_eq (d : JAM.WorkDigest) :
    d.encode = JAM.Codec.fixed 4 d.service ++ JAM.Codec.blob d.codeHash ++
      JAM.Codec.blob d.payloadHash ++ JAM.Codec.fixed 8 d.gasLimit ++ d.result.encode ++
      JAM.Codec.nat d.gasUsed ++ JAM.Codec.nat d.importCount ++ JAM.Codec.nat d.extrinsicCount ++
      JAM.Codec.nat d.extrinsicSize ++ JAM.Codec.nat d.exportCount := rfl

/-! ## The decoder $\mathcal{E}^{-1}$ -/

/-- $\mathcal{E}_l^{-1}([]) = 0$. -/
theorem decodeLE_nil : PVM.Num.decodeLE [] = 0 := rfl

/-- $\mathcal{E}^{-1}([b] \frown bs) = b + 256 \cdot \mathcal{E}^{-1}(bs)$. -/
theorem decodeLE_cons (b : UInt8) (bs : List UInt8) :
    PVM.Num.decodeLE (b :: bs) = b.toNat + 256 * PVM.Num.decodeLE bs := rfl

/-- $\mathcal{E}^{-1}(bs) < 256^{|bs|}$. -/
theorem decodeLE_lt (bs : List UInt8) : PVM.Num.decodeLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeLE_nil]
  | cons b bs ih =>
    rw [decodeLE_cons, List.length_cons, Nat.pow_succ]
    have := b.toNat_lt; omega

/-- Bit `i` of `x` is $\lfloor x / 2^i \rfloor \bmod 2$ (GP eq. `bitsfunc`). -/
theorem bit_eq (x i : Nat) : PVM.Num.bit x i = decide (x / 2 ^ i % 2 = 1) := rfl

/-- `leadingOnes b` is the `l ≤ 8` such that bits 7, 6, …, 8 - l of `b` are set and, if `l < 8`,
    bit 7 - l is clear. -/
theorem leadingOnes_eq (b : UInt8) (l : Nat) (hl : l ≤ 8)
    (hset : ∀ i < l, PVM.Num.bit b.toNat (7 - i) = true)
    (hclear : l < 8 → PVM.Num.bit b.toNat (7 - l) = false) :
    PVM.Blob.leadingOnes b = l := by
  unfold PVM.Blob.leadingOnes
  by_cases h8 : l = 8
  · subst h8
    have : (List.range 8).find? (fun i => !PVM.Num.bit b.toNat (7 - i)) = none := by
      rw [List.find?_eq_none]
      intro i hi
      simp only [List.mem_range] at hi
      simp [hset i hi]
    simp [this]
  · have : (List.range 8).find? (fun i => !PVM.Num.bit b.toNat (7 - i)) = some l := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [hclear (by omega)], l, by simp; omega, by simp, fun j hj => ?_⟩
      simp [hset j hj]
    simp [this]

/-- At most 8 leading ones. -/
theorem leadingOnes_le (b : UInt8) : PVM.Blob.leadingOnes b ≤ 8 := by
  unfold PVM.Blob.leadingOnes
  cases h : (List.range 8).find? (fun i => !PVM.Num.bit b.toNat (7 - i)) with
  | none => simp
  | some i => have := List.mem_of_find?_eq_some h; simp at this ⊢; omega

/-- An octet with `k < 8` leading ones lies in $[2^8 - 2^{8-k}, 2^8 - 2^{7-k})$. Checked on all 256 octets
    by the kernel (`decide`). -/
theorem leadingOnes_bounds_aux : ∀ n < 256,
    PVM.Blob.leadingOnes (UInt8.ofNat n) < 8 →
      2 ^ 8 - 2 ^ (8 - PVM.Blob.leadingOnes (UInt8.ofNat n)) ≤ n ∧
      n < 2 ^ 8 - 2 ^ (7 - PVM.Blob.leadingOnes (UInt8.ofNat n)) := by
  decide +kernel

theorem leadingOnes_bounds (b : UInt8) (h : PVM.Blob.leadingOnes b < 8) :
    2 ^ 8 - 2 ^ (8 - PVM.Blob.leadingOnes b) ≤ b.toNat ∧
      b.toNat < 2 ^ 8 - 2 ^ (7 - PVM.Blob.leadingOnes b) := by
  have := leadingOnes_bounds_aux b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  exact this h

/-- $\mathcal{E}^{-1}$ at offset `pos`, on the octets `l`: read the first octet `b`; `n` further octets
    follow, `n` being its number of leading ones (8 for all ones); `x` is the value they give; the
    result is `(x, pos + 1 + n)` if the `1 + n` octets are exactly $\mathcal{E}(x)$, else none. -/
theorem decodeNat?_ofList (l : List UInt8) (pos : Nat) :
    PVM.Blob.decodeNat? (ByteArray.mk l.toArray) pos =
      if h : pos < l.length then
        let b := l[pos]
        let k := PVM.Blob.leadingOnes b
        let n := if k = 8 then 8 else k
        if pos + 1 + n ≤ l.length then
          let rest := (l.drop (pos + 1)).take n
          let x := if k = 8 then PVM.Num.decodeLE rest
            else (b.toNat - (2 ^ 8 - 2 ^ (8 - k))) * 2 ^ (8 * k) + PVM.Num.decodeLE rest
          if JAM.Codec.nat x = (l.drop pos).take (1 + n) then some (x, pos + 1 + n) else none
        else none
      else none := by
  unfold PVM.Blob.decodeNat? PVM.Blob.slice?
  by_cases hp : pos < l.length
  · simp only [getElem?_ofList, List.getElem?_eq_getElem hp, hp, dite_true, size_ofList,
      extract_toList_ofList]
    simp only [Option.bind_some, bind]
    generalize PVM.Blob.leadingOnes l[pos] = k
    by_cases hk : k = 8
    · subst hk
      by_cases hb : pos + 1 + 8 ≤ l.length
      · simp [hb, JAM.Codec.nat, Nat.add_assoc]
      · simp [hb]
    · by_cases hb : pos + 1 + k ≤ l.length
      · simp [hk, show pos + (1 + k) ≤ l.length by omega, JAM.Codec.nat, Nat.add_assoc,
          show pos + (1 + k) - (pos + 1) = k by omega]
      · simp [hk, hb, show ¬ pos + (1 + k) ≤ l.length by omega]
  · simp [hp]

/-- $\mathcal{E}$ of a bit sequence (jam-lean `Codec.bits`), restated: octet $k$ packs bits
    $8k, \ldots, 8k + 7$ (false past the end), least significant first. -/
theorem bits_eq (bs : List Bool) : JAM.Codec.bits bs =
    (List.range ((bs.length + 7) / 8)).map fun k => UInt8.ofNat
      ((List.range 8).foldl (fun acc i => acc + (if bs.getD (8 * k + i) false then 2 ^ i else 0)) 0) := rfl

/-- $\encodecredentials{a}$ (jam-lean `encodeCredential`). -/
theorem encodeCredential_eq (a : List (Nat × JAM.Blob)) :
    JAM.encodeCredential a = JAM.Codec.varSeq (fun p => JAM.Codec.fixed 2 p.1 ++ JAM.Codec.blob p.2) a := rfl

/-- $\mathcal{E}(g)$ for a guarantee (jam-lean `Guarantee.encode`). -/
theorem guarantee_eq (g : JAM.Guarantee) :
    g.encode = g.report.encode ++ JAM.Codec.fixed 4 g.slot ++ JAM.encodeCredential g.credential := rfl

/-! ## The extrinsic and the block (jam-lean `JAM/Block.lean`) -/

/-- $\mathcal{E}$ of a boolean (jam-lean `Codec.bool`). -/
theorem bool_eq (b : Bool) : JAM.Codec.bool b = JAM.Codec.nat (if b then 1 else 0) := rfl

/-- A judgment $(v, \mathcal{E}_2(i), s)$ (jam-lean `Judgment.encode`). -/
theorem judgment_eq (j : JAM.Judgment) :
    j.encode = JAM.Codec.bool j.valid ++ JAM.Codec.fixed 2 j.index ++ JAM.Codec.blob j.signature := rfl

/-- $\mathcal{E}_D$ (jam-lean `Disputes.encode`). -/
theorem disputes_eq (d : JAM.Disputes) :
    d.encode =
      JAM.Codec.varSeq (fun v => JAM.Codec.blob v.target ++ JAM.Codec.fixed 4 v.age ++
        JAM.Codec.varSeq JAM.Judgment.encode v.votes) d.verdicts ++
      JAM.Codec.varSeq (fun c => JAM.Codec.blob c.target ++ JAM.Codec.blob c.key ++
        JAM.Codec.blob c.signature) d.culprits ++
      JAM.Codec.varSeq (fun f => JAM.Codec.blob f.target ++ JAM.Codec.bool f.valid ++
        JAM.Codec.blob f.key ++ JAM.Codec.blob f.signature) d.faults := rfl

/-- $\mathcal{E}_T$ (jam-lean `encodeTickets`). -/
theorem encodeTickets_eq (xs : List JAM.TicketProof) :
    JAM.encodeTickets xs = JAM.Codec.varSeq (fun t => JAM.Codec.fixed 1 t.attempt ++ JAM.Codec.blob t.proof) xs :=
  rfl

/-- $\mathcal{E}_P$ (jam-lean `encodePreimages`). -/
theorem encodePreimages_eq (xs : List JAM.Preimage) :
    JAM.encodePreimages xs = JAM.Codec.varSeq (fun p => JAM.Codec.fixed 4 p.requester ++ JAM.Codec.var p.blob) xs :=
  rfl

/-- $\mathcal{E}_G$ (jam-lean `encodeGuarantees`). -/
theorem encodeGuarantees_eq (xs : List JAM.Guarantee) :
    JAM.encodeGuarantees xs = JAM.Codec.varSeq JAM.Guarantee.encode xs := rfl

/-- $\mathcal{E}_A$ (jam-lean `encodeAssurances`). -/
theorem encodeAssurances_eq (xs : List JAM.Assurance) :
    JAM.encodeAssurances xs = JAM.Codec.varSeq (fun a => JAM.Codec.bits a.bitfield ++
      JAM.Codec.fixed 2 a.assurer ++ JAM.Codec.blob a.signature) xs := rfl

/-- $\mathcal{E}$ of the extrinsic (jam-lean `Extrinsic.encode`). -/
theorem extrinsic_eq (x : JAM.Extrinsic) :
    x.encode = JAM.encodeTickets x.tickets ++ JAM.encodePreimages x.preimages ++
      JAM.encodeGuarantees x.guarantees ++ JAM.encodeAssurances x.assurances ++ x.disputes.encode := rfl

/-- $\mathcal{E}(\mathbf{B})$ (jam-lean `Block.encode`). -/
theorem block_eq (b : JAM.Block) : b.encode = b.header.encode ++ b.extrinsic.encode := rfl

end Spec.Codec
