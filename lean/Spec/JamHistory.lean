import JAM.History
import Spec.ByteArray

/-! # Characterisations of jam-lean's recent history (GP v0.8.1 §7, Appendix E)

The refinement proofs in `Refines/JamHistory.lean` use only the lemmas here, never jam-lean's
definitions directly. -/

namespace Spec.History

open JAM

variable (H : ByteArray → ByteArray)

/-- $P(\mathbf{r}, l, n, H)$ at an empty peak: it takes the carry. -/
theorem place_none (r : MMR) (l : List UInt8) (n : Nat) (hn : n < r.length) (h : r[n] = none) :
    MMR.place H r l n = r.set n (some l) := by
  rw [MMR.place]; simp [hn, h]

/-- $P$ at a present peak $p$: the peak is cleared and $H(p \frown l)$ is carried to peak $n+1$. -/
theorem place_some (r : MMR) (l p : List UInt8) (n : Nat) (hn : n < r.length) (h : r[n] = some p) :
    MMR.place H r l n = MMR.place H (r.set n none) (H ⟨(p ++ l).toArray⟩).toList (n + 1) := by
  rw [MMR.place]; simp [hn, h]

/-- $P$ past the last peak: a new peak holds the carry. -/
theorem place_end (r : MMR) (l : List UInt8) (n : Nat) (hn : ¬ n < r.length) :
    MMR.place H r l n = r ++ [some l] := by
  rw [MMR.place]; simp [hn]

/-- $\mathcal{A}(\mathbf{r}, l, H) = P(\mathbf{r}, l, 0, H)$. -/
theorem append_eq (r : MMR) (l : List UInt8) : MMR.append H r l = MMR.place H r l 0 := rfl

/-- The prefix `$peak` as octets. -/
theorem peakPrefix_eq : MMR.peakPrefix = [112, 101, 97, 107] := by
  simp only [MMR.peakPrefix, String.toUTF8]
  rw [← String.utf8Encode_toList]
  simp [List.utf8Encode, String.utf8EncodeChar]
  rw [Spec.toList_eq_data]; simp [List.toByteArray, List.toByteArray.loop]

/-- The prefix `$node` as octets. -/
theorem nodePrefix_eq : Merkle.nodePrefix = [110, 111, 100, 101] := by
  simp only [Merkle.nodePrefix, String.toUTF8]
  rw [← String.utf8Encode_toList]
  simp [List.utf8Encode, String.utf8EncodeChar]
  rw [Spec.toList_eq_data]; simp [List.toByteArray, List.toByteArray.loop]

/-- $P$ adds at most one peak. -/
theorem place_length_le (r : MMR) (l : List UInt8) (n : Nat) :
    (MMR.place H r l n).length ≤ r.length + 1 := by
  induction r, l, n using MMR.place.induct H with
  | case1 r l n hn hnone => rw [place_none H r l n hn hnone]; simp
  | case2 r l n hn p hp ih =>
    rw [place_some H r l p n hn hp]; simpa using ih
  | case3 r l n hn => rw [place_end H r l n hn]; simp

/-- $\mathcal{A}$ adds at most one peak: a belt that has taken $k$ appends from empty has at most $k$
    peaks. -/
theorem append_length_le (r : MMR) (l : List UInt8) : (MMR.append H r l).length ≤ r.length + 1 :=
  place_length_le H r l 0

/-- One step of the super-peak fold: $\mathcal{H}_K(\mathtt{\$peak} \frown a \frown x)$. -/
def peakStep (a x : List UInt8) : List UInt8 :=
  (Keccak.keccak256 ⟨(MMR.peakPrefix ++ a ++ x).toArray⟩).toList

theorem superPeakRev_append (h0 : List UInt8) (L : List (List UInt8)) :
    MMR.superPeakRev (L ++ [h0]) = L.reverse.foldl peakStep h0 := by
  induction L with
  | nil => simp [MMR.superPeakRev]
  | cons x L ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    have hne : L ++ [h0] ≠ [] := by simp
    rw [List.cons_append]
    match hm : L ++ [h0], hne with
    | y :: ys, _ => rw [MMR.superPeakRev] <;> first | rfl | simp

theorem superPeakRev_reverse (h0 : List UInt8) (rest : List (List UInt8)) :
    MMR.superPeakRev (h0 :: rest).reverse = rest.foldl peakStep h0 := by
  rw [List.reverse_cons, superPeakRev_append, List.reverse_reverse]

/-- $\mathcal{M}_R(\mathbf{b})$ (GP Appendix E): the zero hash with no present peaks; otherwise the left
    fold of `peakStep` over the present peaks, starting from the first. -/
theorem superPeak_eq (b : MMR) :
    MMR.superPeak b = match b.filterMap id with
      | [] => zeroHash
      | h0 :: rest => rest.foldl peakStep h0 := by
  unfold MMR.superPeak
  split
  · rename_i h; rw [h]; rfl
  · rename_i h0 rest h; rw [h, superPeakRev_reverse]

/-- $N$ of no items is the zero hash. -/
theorem node_nil (fuel : Nat) : Merkle.node H fuel [] = zeroHash := by
  cases fuel <;> rfl

/-- $N$ of one item is the item. -/
theorem node_single (fuel : Nat) (x : List UInt8) : Merkle.node H fuel [x] = x := by
  cases fuel <;> rfl

/-- $N$ of two or more items with no fuel left is the zero hash. -/
theorem node_zero (v : List (List UInt8)) (h : 2 ≤ v.length) : Merkle.node H 0 v = zeroHash := by
  match v, h with
  | _ :: _ :: _, _ => rfl

/-- $N$ of two or more items (GP eq. `merklenode`). -/
theorem node_succ (fuel : Nat) (v : List (List UInt8)) (h : 2 ≤ v.length) :
    Merkle.node H (fuel + 1) v =
      (H ⟨(Merkle.nodePrefix ++ Merkle.node H fuel (v.take ((v.length + 1) / 2)) ++
        Merkle.node H fuel (v.drop ((v.length + 1) / 2))).toArray⟩).toList := by
  match v, h with
  | _ :: _ :: _, _ => rfl

/-- $\mathcal{M}_B$ of one item is its hash. -/
theorem root_single (x : List UInt8) : Merkle.root H [x] = (H ⟨x.toArray⟩).toList := rfl

/-- $\mathcal{M}_B$ of any other list is $N$ with fuel $|\mathbf{v}|$. -/
theorem root_ne_single (v : List (List UInt8)) (h : v.length ≠ 1) :
    Merkle.root H v = Merkle.node H v.length v := by
  match v, h with
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl

/-- $\mathcal{E}_4(q)$: the four low octets of $q$, little-endian. -/
theorem fixed4_eq (q : Nat) :
    Codec.fixed 4 q =
      [UInt8.ofNat (q % 256), UInt8.ofNat (q / 256 % 256), UInt8.ofNat (q / 65536 % 256),
        UInt8.ofNat (q / 16777216 % 256)] := by
  simp [Codec.fixed, PVM.Num.encodeLE, Nat.div_div_eq_div_mul]

/-- The accumulation-output root (GP v0.8.1 eq. `accoutbeltdef`). -/
theorem accOutRoot_eq (theta : List (Nat × List UInt8)) :
    accOutRoot theta = Merkle.root Keccak.keccak256 (theta.map fun (s, h) => Codec.fixed 4 s ++ h) :=
  rfl

/-- $\beta_H^\dagger$ (GP eq. `correctlaststateroot`). -/
theorem withParentRoot_eq (h : List RecentBlock) (r : List UInt8) :
    Recent.withParentRoot h r = match h.getLast? with
      | none => h
      | some b => h.dropLast ++ [{ b with stateRoot := r }] := rfl

/-- $\beta'$ (GP v0.8.1 §7). -/
theorem recentHistoryOf_eq (params : Params) (dagger : List RecentBlock) (beltPre : MMR)
    (i : HistoryInput) :
    recentHistoryOf params dagger beltPre i =
      let belt := MMR.append Keccak.keccak256 beltPre i.accRoot
      let entry : RecentBlock :=
        { headerHash := i.headerHash, stateRoot := zeroHash, accRoot := MMR.superPeak belt,
          slot := i.slot, reported := Std.ExtTreeMap.ofList i.reported }
      let h := dagger ++ [entry]
      { history := h.drop (h.length - params.recentHistoryLen), belt } := rfl

/-- $\mathcal{E}_M$ (GP eq. E.9), restated: the length, then each peak as $0$ or $1 \frown h$. -/
theorem mmrEncode_eq (b : JAM.MMR) :
    JAM.MMR.encode b = JAM.Codec.nat b.length ++ (b.map (JAM.Codec.opt id)).flatten := rfl

theorem opt_none : JAM.Codec.opt (id : List UInt8 → List UInt8) none = [0] := rfl
theorem opt_some (h : List UInt8) : JAM.Codec.opt id (some h) = 1 :: h := rfl

end Spec.History
