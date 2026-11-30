import JAM.Keccak

/-! # Characterisations of jam-lean's Keccak-256 (GP §3.8, $\mathcal{H}_K$)

The refinement proofs use jam-lean's $\mathcal{H}_K$ only through these lemmas (CLAUDE.md, "Spec
layer"). They restate jam-lean's definitions in forms a Rust loop can be matched against: the round's
steps θ, ρ∘π, χ named (`theta`, `rhoPi`, `chi`), its `for` loops as folds; the 24 rounds and the
lane absorption as folds over `List.range`; the sponge with `domain = 0x01` unfolded. Each is proved
once, by unfolding. -/

namespace Spec.Keccak

open JAM.Keccak

/-- The round constants, entry by entry. -/
theorem rc_eq : rc = #v[
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008] := rfl

/-- The rotation offsets, entry by entry. -/
theorem rotations_eq : rotations = #v[
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14] := rfl

theorem rotl_eq (x n : UInt64) : rotl x n = if n = 0 then x else (x <<< n) ||| (x >>> (64 - n)) := rfl

/-- $\mathcal{H}_K$ = Keccak-256 outputs 32 octets, on every input. -/
theorem keccak256_size (m : ByteArray) : (JAM.Keccak.keccak256 m).size = 32 := by
  simp [JAM.Keccak.keccak256, JAM.Keccak.sponge256, ByteArray.size]

/-- θ's column parities $C[x]$. -/
def thetaC (a : Vector UInt64 25) : Vector UInt64 5 :=
  Vector.ofFn fun x => a[x.1] ^^^ a[x.1 + 5] ^^^ a[x.1 + 10] ^^^ a[x.1 + 15] ^^^ a[x.1 + 20]
/-- θ's $D[x] = C[x-1] \oplus \mathrm{rot}(C[x+1], 1)$. -/
def thetaD (c : Vector UInt64 5) : Vector UInt64 5 :=
  Vector.ofFn fun x => c[(x.1 + 4) % 5] ^^^ rotl c[(x.1 + 1) % 5] 1
/-- θ: each lane XORed with its column's $D$. -/
def theta (a : Vector UInt64 25) : Vector UInt64 25 :=
  Vector.ofFn fun i => a[i] ^^^ (thetaD (thetaC a))[i.1 % 5]

/-- One step of ρ∘π: $B[y, 2x + 3y] = \mathrm{rot}(A[x, y], r[x, y])$. -/
def rhoPiStep (a : Vector UInt64 25) (x : Nat) (b : Vector UInt64 25) (y : Nat) : Vector UInt64 25 :=
  b.setIfInBounds (y + 5 * ((2 * x + 3 * y) % 5)) (rotl a[x + 5 * y]! rotations[x + 5 * y]!)

/-- ρ and π: jam-lean's nested `for` loops as folds, from the zero state. -/
def rhoPi (a : Vector UInt64 25) : Vector UInt64 25 :=
  (List.range 5).foldl (fun b x => (List.range 5).foldl (rhoPiStep a x) b) (Vector.replicate 25 0)

/-- χ. -/
def chi (b : Vector UInt64 25) : Vector UInt64 25 :=
  Vector.ofFn fun i => b[i] ^^^ ((~~~ b[(i.1 % 5 + 1) % 5 + 5 * (i.1 / 5)]) &&& b[(i.1 % 5 + 2) % 5 + 5 * (i.1 / 5)])

/-- One round: θ, ρ∘π, χ, then ι. -/
theorem round_eq (a : Vector UInt64 25) (r : UInt64) :
    round a r = (chi (rhoPi (theta a))).set 0 ((chi (rhoPi (theta a)))[0] ^^^ r) := by
  have hset : ∀ (b : Vector UInt64 25) (i : Nat) (v : UInt64) (h : i < 25), b.set i v h = b.setIfInBounds i v := by
    intro b i v h; apply Vector.ext; intro j hj
    rw [Vector.getElem_set, Vector.getElem_setIfInBounds hj]
  unfold round
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl, bind_pure_comp,
    hset, map_pure, List.forIn'_pure_yield_eq_foldl]
  simp only [Std.Legacy.Range.size, List.range', List.attach, List.attachWith, List.pmap, List.foldl, rhoPi,
    rhoPiStep, show List.range 5 = [0, 1, 2, 3, 4] from rfl, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, Nat.reduceDiv]
  simp only [getElem!_pos, theta, thetaC, thetaD, chi, Id.run, pure, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul]
  rfl

/-- Lane `i` of a block, as `absorbLanes` reads it. -/
def laneOf (block : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun k (acc : UInt64) => (acc <<< 8) ||| (block.getD (8 * i + k) 0).toUInt64) 0

/-- Keccak-f[1600]: the 24 rounds as a fold. -/
theorem permuteLanes_eq (a : Vector UInt64 25) :
    permuteLanes a = (List.range 24).foldl (fun a i => round a (rc[i]!)) a := by
  unfold permuteLanes
  rw [Vector.foldl, ← Array.foldl_toList]
  rfl

/-- Absorbing a 136-octet block: XOR its 17 lanes, then permute. -/
theorem absorbLanes_eq (a : Vector UInt64 25) (block : List UInt8) (h : block.length = 136) :
    absorbLanes a block =
      permuteLanes ((List.range 17).foldl (fun a i => a.setIfInBounds i (a[i]! ^^^ laneOf block i)) a) := by
  unfold absorbLanes
  rw [h]
  apply congrArg permuteLanes
  rw [show 136 / 8 = 17 from rfl]
  refine congrArg (fun f => List.foldl f a (List.range 17)) ?_
  funext b i
  simp only [laneOf]
  split
  · rename_i hi
    apply Vector.ext; intro j hj
    rw [Vector.getElem_set, Vector.getElem_setIfInBounds hj, getElem!_pos b i hi]
  · rename_i hi
    apply Vector.ext; intro j hj
    rw [Vector.getElem_setIfInBounds hj]
    simp only [show ¬ i = j by omega, ite_false]

/-- $\mathcal{H}_K$: the sponge with the Keccak domain octet `0x01`, unfolded. -/
theorem keccak256_eq (msg : ByteArray) :
    keccak256 msg =
      let m := msg.toList
      let full := m.length / 136
      let a := (List.range full).foldl (fun a k => absorbLanes a ((m.drop (136 * k)).take 136))
        (Vector.replicate 25 (0 : UInt64))
      let rest := m.drop (136 * full)
      let padded := (rest ++ [0x01] ++ List.replicate (136 - rest.length - 1) 0).set (136 - 1)
        ((if rest.length = 136 - 1 then 0x01 else 0) ||| 0x80)
      let a := absorbLanes a padded
      ⟨(List.ofFn fun (k : Fin 32) => (a[k.1 / 8] >>> (8 * (k.1 % 8)).toUInt64).toUInt8).toArray⟩ := rfl

end Spec.Keccak
