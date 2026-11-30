import JamCrypto.RingTranscript
import Spec.Keccak

/-! # Characterisation lemmas for jam-lean's SHAKE128 (`JamCrypto/RingTranscript.lean`)

`Refines/JamHash/Shake.lean` uses `JamCrypto.Ring.shake128` only through `shake128_eq`. -/

open JAM.Keccak

namespace Spec.Shake128

/-- One squeeze step of jam-lean's inner loop: append octet `k` of the state if fewer than `n`
    octets are out. -/
def sqOctet (n : Nat) (a : Array UInt64) (out : Array UInt8) (k : Nat) : Array UInt8 :=
  if out.size < n then out.push (a[k / 8]! >>> (8 * (k % 8)).toUInt64).toUInt8 else out

/-- One squeeze block: 168 octets (while fewer than `n` are out), then permute if more are
    needed. -/
def sqBlock (n : Nat) (st : Array UInt64 × Array UInt8) : Array UInt64 × Array UInt8 :=
  let out := (List.range 168).foldl (sqOctet n st.1) st.2
  if out.size < n then (permute st.1, out) else (st.1, out)

theorem shake128_eq (msg : List UInt8) (n : Nat) :
    JamCrypto.Ring.shake128 msg n =
      let full := msg.length / 168
      let st := (List.range full).foldl (fun (st : Array UInt64 × List UInt8) _ =>
        (absorb st.1 (st.2.take 168), st.2.drop 168)) (Array.replicate 25 0, msg)
      let rest := st.2
      let padded := (rest ++ [0x1f] ++ List.replicate (168 - rest.length - 1) 0).set (168 - 1)
        ((if rest.length = 168 - 1 then 0x1f else 0) ||| 0x80)
      let a := absorb st.1 padded
      ((List.range ((n + 168 - 1) / 168)).foldl (fun st _ => sqBlock n st) (a, Array.mkEmpty n)).2.toList := by
  unfold JamCrypto.Ring.shake128
  have hif : ∀ (c : Prop) [Decidable c] (x y : Array UInt8),
      (if c then (pure (ForInStep.yield x) : Id (ForInStep (Array UInt8))) else pure (ForInStep.yield y)) =
        pure (ForInStep.yield (if c then x else y)) := by
    intro c _ x y; split <;> rfl
  have hif2 : ∀ (c : Prop) [Decidable c] (x y : Array UInt64 × Array UInt8),
      (if c then (pure (ForInStep.yield x) : Id (ForInStep (Array UInt64 × Array UInt8))) else pure (ForInStep.yield y)) =
        pure (ForInStep.yield (if c then x else y)) := by
    intro c _ x y; split <;> rfl
  simp only [Id.run, hif, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size,
    bind_pure_comp, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  simp only [hif2, List.forIn_pure_yield_eq_foldl, map_pure]
  rfl

/-- `permute` on a 25-lane array is `permuteLanes`. -/
theorem permute_toArray (v : Vector UInt64 25) : permute v.toArray = (permuteLanes v).toArray := by
  unfold permute; rw [lanes_toArray]

/-- One XOR step of `absorb` on an array, as the vector step. -/
theorem xor_step_toArray (v : Vector UInt64 25) (i : Nat) (w : UInt64) :
    (if h : i < v.toArray.size then v.toArray.set i (v.toArray[i] ^^^ w) else v.toArray) =
      (v.setIfInBounds i (v[i]! ^^^ w)).toArray := by
  split
  · rename_i hi
    have hi' : i < 25 := by simpa using hi
    rw [Vector.toArray_setIfInBounds, getElem!_pos v i hi']
    simp [Array.setIfInBounds]
    intro h; omega
  · rename_i hi
    have hi' : ¬ i < 25 := by simpa using hi
    rw [Vector.toArray_setIfInBounds]
    simp [Array.setIfInBounds]
    intro h; exact absurd h hi'

/-- Absorbing a 168-octet block into 25 lanes: XOR its 21 lanes, then permute. -/
def absorbV (v : Vector UInt64 25) (block : List UInt8) : Vector UInt64 25 :=
  permuteLanes ((List.range 21).foldl
    (fun a i => a.setIfInBounds i (a[i]! ^^^ Spec.Keccak.laneOf block i)) v)

/-- jam-lean's `absorb` of a 168-octet block, on a 25-lane array, is `absorbV`. -/
theorem absorb_toArray (v : Vector UInt64 25) (block : List UInt8) (h : block.length = 168) :
    absorb v.toArray block = (absorbV v block).toArray := by
  unfold absorb absorbV
  rw [h, show 168 / 8 = 21 from rfl, ← permute_toArray]
  apply congrArg permute
  generalize List.range 21 = l
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    exact congrArg (fun a => List.foldl _ a l) (xor_step_toArray v i _)

/-- The full-block absorption of `shake128_eq`, as a fold over block indices on 25 lanes. -/
theorem absorbAll_eq (msg : List UInt8) (full : Nat) (h : 168 * full ≤ msg.length) :
    (List.range full).foldl (fun (st : Array UInt64 × List UInt8) _ =>
        (absorb st.1 (st.2.take 168), st.2.drop 168)) (Array.replicate 25 0, msg) =
      (((List.range full).foldl (fun A k => absorbV A ((msg.drop (168 * k)).take 168))
        (Vector.replicate 25 0)).toArray, msg.drop (168 * full)) := by
  induction full with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [absorb_toArray _ _ (by simp; omega), List.drop_drop]
    congr 2

end Spec.Shake128