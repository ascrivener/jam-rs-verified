import PVM.Invocation
import Spec.ByteArray
import Spec.JamCodec
import Spec.JamPvm.Memory
import Mathlib.Tactic

/-! # Characterisation of jam-lean's standard program initialisation $Y$ (GP v0.8.1 §A.7)

`Refines/JamPvm/Init.lean` uses jam-lean's `JamBlob.parse?`, `skipMetadata?`, `validJamBlob?`,
`initialRegs`, `initialMemory` and `Memory.setPages` only through these lemmas. They restate the
definitions on octet lists, check by check. One lemma is an observation about the paper:
`standardInit_fit_never_fails` shows that the fit check of $Y$ (GP v0.8.1 §A.7) never rejects a blob that
decodes. -/

namespace Spec.Pvm

open PVM

/-- $\mathcal{E}^{-1}_n$ of the octets `l[pos .. pos + n)`. -/
def le (l : List UInt8) (pos n : Nat) : Nat := Num.decodeLE ((l.drop pos).take n)

/-- `JamBlob.parse?` on the octets `l`, check by check:
    $\mathcal{E}_3(|\mathbf{o}|), \mathcal{E}_3(|\mathbf{w}|), \mathcal{E}_2(z), \mathcal{E}_3(s)$, then $\mathbf{o}$, $\mathbf{w}$, $\mathcal{E}_4(|\mathbf{p}|)$, and $\mathbf{p}$ exactly to the end. -/
theorem jamBlobParse?_ofList (l : List UInt8) :
    JamBlob.parse? ⟨l.toArray⟩ =
      if l.length < 11 then none
      else if l.length - 11 < le l 0 3 then none
      else if l.length - (11 + le l 0 3) < le l 3 3 then none
      else if l.length - (11 + le l 0 3 + le l 3 3) < 4 then none
      else if l.length - (11 + le l 0 3 + le l 3 3 + 4) ≠ le l (11 + le l 0 3 + le l 3 3) 4 then none
      else some ⟨⟨((l.drop 11).take (le l 0 3)).toArray⟩,
        ⟨((l.drop (11 + le l 0 3)).take (le l 3 3)).toArray⟩, le l 6 2, le l 8 3,
        ⟨((l.drop (11 + le l 0 3 + le l 3 3 + 4)).take (le l (11 + le l 0 3 + le l 3 3) 4)).toArray⟩⟩ := by
  unfold JamBlob.parse? Blob.slice?
  simp only [Spec.size_ofList, Spec.extract_toList_ofList, Nat.add_sub_cancel_left, le, Nat.zero_add,
    List.drop_zero]
  by_cases h11 : l.length < 11
  · rw [ite_eq_left h11]
    by_cases h3 : 3 ≤ l.length <;> by_cases h6 : 3 + 3 ≤ l.length <;> by_cases h8 : 6 + 2 ≤ l.length <;>
      simp [h3, h6, h8, show ¬ (8 + 3 ≤ l.length) by omega]
  · rw [ite_eq_right h11]
    simp only [show 3 ≤ l.length by omega, show 3 + 3 ≤ l.length by omega,
      show 6 + 2 ≤ l.length by omega, show 8 + 3 ≤ l.length by omega, ite_true, Nat.sub_zero,
      Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    by_cases ho : l.length - 11 < Num.decodeLE (List.take 3 l)
    · simp [ho, show ¬ (11 + Num.decodeLE (List.take 3 l) ≤ l.length) by omega]
    · simp only [ho, show 11 + Num.decodeLE (List.take 3 l) ≤ l.length by omega, ite_true, ite_false,
        Option.bind_some]
      by_cases hw : l.length - (11 + Num.decodeLE (List.take 3 l)) < Num.decodeLE (List.take 3 (List.drop 3 l))
      · simp [hw, show ¬ (11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l)) ≤ l.length) by omega]
      · simp only [hw, show 11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l)) ≤ l.length by omega,
          ite_true, ite_false, Option.bind_some]
        by_cases h4 : l.length - (11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l))) < 4
        · simp [h4, show ¬ (11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l)) + 4 ≤ l.length) by omega]
        · simp only [h4, show 11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l)) + 4 ≤ l.length by omega,
            ite_true, ite_false, Option.map_some, Option.bind_some]
          by_cases hp : l.length - (11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l)) + 4) ≠
              Num.decodeLE (List.take 4 (List.drop (11 + Num.decodeLE (List.take 3 l) + Num.decodeLE (List.take 3 (List.drop 3 l))) l))
          · rw [if_pos (by omega), ite_eq_left hp]; rfl
          · rw [if_neg (by omega), ite_eq_right hp, if_pos (by omega)]; rfl

theorem ofList_ext {l l' : List UInt8} (h : l = l') : (⟨l.toArray⟩ : ByteArray) = ⟨l'.toArray⟩ := by
  rw [h]

theorem ofList_toList (b : ByteArray) : (⟨b.toList.toArray⟩ : ByteArray) = b := by
  cases b with
  | mk d => simp [Spec.toList_eq_data]

/-- `skipMetadata?` on the octets `l`: $\mathcal{E}(|\mathbf{m}|)$, then the octets after $\mathbf{m}$. -/
theorem skipMetadata?_ofList (l : List UInt8) :
    skipMetadata? ⟨l.toArray⟩ =
      match Blob.decodeNat? ⟨l.toArray⟩ 0 with
      | none => none
      | some (mLen, pos) => if pos + mLen > l.length then none else some ⟨(l.drop (pos + mLen)).toArray⟩ := by
  unfold skipMetadata?
  rcases Blob.decodeNat? ⟨l.toArray⟩ 0 with _ | ⟨mLen, pos⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Spec.size_ofList]
    split
    · rfl
    · congr 1
      rw [← ofList_toList (ByteArray.extract _ _ _), Spec.extract_toList_ofList]
      apply ofList_ext
      rw [List.take_of_length_le (by simp)]

theorem parseStd?_eq (b : ByteArray) : JamBlob.parseStd? b = (skipMetadata? b).bind JamBlob.parse? := rfl

theorem le_lt (l : List UInt8) (pos n : Nat) : le l pos n < 256 ^ n := by
  have h1 := Spec.Codec.decodeLE_lt ((l.drop pos).take n)
  have h2 : ((l.drop pos).take n).length ≤ n := by simp
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

/-- The field widths of a decoded blob: $|\mathbf{o}|, |\mathbf{w}|, s < 2^{24}$ ($\mathcal{E}_3$) and $z < 2^{16}$ ($\mathcal{E}_2$). -/
theorem parse?_bounds {b : ByteArray} {jb : JamBlob} (h : JamBlob.parse? b = some jb) :
    jb.ro.size < 2 ^ 24 ∧ jb.rw.size < 2 ^ 24 ∧ jb.heapPages < 2 ^ 16 ∧ jb.stackSize < 2 ^ 24 := by
  rw [← ofList_toList b, jamBlobParse?_ofList] at h
  have h0 := le_lt b.toList 0 3
  have h3 := le_lt b.toList 3 3
  have h6 := le_lt b.toList 6 2
  have h8 := le_lt b.toList 8 3
  split_ifs at h
  cases h
  simp only [Spec.size_ofList, List.length_take]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at h0 h3 h6 h8 ⊢ <;> omega

theorem parseStd?_bounds {b : ByteArray} {jb : JamBlob} (h : JamBlob.parseStd? b = some jb) :
    jb.ro.size < 2 ^ 24 ∧ jb.rw.size < 2 ^ 24 ∧ jb.heapPages < 2 ^ 16 ∧ jb.stackSize < 2 ^ 24 := by
  rw [parseStd?_eq] at h
  rcases hs : skipMetadata? b with _ | b'
  · simp [hs] at h
  · simp only [hs, Option.bind_some] at h
    exact parse?_bounds h

theorem roundZone_eq (x : Nat) : roundZone x = 65536 * ((x + 65535) / 65536) := by
  unfold roundZone zoneSize; norm_num
theorem roundPage_eq (x : Nat) : roundPage x = 4096 * ((x + 4095) / 4096) := by
  unfold roundPage pageSize; norm_num

/-- **Observation on GP v0.8.1 §A.7.** $Y$'s fit check
    $5\mathsf{Z}_Z + Z(|\mathbf{o}|) + Z(|\mathbf{w}| + z\mathsf{Z}_P) + Z(s) + \mathsf{Z}_I \le 2^{32}$ holds for every blob that
    decodes: the field widths bound the sum by about $2^{28} + 2^{26}$. So `validJamBlob?` rejects only
    over-long arguments and blobs that do not decode. -/
theorem standardInit_fit_never_fails {b : ByteArray} {jb : JamBlob} (h : JamBlob.parseStd? b = some jb) :
    ¬ (5 * zoneSize + roundZone jb.ro.size + roundZone (jb.rw.size + jb.heapPages * pageSize) +
        roundZone jb.stackSize + inputSize > 2 ^ 32) := by
  obtain ⟨h1, h2, h3, h4⟩ := parseStd?_bounds h
  simp only [roundZone_eq, zoneSize, inputSize, pageSize]
  omega

/-- The checks of $Y$ (GP v0.8.1 §A.7): the argument bound, decoding, and the fit check. -/
theorem validJamBlob?_eq (b a : ByteArray) :
    validJamBlob? b a =
      if a.size > inputSize then none
      else (JamBlob.parseStd? b).bind fun jb =>
        if 5 * zoneSize + roundZone jb.ro.size + roundZone (jb.rw.size + jb.heapPages * pageSize) +
            roundZone jb.stackSize + inputSize > 2 ^ 32 then none
        else some jb := by
  unfold validJamBlob?; exact Eq.refl _

/-- $Y$ (GP v0.8.1 §A.7): the checks, then the PVM blob, the registers and the RAM. -/
theorem standardInit_eq (b a : ByteArray) :
    standardInit b a = (validJamBlob? b a).map fun jb => (jb.code, initialRegs a, initialMemory jb a) := by
  unfold standardInit; exact Eq.refl _

theorem inputSize_eq : inputSize = 2 ^ 24 := rfl
theorem zoneSize_eq : zoneSize = 2 ^ 16 := rfl
theorem pageSize_eq : pageSize = 2 ^ 12 := rfl

theorem stackEnd_eq : stackEnd = 2 ^ 32 - 2 * 2 ^ 16 - 2 ^ 24 := by
  unfold stackEnd zoneSize inputSize; rfl
theorem argStart_eq : argStart = 2 ^ 32 - 2 ^ 16 - 2 ^ 24 := by
  unfold argStart zoneSize inputSize; rfl

/-- The RAM of GP eq. `memlayout`, as jam-lean builds it: four page ranges, then three writes. -/
theorem initialMemory_eq (jb : JamBlob) (a : ByteArray) :
    initialMemory jb a =
      ((((((Memory.empty.setPages 16 (roundPage jb.ro.size / 4096) (some .read)).setPages
        ((2 * 2 ^ 16 + roundZone jb.ro.size) / 4096) (roundPage jb.rw.size / 4096 + jb.heapPages) (some .write)).setPages
        ((stackEnd - roundPage jb.stackSize) / 4096) (roundPage jb.stackSize / 4096) (some .write)).setPages
        (argStart / 4096) (roundPage a.size / 4096) (some .read)).writeN (2 ^ 16) jb.ro.toList).writeN
        (2 * 2 ^ 16 + roundZone jb.ro.size) jb.rw.toList).writeN argStart a.toList := rfl

/-- The registers of GP eq. `registers`, as a list. -/
theorem initialRegs_toList (a : ByteArray) :
    (initialRegs a).toList = [UInt64.ofNat (2 ^ 32 - 2 ^ 16), UInt64.ofNat stackEnd, 0, 0, 0, 0, 0,
      UInt64.ofNat argStart, UInt64.ofNat a.size, 0, 0, 0, 0] := by
  rfl

theorem setPages_zero (μ : Memory) (first : Nat) (acc : Option Access) : μ.setPages first 0 acc = μ := rfl

/-- One more page: the page map with page `first + n` set. -/
theorem setPages_succ (μ : Memory) (first n : Nat) (acc : Access) :
    μ.setPages first (n + 1) (some acc) =
      { μ.setPages first n (some acc) with pages := (μ.setPages first n (some acc)).pages.insert (first + n) acc } := by
  simp [Memory.setPages, List.range_succ, List.foldl_append]

theorem writeN_append (μ : Memory) (a : Nat) (xs ys : List UInt8) :
    μ.writeN a (xs ++ ys) = (μ.writeN a xs).writeN (a + xs.length) ys := by
  induction xs generalizing μ a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, writeN_cons, ih, List.length_cons]; congr 1; omega

end Spec.Pvm
