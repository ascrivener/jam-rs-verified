import Spec.JamPvm.Memory

/-! # Facts about jam-lean's memory used by the native memory's contract (`native_memOK`)

Read after write, the page map after `setPages p 1`, and the empty memory. Stated and proved once
here (Spec layer); `Refines/JamRecompRt/NativeMem.lean` uses only these. -/

namespace Spec.Recomp

open PVM

theorem write_read (μ : Memory) (i j : Nat) (v : UInt8) :
    (μ.write i v).read j = if i % 2 ^ 32 = j % 2 ^ 32 then v else μ.read j :=
  Memory.read_write μ i j v

theorem write_pages (μ : Memory) (i : Nat) (v : UInt8) : (μ.write i v).pages = μ.pages := by
  rw [Spec.Pvm.write_eq]

theorem setPages_one_pages (μ : Memory) (p q : Nat) (acc : Option Access) :
    (μ.setPages p 1 acc).pages[q]? = if q = p then acc else μ.pages[q]? := by
  rw [Spec.Pvm.setPages_one]
  cases acc with
  | none =>
    simp only [Std.ExtTreeMap.getElem?_erase]
    by_cases h : q = p
    · subst h; simp
    · have : ¬ compare p q = .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      simp [h, this]
  | some a =>
    simp only [Std.ExtTreeMap.getElem?_insert]
    by_cases h : q = p
    · subst h; simp
    · have : ¬ compare p q = .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      simp [h, this]

theorem setPages_one_read (μ : Memory) (p i : Nat) (acc : Option Access) :
    (μ.setPages p 1 acc).read i = μ.read i := by
  rw [Spec.Pvm.setPages_one]; cases acc <;> rfl

theorem empty_read (i : Nat) : Memory.empty.read i = 0 := by
  rw [Spec.Pvm.read_eq, Spec.Pvm.empty_eq]; simp

theorem empty_pages (k : Nat) : Memory.empty.pages[k]? = none := by
  rw [Spec.Pvm.empty_eq]; simp

end Spec.Recomp
