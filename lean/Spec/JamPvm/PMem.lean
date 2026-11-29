import PVM.Memory

/-! # Characterisation of jam-lean's `setPages` for one page

`Refines/JamPvm/PMem.lean` uses jam-lean's `PVM.Memory.setPages` only through this lemma. The other
memory operations are used through `Spec/JamPvm/Memory.lean`. -/

namespace Spec.Pvm

open PVM

/-- Setting the mode of one page inserts it into the page map, or erases it for $\emptyset$. -/
theorem setPages_one (μ : Memory) (p : Nat) (acc : Option Access) :
    μ.setPages p 1 acc =
      { μ with pages := match acc with
        | some a => μ.pages.insert p a
        | none => μ.pages.erase p } := by
  cases acc <;> simp [Memory.setPages]

end Spec.Pvm
