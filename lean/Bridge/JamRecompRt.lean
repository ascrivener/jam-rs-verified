import Generated.JamRecompRt.Funs
import Refines.JamRecompArm64.Backend

/-! # Bridge: the runtime's bases and placed module as plain Lean data

`basesOf` reads the Rust `Bases` field by field (`.bv`), and `placedOf` reads `Placed` field by
field (lists of `BitVec 64`). Nothing is computed. `basesOf_injective` and `placedOf_injective`
show that they lose nothing. -/

namespace Bridge.RecompRt

open Aeneas Aeneas.Std jam_recomp_rt

/-- The bases, as the Lean `Refines.JamRecompArm64.Bases`. -/
def basesOf (b : place.Bases) : Refines.JamRecompArm64.Bases :=
  ⟨b.code.bv, b.mem.bv, b.perm.bv, b.ctx.bv, b.djump.bv, b.exit.bv⟩

/-- The placed module's absolute addresses. -/
structure PlacedL where
  entryL : List (BitVec 64)
  entryC : List (BitVec 64)
  djump : List (BitVec 64)
  panic : BitVec 64
  call : BitVec 64

def placedOf (p : place.Placed) : PlacedL :=
  ⟨p.entry_l.val.map (·.bv), p.entry_c.val.map (·.bv), p.djump.val.map (·.bv), p.panic.bv,
    p.call.bv⟩

theorem u64_bv_injective : Function.Injective (fun x : U64 => x.bv) := by
  intro a b h; cases a; cases b; congr

theorem basesOf_injective : Function.Injective basesOf := by
  rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
  simp only [basesOf, Refines.JamRecompArm64.Bases.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [place.Bases.mk.injEq]
  exact ⟨u64_bv_injective h1, u64_bv_injective h2, u64_bv_injective h3, u64_bv_injective h4,
    u64_bv_injective h5, u64_bv_injective h6⟩

theorem vec_bv_injective {x y : alloc.vec.Vec U64} (h : x.val.map (·.bv) = y.val.map (·.bv)) :
    x = y :=
  Bridge.Recomp.vec_map_injective u64_bv_injective h

theorem placedOf_injective : Function.Injective placedOf := by
  rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h
  simp only [placedOf, PlacedL.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [place.Placed.mk.injEq]
  exact ⟨vec_bv_injective h1, vec_bv_injective h2, vec_bv_injective h3, u64_bv_injective h4,
    u64_bv_injective h5⟩

end Bridge.RecompRt
