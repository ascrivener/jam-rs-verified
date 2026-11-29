import Generated.JamRecompArm64.Funs

/-! # Bridge: the compiled `Module` as plain Lean data

`moduleOf` reads the Rust `Module` (code bytes, the two entry tables, the djump table and the stub
offsets) field by field, with nothing computed. `moduleOf_injective` shows it loses nothing. -/

namespace Bridge.Recomp

open Aeneas Aeneas.Std jam_recomp_arm64

/-- The stub offsets. -/
structure StubsL where
  panic : Nat
  exit : Nat
  memSlow : Nat
  call : Nat
  deriving DecidableEq

def stubsOf (s : module.StubOffsets) : StubsL :=
  ⟨s.panic.val, s.exit.val, s.mem_slow.val, s.call.val⟩

/-- A compiled module: code bytes, entries (offsets) per index, djump table (offsets), stubs. -/
structure ModuleL where
  code : List (BitVec 8)
  entryL : List Nat
  entryC : List Nat
  djump : List Nat
  stubs : StubsL

def moduleOf (m : module.Module) : ModuleL :=
  ⟨m.code.val.map (·.bv), m.entry_l.val.map (·.val), m.entry_c.val.map (·.val),
    m.djump.val.map (·.val), stubsOf m.stubs⟩

theorem u64_val_injective : Function.Injective (fun x : U64 => x.val) := by
  intro a b h
  cases a; cases b
  simp only [UScalar.val] at h
  congr
  exact BitVec.eq_of_toNat_eq h

theorem u8_bv_injective : Function.Injective (fun x : U8 => x.bv) := by
  intro a b h; cases a; cases b; congr

theorem stubsOf_injective : Function.Injective stubsOf := by
  rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
  simp only [stubsOf, StubsL.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [u64_val_injective h1, u64_val_injective h2, u64_val_injective h3, u64_val_injective h4]

theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, list_map_inj hf h.2]

theorem vec_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (fun v : alloc.vec.Vec α => v.val.map f) := by
  intro a b h
  exact alloc.vec.Vec.ext a b (list_map_inj hf (l₁ := a.val) (l₂ := b.val) h)

/-- `moduleOf` is lossless. -/
theorem moduleOf_injective : Function.Injective moduleOf := by
  rintro ⟨c1, l1, k1, d1, s1⟩ ⟨c2, l2, k2, d2, s2⟩ h
  simp only [moduleOf, ModuleL.mk.injEq] at h
  obtain ⟨hc, hl, hk, hd, hs⟩ := h
  rw [vec_map_injective u8_bv_injective hc, vec_map_injective u64_val_injective hl,
    vec_map_injective u64_val_injective hk, vec_map_injective u64_val_injective hd,
    stubsOf_injective hs]

end Bridge.Recomp
