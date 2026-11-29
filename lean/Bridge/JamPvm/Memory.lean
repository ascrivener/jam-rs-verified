import Generated.JamPvm.Funs
import Spec.JamPvm.Memory

/-! # PVM memory: the Rust `Memory` ↔ jam-lean's `PVM.Memory`

The Rust `Memory` (`crates/jam-pvm/src/memory.rs`) holds RAM page by page:
- `perms`: one access mode per page (`Perm::None`, `Read`, `Write`), $2^{20}$ entries;
- `dirs`: $2^{10}$ directories of $2^{10}$ page slots; page $p$ is slot $p \bmod 2^{10}$ of directory
  $\lfloor p / 2^{10} \rfloor$. An allocated page holds its $\mathsf{Z}_P$ octets `data` and the offsets
  written, `mark`.

`memoryOf` translates it to jam-lean's $\mu$:
- the octet map has an entry at address $i$ exactly when the page of $i$ is allocated and `mark` is
  set at $i$'s offset, and the entry is `data` at that offset (`cell`). `mark` is the presence tag of
  jam-lean's entry; no octet is dropped for its value;
- the page map has an entry at page $p$ exactly when `perms[p]` is `Read` or `Write` (`permOf`,
  constructor to constructor; `Perm::None` is absence).

Both maps are read through `ofList` from lists in strictly ascending key order (by construction: they
enumerate addresses and pages in order). `ofList` forgets order and duplicates, so this is the bridge
rule's one exception: `memoryOf` is injective on memories satisfying `MemInv`
(`memoryOf_injective_of_inv`), which `Memory::empty` establishes and every operation keeps
(`Refines/JamPvm/Memory.lean`). The invariant rules out the two ways the Rust could hold more than
jam-lean's $\mu$: an octet that is unmarked but non-zero, and an allocated page (or directory) with
nothing written in it. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

open jam_pvm

/-- An octet as jam-lean's `UInt8` (lossless: `b.val < 256`). -/
def byte (b : U8) : UInt8 := UInt8.ofNat b.val

theorem byte_toNat (b : U8) : (byte b).toNat = b.val := by
  simp only [byte, UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem byte_injective : Function.Injective byte := by
  intro a b h
  have := congrArg UInt8.toNat h
  rw [byte_toNat, byte_toNat] at this
  exact UScalar.eq_of_val_eq this

/-- A page access mode as jam-lean's: `None` is absence from the page map. -/
def permOf : memory.Perm → Option PVM.Access
  | .None => none
  | .Read => some .read
  | .Write => some .write

theorem permOf_injective : Function.Injective permOf := by
  intro a b h; cases a <;> cases b <;> simp_all [permOf]

/-- The page with index `p`, if allocated: slot `p % 1024` of directory `p / 1024`. -/
def pageAt (m : memory.Memory) (p : Nat) : Option memory.Page :=
  match m.dirs.val[p / 1024]? with
  | some (.Full dir) =>
    match dir.pages.val[p % 1024]? with
    | some (.Full pg) => some pg
    | _ => none
  | _ => none

/-- The entry of a page at offset `o`: its octet if `mark` is set there. -/
def cellOf (pg : memory.Page) (o : Nat) : Option UInt8 :=
  match pg.mark.val[o]?, pg.data.val[o]? with
  | some true, some b => some (byte b)
  | _, _ => none

/-- The octet-map entry at address `i`. -/
def cell (m : memory.Memory) (i : Nat) : Option UInt8 :=
  (pageAt m (i / 4096)).bind fun pg => cellOf pg (i % 4096)

/-- The page-map entry at page `p`: entry `p % 1024` of permission directory `p / 1024`, if
    allocated (an absent directory has every page inaccessible). -/
def permAt (m : memory.Memory) (p : Nat) : Option PVM.Access :=
  match m.perm_dirs.val[p / 1024]? with
  | some (.Full pd) => (pd.perms.val[p % 1024]?).bind permOf
  | _ => none

/-- The octet map's entries, by ascending address. -/
def bytesList (m : memory.Memory) : List (Nat × UInt8) :=
  (List.range (2 ^ 32)).filterMap fun i => (cell m i).map (i, ·)

/-- The page map's entries, by ascending page. -/
def pagesList (m : memory.Memory) : List (Nat × PVM.Access) :=
  (List.range (2 ^ 20)).filterMap fun p => (permAt m p).map (p, ·)

/-- A Rust `Memory` as jam-lean's $\mu$. -/
def memoryOf (m : memory.Memory) : PVM.Memory where
  bytes := Std.ExtTreeMap.ofList (bytesList m) compare
  pages := Std.ExtTreeMap.ofList (pagesList m) compare

/-- An allocated page: every unmarked octet is 0, and some octet is marked. -/
def PageInv (pg : memory.Page) : Prop :=
  (∀ o : Nat, pg.mark.val[o]? = some false → pg.data.val[o]? = some 0#u8) ∧
    ∃ o : Nat, pg.mark.val[o]? = some true

/-- An allocated directory: $2^{10}$ slots, each allocated page satisfying `PageInv`, and some page
    allocated. -/
def DirInv (dir : memory.Dir) : Prop :=
  dir.pages.length = 1024 ∧
    (∀ (j : Nat) pg, dir.pages.val[j]? = some (.Full pg) → PageInv pg) ∧
    ∃ (j : Nat) (pg : memory.Page), dir.pages.val[j]? = some (.Full pg)

/-- An allocated permission directory has an accessible page. -/
def PermDirInv (pd : memory.PermDir) : Prop :=
  ∃ (j : Nat) (acc : PVM.Access), (pd.perms.val[j]?).bind permOf = some acc

/-- The permission table: $2^{10}$ directories, each allocated one satisfying `PermDirInv`. -/
def PermsInv (m : memory.Memory) : Prop :=
  m.perm_dirs.length = 1024 ∧ ∀ (d : Nat) pd, m.perm_dirs.val[d]? = some (.Full pd) → PermDirInv pd

/-- The invariant of a Rust `Memory`: the permission table satisfies `PermsInv`; $2^{10}$ octet
    directories, each allocated one satisfying `DirInv`. -/
def MemInv (m : memory.Memory) : Prop :=
  PermsInv m ∧ m.dirs.length = 1024 ∧
    ∀ (d : Nat) dir, m.dirs.val[d]? = some (.Full dir) → DirInv dir

/-! ## Lookups and injectivity -/

theorem find?_filterMap_range {β : Type} (g : Nat → Option β) (N j : Nat) :
    ((List.range N).filterMap fun i => (g i).map (i, ·)).find? (fun p => p.1 == j) =
      if j < N then (g j).map (j, ·) else none := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append, List.find?_append, ih]
    by_cases hjN : N = j
    · subst hjN
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _)]
      cases h : g N <;> simp [h]
    · by_cases hj : j < N
      · rw [if_pos hj, if_pos (by omega)]
        cases h1 : g j <;> cases h2 : g N <;> simp [h2, hjN]
      · rw [if_neg hj, if_neg (by omega)]
        cases h2 : g N <;> simp [h2, hjN]

theorem sorted_filterMap_range {β : Type} (g : Nat → Option β) (N : Nat) :
    (((List.range N).filterMap fun i => (g i).map (i, ·)).map Prod.fst).Pairwise (· < ·) := by
  rw [List.pairwise_map, List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp ?_
  intro a b hab x hx y hy
  cases ha : g a <;> cases hb : g b <;> simp_all
  · subst hx; subst hy; exact hab

theorem getElem?_ofList_range {β : Type} (g : Nat → Option β) (N j : Nat) :
    (Std.ExtTreeMap.ofList ((List.range N).filterMap fun i => (g i).map (i, ·)) compare)[j]? =
      if j < N then g j else none := by
  rw [Spec.Pvm.getElem?_ofList_of_sorted _ (sorted_filterMap_range g N), find?_filterMap_range]
  split <;> simp


theorem bytes_getElem? (m : memory.Memory) (i : Nat) :
    (memoryOf m).bytes[i]? = if i < 2 ^ 32 then cell m i else none :=
  getElem?_ofList_range (cell m) _ i

theorem pages_getElem? (m : memory.Memory) (p : Nat) :
    (memoryOf m).pages[p]? = if p < 2 ^ 20 then permAt m p else none :=
  getElem?_ofList_range (permAt m) _ p

/-- The octet-map entry at offset `o` of page `1024 d + j`. -/
theorem cell_split (m : memory.Memory) (d j o : Nat) (hj : j < 1024) (ho : o < 4096) :
    cell m (4096 * (1024 * d + j) + o) =
      match m.dirs.val[d]? with
      | some (.Full dir) =>
        match dir.pages.val[j]? with
        | some (.Full pg) => cellOf pg o
        | _ => none
      | _ => none := by
  have h1 : (4096 * (1024 * d + j) + o) / 4096 = 1024 * d + j := by omega
  have h2 : (4096 * (1024 * d + j) + o) % 4096 = o := by omega
  have h3 : (1024 * d + j) / 1024 = d := by omega
  have h4 : (1024 * d + j) % 1024 = j := by omega
  unfold cell pageAt
  rw [h1, h2, h3, h4]
  split <;> (try split) <;> simp_all

theorem page_ext {pg pg' : memory.Page} (hd : pg.data.val = pg'.data.val)
    (hm : pg.mark.val = pg'.mark.val) : pg = pg' := by
  cases pg; cases pg'
  simp only [memory.Page.mk.injEq]
  exact ⟨Aeneas.Std.Array.ext _ _ hd, Aeneas.Std.Array.ext _ _ hm⟩


theorem length_data (pg : memory.Page) : pg.data.val.length = 4096 := by simp
theorem length_mark (pg : memory.Page) : pg.mark.val.length = 4096 := by simp

/-- An allocated page has an entry. -/
theorem PageInv.exists_cell {pg : memory.Page} (h : PageInv pg) :
    ∃ o, o < 4096 ∧ (cellOf pg o).isSome := by
  obtain ⟨o, ho⟩ := h.2
  have hlt : o < 4096 := by
    have := (List.getElem?_eq_some_iff.mp ho).1; simpa using this
  have hd : ∃ b, pg.data.val[o]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by simpa using hlt)⟩
  obtain ⟨b, hb⟩ := hd
  exact ⟨o, hlt, by simp [cellOf, ho, hb]⟩

/-- Two allocated pages with the same entries are equal. -/
theorem page_eq_of_cells {pg pg' : memory.Page} (h : PageInv pg) (h' : PageInv pg')
    (hc : ∀ o, o < 4096 → cellOf pg o = cellOf pg' o) : pg = pg' := by
  have key : ∀ o, o < 4096 → pg.mark.val[o]? = pg'.mark.val[o]? ∧ pg.data.val[o]? = pg'.data.val[o]? := by
    intro o ho
    have e := hc o ho
    have l1 : o < pg.mark.val.length := by rw [length_mark]; exact ho
    have l2 : o < pg'.mark.val.length := by rw [length_mark]; exact ho
    have l3 : o < pg.data.val.length := by rw [length_data]; exact ho
    have l4 : o < pg'.data.val.length := by rw [length_data]; exact ho
    have hm : pg.mark.val[o]? = some pg.mark.val[o] := List.getElem?_eq_getElem l1
    have hm' : pg'.mark.val[o]? = some pg'.mark.val[o] := List.getElem?_eq_getElem l2
    have hd : pg.data.val[o]? = some pg.data.val[o] := List.getElem?_eq_getElem l3
    have hd' : pg'.data.val[o]? = some pg'.data.val[o] := List.getElem?_eq_getElem l4
    simp only [cellOf, hm, hm', hd, hd'] at e
    rw [hm, hm', hd, hd']
    cases hb : pg.mark.val[o] <;> cases hb' : pg'.mark.val[o] <;> simp only [hb, hb'] at e
    · have z := h.1 o (by rw [hm, hb]); have z' := h'.1 o (by rw [hm', hb'])
      rw [hd] at z; rw [hd'] at z'
      simp_all
    · simp at e
    · simp at e
    · simp only [Option.some.injEq] at e
      exact ⟨rfl, by rw [byte_injective e]⟩
  apply page_ext
  · apply List.ext_getElem?; intro o
    by_cases ho : o < 4096
    · exact (key o ho).2
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · apply List.ext_getElem?; intro o
    by_cases ho : o < 4096
    · exact (key o ho).1
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The page slots of an allocated directory, through their entries. -/
def slotCell (s : Option (memory.Slot memory.Page)) (o : Nat) : Option UInt8 :=
  match s with
  | some (.Full pg) => cellOf pg o
  | _ => none

theorem DirInv.exists_cell {dir : memory.Dir} (h : DirInv dir) :
    ∃ j o, j < 1024 ∧ o < 4096 ∧ (slotCell dir.pages.val[j]? o).isSome := by
  obtain ⟨j, pg, hj⟩ := h.2.2
  have hlt : j < 1024 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; rw [← h.1]; exact this
  obtain ⟨o, ho, hc⟩ := (h.2.1 j pg hj).exists_cell
  exact ⟨j, o, hlt, ho, by simpa [slotCell, hj] using hc⟩

/-- Two allocated directories with the same entries are equal. -/
theorem dir_eq_of_cells {dir dir' : memory.Dir} (h : DirInv dir) (h' : DirInv dir')
    (hc : ∀ j o, j < 1024 → o < 4096 → slotCell dir.pages.val[j]? o = slotCell dir'.pages.val[j]? o) :
    dir = dir' := by
  cases dir with | mk pages =>
  cases dir' with | mk pages' =>
  simp only [memory.Dir.mk.injEq]
  apply alloc.vec.Vec.ext
  apply List.ext_getElem?; intro j
  by_cases hj : j < 1024
  · have l1 : j < pages.val.length := by have := h.1; simp only [alloc.vec.Vec.length] at this; omega
    have l2 : j < pages'.val.length := by have := h'.1; simp only [alloc.vec.Vec.length] at this; omega
    have e1 := List.getElem?_eq_getElem l1
    have e2 := List.getElem?_eq_getElem l2
    have hcj := fun o ho => hc j o hj ho
    simp only [e1, e2] at hcj ⊢
    rcases hs : pages.val[j] with _ | pg <;> rcases hs' : pages'.val[j] with _ | pg'
    · rfl
    · obtain ⟨o, ho, hx⟩ := (h'.2.1 j pg' (by simp [e2, hs'])).exists_cell
      have := hcj o ho; simp [slotCell, hs, hs'] at this; rw [← this] at hx; simp at hx
    · obtain ⟨o, ho, hx⟩ := (h.2.1 j pg (by simp [e1, hs])).exists_cell
      have := hcj o ho; simp [slotCell, hs, hs'] at this; rw [this] at hx; simp at hx
    · rw [page_eq_of_cells (h.2.1 j pg (by simp [e1, hs])) (h'.2.1 j pg' (by simp [e2, hs']))
        (fun o ho => by have := hcj o ho; simpa [slotCell, hs, hs'] using this)]
  · have := h.1; have := h'.1
    rw [List.getElem?_eq_none (by simp only [alloc.vec.Vec.length] at *; omega),
      List.getElem?_eq_none (by simp only [alloc.vec.Vec.length] at *; omega)]

/-- A directory slot's entries. -/
def dirCell (s : Option (memory.Slot memory.Dir)) (j o : Nat) : Option UInt8 :=
  match s with
  | some (.Full dir) => slotCell dir.pages.val[j]? o
  | _ => none

theorem cell_split' (m : memory.Memory) (d j o : Nat) (hj : j < 1024) (ho : o < 4096) :
    cell m (4096 * (1024 * d + j) + o) = dirCell m.dirs.val[d]? j o := by
  rw [cell_split _ d j o hj ho]
  unfold dirCell slotCell
  rcases m.dirs.val[d]? with _ | _ | dir
  · rfl
  · rfl
  · rcases dir.pages.val[j]? with _ | _ | pg <;> rfl

/-- A permission-directory slot's entries. -/
def permDirCell (s : Option (memory.Slot memory.PermDir)) (j : Nat) : Option PVM.Access :=
  match s with
  | some (.Full pd) => (pd.perms.val[j]?).bind permOf
  | _ => none

theorem permAt_split (m : memory.Memory) (d j : Nat) (hj : j < 1024) :
    permAt m (1024 * d + j) = permDirCell m.perm_dirs.val[d]? j := by
  have h1 : (1024 * d + j) / 1024 = d := by omega
  have h2 : (1024 * d + j) % 1024 = j := by omega
  unfold permAt permDirCell
  rw [h1, h2]

theorem length_perms (pd : memory.PermDir) : pd.perms.val.length = 1024 := by simp

theorem PermDirInv.exists_entry {pd : memory.PermDir} (h : PermDirInv pd) :
    ∃ j, j < 1024 ∧ ((pd.perms.val[j]?).bind permOf).isSome := by
  obtain ⟨j, acc, hj⟩ := h
  have hlt : j < 1024 := by
    rw [← length_perms pd]
    rcases hx : pd.perms.val[j]? with _ | x
    · rw [hx] at hj; cases hj
    · exact (List.getElem?_eq_some_iff.mp hx).1
  exact ⟨j, hlt, by rw [hj]; rfl⟩

/-- Two permission directories with the same entries are equal. -/
theorem permDir_eq_of_entries {pd pd' : memory.PermDir}
    (h : ∀ j, j < 1024 → (pd.perms.val[j]?).bind permOf = (pd'.perms.val[j]?).bind permOf) :
    pd = pd' := by
  cases pd with | mk a =>
  cases pd' with | mk a' =>
  simp only [memory.PermDir.mk.injEq]
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem?; intro j
  by_cases hj : j < 1024
  · have e1 := List.getElem?_eq_getElem (show j < a.val.length by simp; omega)
    have e2 := List.getElem?_eq_getElem (show j < a'.val.length by simp; omega)
    have := h j hj
    simp only [e1, e2, Option.bind_some] at this ⊢
    rw [permOf_injective this]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- `memoryOf` is injective on memories satisfying `MemInv`. -/
theorem memoryOf_injective_of_inv {m m' : memory.Memory} (h : MemInv m) (h' : MemInv m')
    (heq : memoryOf m = memoryOf m') : m = m' := by
  have hc : ∀ i, i < 2 ^ 32 → cell m i = cell m' i := by
    intro i hi
    have := congrArg (fun μ : PVM.Memory => μ.bytes[i]?) heq
    simpa only [bytes_getElem?, if_pos hi] using this
  have hp : ∀ p, p < 2 ^ 20 → permAt m p = permAt m' p := by
    intro p hp
    have := congrArg (fun μ : PVM.Memory => μ.pages[p]?) heq
    simpa only [pages_getElem?, if_pos hp] using this
  have hcd : ∀ d j o, d < 1024 → j < 1024 → o < 4096 →
      dirCell m.dirs.val[d]? j o = dirCell m'.dirs.val[d]? j o := by
    intro d j o hd hj ho
    rw [← cell_split' _ d j o hj ho, ← cell_split' _ d j o hj ho]
    exact hc _ (by omega)
  have hpd : ∀ d j, d < 1024 → j < 1024 →
      permDirCell m.perm_dirs.val[d]? j = permDirCell m'.perm_dirs.val[d]? j := by
    intro d j hd hj
    rw [← permAt_split _ d j hj, ← permAt_split _ d j hj]
    exact hp _ (by omega)
  obtain ⟨⟨hl1, hpi⟩, hl2, hd⟩ := h
  obtain ⟨⟨hl1', hpi'⟩, hl2', hd'⟩ := h'
  cases m with | mk perms dirs =>
  cases m' with | mk perms' dirs' =>
  simp only [alloc.vec.Vec.length] at hl1 hl2 hl1' hl2' hd hd' hcd hp hpi hpi' hpd
  simp only [memory.Memory.mk.injEq]
  constructor
  · apply alloc.vec.Vec.ext
    apply List.ext_getElem?; intro d
    by_cases hd10 : d < 1024
    · have hpd' := fun j hj => hpd d j hd10 hj
      have hp1 := hpi d
      have hp1' := hpi' d
      rcases hs : perms.val[d]? with _ | _ | pd <;> rcases hs' : perms'.val[d]? with _ | _ | pd' <;>
        simp only [hs, hs'] at hpd' hp1 hp1'
      all_goals first
        | rfl
        | (rw [List.getElem?_eq_none_iff] at hs; omega)
        | (rw [List.getElem?_eq_none_iff] at hs'; omega)
        | (obtain ⟨j, hj, hx⟩ := (hp1' pd' rfl).exists_entry
           have := hpd' j hj; simp only [permDirCell] at this; rw [← this] at hx; simp at hx)
        | (obtain ⟨j, hj, hx⟩ := (hp1 pd rfl).exists_entry
           have := hpd' j hj; simp only [permDirCell] at this; rw [this] at hx; simp at hx)
        | (rw [permDir_eq_of_entries (pd := pd) (pd' := pd')
             (fun j hj => by have := hpd' j hj; simpa only [permDirCell] using this)])
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · apply alloc.vec.Vec.ext
    apply List.ext_getElem?; intro d
    by_cases hd10 : d < 1024
    · have hcd' := fun j o hj ho => hcd d j o hd10 hj ho
      have hd1 := hd d
      have hd1' := hd' d
      rcases hs : dirs.val[d]? with _ | _ | dir <;> rcases hs' : dirs'.val[d]? with _ | _ | dir' <;>
        simp only [hs, hs'] at hcd' hd1 hd1'
      all_goals first
        | rfl
        | (rw [List.getElem?_eq_none_iff] at hs; omega)
        | (rw [List.getElem?_eq_none_iff] at hs'; omega)
        | (obtain ⟨j, o, hj, ho, hx⟩ := (hd1' dir' rfl).exists_cell
           have := hcd' j o hj ho; simp only [dirCell] at this; rw [← this] at hx; simp at hx)
        | (obtain ⟨j, o, hj, ho, hx⟩ := (hd1 dir rfl).exists_cell
           have := hcd' j o hj ho; simp only [dirCell] at this; rw [this] at hx; simp at hx)
        | (rw [dir_eq_of_cells (hd1 dir rfl) (hd1' dir' rfl)
             (fun j o hj ho => by have := hcd' j o hj ho; simpa only [dirCell] using this)])
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- $\varepsilon^\mu$ as jam-lean writes it: `none` is ▸, `some none` is ☇, `some (some a)` a fault at `a`. -/
def memCheckOf : memory.MemCheck → Option (Option Nat)
  | .Ok => none
  | .Panic => some none
  | .Fault a => some (some a.val)

theorem memCheckOf_injective : Function.Injective memCheckOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [memCheckOf]
  exact UScalar.eq_of_val_eq h

end Bridge.Pvm
