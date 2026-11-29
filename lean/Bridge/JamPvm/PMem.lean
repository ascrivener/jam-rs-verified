import Generated.JamPvm.Funs
import Bridge.JamPvm.Memory

/-! # Page-based PVM memory: the Rust `PMem` ↔ jam-lean's `PVM.Memory`

The Rust `PMem` (`crates/jam-pvm/src/pmem.rs`) holds RAM page by page:
- `perms`: one access mode per page (`Perm::None`, `Read`, `Write`), $2^{20}$ entries;
- `dirs`: $2^{10}$ directories of $2^{10}$ page slots; page $p$ is slot $p \bmod 2^{10}$ of directory
  $\lfloor p / 2^{10} \rfloor$. An allocated page holds its $\mathsf{Z}_P$ octets `data` and the offsets
  written, `mark`.

`pmemOf` translates it to jam-lean's $\mu$:
- the octet map has an entry at address $i$ exactly when the page of $i$ is allocated and `mark` is
  set at $i$'s offset, and the entry is `data` at that offset (`cell`). `mark` is the presence tag of
  jam-lean's entry; no octet is dropped for its value;
- the page map has an entry at page $p$ exactly when `perms[p]` is `Read` or `Write` (`permOf`,
  constructor to constructor; `Perm::None` is absence).

Both maps are read through `ofList` from lists in strictly ascending key order (by construction: they
enumerate addresses and pages in order). `ofList` forgets order and duplicates, so this is the bridge
rule's one exception: `pmemOf` is injective on memories satisfying `PMemInv`
(`pmemOf_injective_of_inv`), which `PMem::empty` establishes and every operation keeps
(`Refines/JamPvm/PMem.lean`). The invariant rules out the two ways the Rust could hold more than
jam-lean's $\mu$: an octet that is unmarked but non-zero, and an allocated page (or directory) with
nothing written in it. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

open jam_pvm

/-- A page access mode as jam-lean's: `None` is absence from the page map. -/
def permOf : pmem.Perm → Option PVM.Access
  | .None => none
  | .Read => some .read
  | .Write => some .write

theorem permOf_injective : Function.Injective permOf := by
  intro a b h; cases a <;> cases b <;> simp_all [permOf]

/-- The page with index `p`, if allocated: slot `p % 1024` of directory `p / 1024`. -/
def pageAt (m : pmem.PMem) (p : Nat) : Option pmem.Page :=
  match m.dirs.val[p / 1024]? with
  | some (some dir) =>
    match dir.pages.val[p % 1024]? with
    | some (some pg) => some pg
    | _ => none
  | _ => none

/-- The entry of a page at offset `o`: its octet if `mark` is set there. -/
def cellOf (pg : pmem.Page) (o : Nat) : Option UInt8 :=
  match pg.mark.val[o]?, pg.data.val[o]? with
  | some true, some b => some (byte b)
  | _, _ => none

/-- The octet-map entry at address `i`. -/
def cell (m : pmem.PMem) (i : Nat) : Option UInt8 :=
  (pageAt m (i / 4096)).bind fun pg => cellOf pg (i % 4096)

/-- The page-map entry at page `p`. -/
def permAt (m : pmem.PMem) (p : Nat) : Option PVM.Access :=
  (m.perms.val[p]?).bind permOf

/-- The octet map's entries, by ascending address. -/
def bytesList (m : pmem.PMem) : List (Nat × UInt8) :=
  (List.range (2 ^ 32)).filterMap fun i => (cell m i).map (i, ·)

/-- The page map's entries, by ascending page. -/
def pagesList (m : pmem.PMem) : List (Nat × PVM.Access) :=
  (List.range (2 ^ 20)).filterMap fun p => (permAt m p).map (p, ·)

/-- A Rust `PMem` as jam-lean's $\mu$. -/
def pmemOf (m : pmem.PMem) : PVM.Memory where
  bytes := Std.ExtTreeMap.ofList (bytesList m) compare
  pages := Std.ExtTreeMap.ofList (pagesList m) compare

/-- An allocated page: every unmarked octet is 0, and some octet is marked. -/
def PageInv (pg : pmem.Page) : Prop :=
  (∀ o, pg.mark.val[o]? = some false → pg.data.val[o]? = some 0#u8) ∧
    ∃ o, pg.mark.val[o]? = some true

/-- An allocated directory: $2^{10}$ slots, each allocated page satisfying `PageInv`, and some page
    allocated. -/
def DirInv (dir : pmem.Dir) : Prop :=
  dir.pages.length = 1024 ∧
    (∀ j pg, dir.pages.val[j]? = some (some pg) → PageInv pg) ∧
    ∃ j pg, dir.pages.val[j]? = some (some pg)

/-- The invariant of a Rust `PMem`: $2^{20}$ page modes, $2^{10}$ directories, each allocated
    directory satisfying `DirInv`. -/
def PMemInv (m : pmem.PMem) : Prop :=
  m.perms.length = 2 ^ 20 ∧ m.dirs.length = 1024 ∧
    ∀ d dir, m.dirs.val[d]? = some (some dir) → DirInv dir

end Bridge.Pvm
