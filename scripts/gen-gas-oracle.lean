import PVM.Gas

/-! Writes block and instruction costs computed by jam-lean's `Program.blockCost?` and
`Program.instrCost?` (GP v0.8.1 §A.9–§A.10) for pseudo-random and hand-picked programs, as test
data for `crates/jam-pvm/src/gas.rs` (`tests/data/gas_oracle.txt`). Lines:

- `block <code> <mask> <i> <out>`: `out` is the block cost, or `-`;
- `instr <code> <mask> <i> <out>`: `out` is cycles, decode slots and the five unit counts,
  comma-separated, or `-`.

`code` is hex and `mask` a string of `0`/`1`. Regenerate with

    cd lean && lake env lean --run ../scripts/gen-gas-oracle.lean > ../crates/jam-pvm/tests/data/gas_oracle.txt
-/

open PVM

def hexByte (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[n / 16]!, d[n % 16]!]

def mk (c : List Nat) (k : List Bool) : Program :=
  { code := ⟨(c.map Nat.toUInt8).toArray⟩, mask := k.toArray, jumpTable := #[] }

def render (c : List Nat) (k : List Bool) : String :=
  let cs := if c.isEmpty then "-" else String.join (c.map hexByte)
  let ks := if k.isEmpty then "-" else String.ofList (k.map fun b => if b then '1' else '0')
  s!"{cs} {ks}"

def lines (c : List Nat) (k : List Bool) (is : List Nat) : List String :=
  let P := mk c k
  is.flatMap fun i =>
    let b := match P.blockCost? i with
      | none => "-"
      | some v => toString v
    let ic := match P.instrCost? i with
      | none => "-"
      | some (_, x) => ",".intercalate ([x.cycles, x.decodeSlots, x.units.alu, x.units.load,
          x.units.store, x.units.mul, x.units.div].map toString)
    [s!"block {render c k} {i} {b}", s!"instr {render c k} {i} {ic}"]

/-- A fixed-seed 64-bit LCG (Knuth's MMIX constants). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The valid opcodes. -/
def ops : List Nat := (List.range 256).filter fun n => (costRow? n).isSome

/-- `n` instructions of one opcode with fixed operand bytes, then `trap`. -/
def rep (n : Nat) (ins : List Nat) : List Nat × List Bool :=
  let c := (List.replicate n ins).flatten ++ [0]
  let k := (List.replicate n (true :: List.replicate (ins.length - 1) false)).flatten ++ [true]
  (c, k)

def handPicked : List (List Nat × List Bool) :=
  [ rep 40 [52, 1, 0],            -- 40 loads (25 cycles): the 32-entry live limit
    rep 40 [200, 0x21, 3],        -- 40 independent adds
    rep 12 [200, 0x11, 1],        -- add r1 = r1 + r1: rA = rB = rD
    rep 200 [200, 0x21, 3],       -- a long block (fuel)
    ([52, 1, 0, 200, 0x31, 2, 200, 0x22, 4, 0], [true, false, false, true, false, false, true, false, false, true]),
                                  -- a load, then adds that depend on it
    ([100, 0x12, 200, 0x21, 3, 100, 0x34, 200, 0x43, 5, 0],
      [true, false, true, false, false, true, false, true, false, false, true]),  -- move_reg renaming
    ([200, 0x21, 3, 200, 0x43, 5], [true, false, false, true, false, false]),      -- falls off the end
    ([170, 0x10, 5, 1, 1], [true, false, false, true, true]),                      -- target = |c|
    ([1, 170, 0x10, 0xff, 1], [true, true, false, false, true]),                   -- target 0
    ([170, 0x10, 3, 2], [true, false, false, true]),
    -- A register still being loaded (load_u8 r1, 25 cycles), then read by each kind of instruction:
    ([52, 1, 0, 59, 1, 0, 0], [true, false, false, true, false, false, true]),     -- store_u8 r1
    ([52, 1, 0, 50, 1, 0], [true, false, false, true, false, false]),              -- jump_ind r1
    ([52, 1, 0, 120, 0x21, 0, 200, 0x11, 3, 0],
      [true, false, false, true, false, false, true, false, false, true]),         -- store_ind (a = r1)
    ([52, 1, 0, 147, 0x21, 0, 0], [true, false, false, true, false, false, true]), -- cmov_iz_imm (a = r1)
    ([52, 1, 0, 218, 0x32, 1, 0], [true, false, false, true, false, false, true]), -- cmov_iz (d = r1)
    ([52, 1, 0, 218, 0x21, 3, 0], [true, false, false, true, false, false, true]), -- cmov_iz (a = r1)
    ([52, 1, 0, 218, 0x12, 3, 0], [true, false, false, true, false, false, true]), -- cmov_iz (b = r1)
    ([52, 1, 0, 80, 1, 3], [true, false, false, true, false, false]),              -- load_imm_jump r1
    ([1, 81, 1, 3, 1, 1], [true, true, false, false, true, true]),                 -- branch_eq_imm, 𝔟 = 20
    ([52, 1, 0, 100, 0x12, 200, 0x22, 3, 0],
      [true, false, false, true, false, true, false, false, true]),                -- move_reg r2 ← r1, read r2
    ([52, 1, 0, 100, 0x51, 200, 0x11, 3, 0],
      [true, false, false, true, false, true, false, false, true]),                -- move_reg r1 ← r5, read r1
    ([52, 1, 0, 218, 0x11, 3, 0], [true, false, false, true, false, false, true]), -- cmov_iz (a = b = r1)
    ([52, 1, 0, 218, 0x21, 1, 0], [true, false, false, true, false, false, true]), -- cmov_iz (a = d = r1)
    ([52, 1, 0, 100, 0x12, 100, 0x12, 200, 0x22, 3, 0],
      [true, false, false, true, false, true, false, true, false, false, true]),   -- move_reg r2 ← r1 twice
    rep 10 [203, 0x11, 1],                                                         -- a dependent div chain (fuel)
    (let (c, k) := rep 30 [51, 7, 1]
     ([52, 1, 0, 200, 0x11, 2, 200, 0x11, 3, 200, 0x11, 4, 200, 0x11, 5] ++ c,
      [true, false, false, true, false, false, true, false, false, true, false, false, true, false, false] ++ k)) ]
                                                                                   -- adds waiting on r1, then load_imm

def randomProgram (s : Nat) : Nat × List Nat × List Bool := Id.run do
  let mut s := s
  s := lcg s
  let n := 1 + (s / 65536) % 28
  let mut c : List Nat := []
  let mut k : List Bool := []
  for _ in List.range n do
    s := lcg s
    let pick := (s / 65536) % 16
    s := lcg s
    let op := if pick < 2 then 0 else if pick < 3 then 2 else if pick < 4 then (s / 65536) % 256
      else ops[(s / 65536) % ops.length]!
    -- 0..3 operand octets, registers drawn from a few so that they overlap often
    s := lcg s
    let nargs := (s / 65536) % 4
    let mut args : List Nat := []
    for _ in List.range nargs do
      s := lcg s
      let r := (s / 65536) % 4
      s := lcg s
      let r2 := (s / 65536) % 4
      s := lcg s
      args := args ++ [if (s / 65536) % 4 == 0 then (s / 65536) % 256 else r + 16 * r2]
    c := c ++ op :: args
    k := k ++ true :: List.replicate nargs false
  return (s, c, k)

def main : IO Unit := do
  for (c, k) in handPicked do
    for l in lines c k [0, 1, 3] do IO.println l
  let mut s := 0x6761732d6f7261 -- "gas-ora"
  for _ in List.range 400 do
    let (s', c, k) := randomProgram s
    s := lcg s'
    let i := (s / 65536) % (c.length + 2)
    for l in lines c k [0, i] do IO.println l
