#!/usr/bin/env python3
"""LNSym decode coverage of compiled code: which instruction words LNSym's `decode_raw_inst`
rejects. A measurement (#eval), not a proof.

  coverage.py OBJ...    (run from lean-isa/, after `lake build`)

Prints, per mnemonic, the number of instructions in the objects and how many LNSym does not decode.
For decoded words it also runs `exec_inst` once on an all-zero state and reports those that set the
error field (an unimplemented variant). That is an approximation: an error that depends on register
values (e.g. alignment) may be missed or over-reported.
"""
import collections, os, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(__file__))
here = os.path.dirname(os.path.abspath(__file__))
rows = subprocess.run([sys.executable, os.path.join(here, "extract.py"), "all", *sys.argv[1:]],
                      check=True, capture_output=True, text=True).stdout.split("\n")
rows = [r.split() for r in rows if r.strip()]
words = sorted({r[3] for r in rows})
wordfile = os.path.abspath("coverage-words.txt")
open(wordfile, "w").write("\n".join(words) + "\n")
src = ("import Arm.Exec\n"
       "def s0 : ArmState :=\n"
       "  let s := { gpr := (fun (_ : BitVec 5) => 0#64), sfp := (fun (_ : BitVec 5) => 0#128),\n"
       "             pc := 0#64, pstate := PState.zero, mem := (fun (_ : BitVec 64) => 0#8),\n"
       "             program := def_program [], error := StateError.None }\n"
       "  s\n"
       "#eval show IO Unit from do\n"
       f"  let ls := (← IO.FS.lines \"{wordfile}\")\n"
       "  for l in ls do\n"
       "    let n := l.foldl (fun acc c => acc * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0\n"
       "    match decode_raw_inst (BitVec.ofNat 32 n) with\n"
       "    | none => IO.println l\n"
       "    | some i => if read_err (exec_inst i s0) != StateError.None then IO.println (l ++ \"E\")\n")
with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=".") as f:
    f.write(src); path = f.name
try:
    res = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
    if res.returncode: sys.exit(res.stdout + res.stderr)
    out = res.stdout
finally:
    os.unlink(path); os.unlink(wordfile)
bad = {w.rjust(8, "0") for w in out.split() if not w.endswith("E")}
err = {w[:-1].rjust(8, "0") for w in out.split() if w.endswith("E")}
tot, miss, ex = collections.Counter(), collections.Counter(), collections.Counter()
for r in rows:
    tot[r[4]] += 1
    if r[3] in bad: miss[r[4]] += 1
    if r[3] in err: ex[r[4]] += 1
n, m, e = sum(tot.values()), sum(miss.values()), sum(ex.values())
print(f"instructions: {n}  distinct words: {len(words)}")
print(f"not decoded by LNSym: {m} ({100*m/n:.1f}%); decoded but exec_inst errors on the zero state: {e} ({100*e/n:.1f}%)")
print("  mnemonic  undecoded  exec-error / total")
for k, _ in tot.most_common():
    if miss[k] or ex[k]: print(f"  {k:8} {miss[k]:5} {ex[k]:5} / {tot[k]}")
