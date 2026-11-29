#!/usr/bin/env python3
"""Extract machine code by symbol from the spike's aarch64 object files.

  extract.py words OBJ SYMBOL_SUBSTRING...   print each matching function's words (hex) + asm
  extract.py lean OBJ NAME=SYMBOL_SUBSTRING... print Lean `def NAME : List (BitVec 32)` per function
  extract.py all OBJ...                      print "<obj> <symbol> <offset> <word> <mnemonic>" for
                                             every instruction of every function (coverage input)

Relocated instructions (bl/adrp/add to other symbols) are marked `reloc` and keep the object's
unrelocated encoding. Uses llvm-objdump only.
"""
import re, subprocess, sys

def functions(obj):
    out = subprocess.run(["llvm-objdump", "-dr", obj], check=True, capture_output=True,
                         text=True).stdout
    funcs, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if m:
            cur = m.group(1); funcs[cur] = []; continue
        m = re.match(r"^\s+([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$", line)
        if m and cur is not None:
            funcs[cur].append([int(m.group(1), 16), m.group(2), m.group(3).strip(), False])
            continue
        m = re.match(r"^\s+[0-9a-f]+:\s+(R_AARCH64_\S+)\s+(\S+)", line)
        if m and cur is not None and funcs[cur]:
            funcs[cur][-1][3] = m.group(1) + " " + m.group(2)
    return funcs

def find(funcs, sub):
    hits = [k for k in funcs if k.endswith(sub)]
    if len(hits) != 1:
        sys.exit(f"symbol suffix {sub!r}: {len(hits)} matches {hits}")
    return hits[0]

def main():
    mode, obj, *rest = sys.argv[1:]
    if mode == "all":
        for o in [obj] + rest:
            for name, ins in functions(o).items():
                for off, w, asm, rel in ins:
                    print(o.split("/")[-1], name, hex(off), w, asm.split()[0] if asm else "?")
        return
    funcs = functions(obj)
    for arg in rest:
        if mode == "words":
            name = find(funcs, arg)
            print(f"# {name}")
            for off, w, asm, rel in funcs[name]:
                print(f"{off:4x}: {w}  {asm}" + (f"   ; {rel}" if rel else ""))
        else:
            lname, sub = arg.split("=", 1)
            name = find(funcs, sub)
            print(f"/-- `{name}`, as compiled (offsets 0x0..0x{4*len(funcs[name]):x}). -/")
            ws = ", ".join(f"0x{w}#32" for _, w, _, _ in funcs[name])
            print(f"def {lname} : List (BitVec 32) :=\n  [{ws}]\n")

main()
