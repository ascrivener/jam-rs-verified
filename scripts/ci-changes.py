#!/usr/bin/env python3
"""Decide which CI jobs a pull request needs (the `changes` job in .github/workflows/ci.yml).

Usage: scripts/ci-changes.py BASE HEAD        prints `run_lean=…` and `run_isa=…` lines
       scripts/ci-changes.py --isa-inputs     lists what the lean-isa job depends on

Only pull requests are filtered; ci.yml runs everything on pushes to main and on workflow_dispatch.
  run_lean=false only when every changed file is documentation (`*.md` or under `docs/`).
  run_isa=false  unless a changed file is one of lean-isa's inputs, derived here from the sources
                 (nothing is listed by hand that the sources determine):
    - lean-isa/**, this script, ci.yml, the Rust toolchain pin and proof flags (tools/), the
      workspace Cargo.toml/Cargo.lock, lean/'s lakefile, manifest and toolchain;
    - every lean/ module in the transitive import closure of lean-isa's Lean files;
    - every workspace crate in the path-dependency closure of the crates whose object files
      lean-isa/BinarySpike/Code/*.lean are generated from (their headers name them).
Any error fails open: both decisions become true.
"""
import os, re, subprocess, sys, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIXED = ["lean-isa/", "scripts/ci-changes.py", ".github/workflows/ci.yml", "tools/",
         "Cargo.toml", "Cargo.lock", "lean/lakefile.lean", "lean/lake-manifest.json",
         "lean/lean-toolchain"]
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.+)$")


def lean_files(d):
    for dp, dns, fns in os.walk(os.path.join(ROOT, d)):
        dns[:] = [n for n in dns if n != ".lake"]
        for f in fns:
            if f.endswith(".lean"):
                yield os.path.join(dp, f)


def imports(path):
    out = []
    for line in open(path, encoding="utf-8"):
        m = IMPORT.match(line)
        if m:
            out += [t for t in m.group(1).split("--")[0].split() if t not in ("all",)]
    return out


def lean_closure():
    """lean/ files transitively imported by lean-isa's Lean files."""
    seen, todo = set(), []
    for f in lean_files("lean-isa"):
        todo += imports(f)
    while todo:
        mod = todo.pop().strip("«»")
        rel = "lean/" + mod.replace(".", "/") + ".lean"
        if rel in seen or not os.path.isfile(os.path.join(ROOT, rel)):
            continue  # external (jam-lean, Aeneas, Mathlib, LNSym): pinned by the manifests
        seen.add(rel)
        todo += imports(os.path.join(ROOT, rel))
    return seen


def crate_closure():
    """Crate directories in the path-dependency closure of the crates BinarySpike compiles."""
    code = os.path.join(ROOT, "lean-isa/BinarySpike/Code")
    start = set()
    for f in os.listdir(code):
        if f.endswith(".lean"):
            m = re.search(r"from `([^`]+)\.o`", open(os.path.join(code, f)).read(600))
            if not m:
                raise SystemExit(f"{f}: no gencode header")
            start.add(m.group(1))
    members = tomllib.load(open(os.path.join(ROOT, "Cargo.toml"), "rb"))["workspace"]["members"]
    by_name, deps = {}, {}
    for d in members:
        t = tomllib.load(open(os.path.join(ROOT, d, "Cargo.toml"), "rb"))
        by_name[t["package"]["name"]] = d
        ds = []
        for sec in ("dependencies", "build-dependencies"):
            for v in t.get(sec, {}).values():
                if isinstance(v, dict) and "path" in v:
                    ds.append(os.path.normpath(os.path.join(d, v["path"])))
        deps[d] = ds
    todo, seen = [by_name[c] for c in start], set()
    while todo:
        d = todo.pop()
        if d not in seen:
            seen.add(d)
            todo += deps.get(d, [])
    return {d + "/" for d in seen}


def isa_inputs():
    return sorted(FIXED) + sorted(crate_closure()) + sorted(lean_closure())


def main():
    if sys.argv[1:] == ["--isa-inputs"]:
        print("\n".join(isa_inputs()))
        return
    try:
        base, head = sys.argv[1:3]
        changed = subprocess.run(["git", "diff", "--name-only", f"{base}...{head}"], cwd=ROOT,
                                 check=True, capture_output=True, text=True).stdout.split()
        docs = bool(changed) and all(p.endswith(".md") or p.startswith("docs/") for p in changed)
        inputs = isa_inputs()
        isa = not docs and any(p == i or (i.endswith("/") and p.startswith(i))
                               for p in changed for i in inputs)
        run_lean, run_isa = not docs, isa
        print(f"changed files: {len(changed)}; docs only: {docs}; lean-isa inputs touched: {isa}",
              file=sys.stderr)
    except Exception as e:  # fail open
        print(f"ci-changes: {e!r}; running everything", file=sys.stderr)
        run_lean = run_isa = True
    print(f"run_lean={str(run_lean).lower()}")
    print(f"run_isa={str(run_isa).lower()}")


main()
