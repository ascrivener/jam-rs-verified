#!/usr/bin/env python3
"""The workspace crates to extract, in dependency order, for scripts/extract.sh.

Reads `cargo metadata --no-deps` on stdin. Prints one line per library crate under crates/, except
test harnesses (`[package.metadata.jam] harness = true`) and crates proved elsewhere than through
Aeneas (`extract = false`), each after the workspace crates it depends on:

    crates/<name>:<LeanModule>:<aeneas_namespace>:<LeanModule of each workspace dependency, comma-separated>

A crate with `extract = false` must say where it is proved instead: `proved_in = "<path>"` or a list
of paths, relative to the repository root, each of which must exist. Otherwise this script fails, so
an opt-out cannot silently skip proofs.
"""
import json
import os
import sys


def module(name: str) -> str:
    return "".join(w.capitalize() for w in name.split("-"))


def opted_out(p: dict, root: str) -> bool:
    """`extract = false`, checked to carry existing `proved_in` paths."""
    jam = (p.get("metadata") or {}).get("jam") or {}
    if jam.get("extract", True):
        return False
    proved = jam.get("proved_in")
    if isinstance(proved, str):
        proved = [proved]
    if not proved:
        sys.exit(f"{p['name']}: extract = false without proved_in")
    for path in proved:
        if not os.path.exists(os.path.join(root, path)):
            sys.exit(f"{p['name']}: proved_in path {path} does not exist")
    return True


def extracted(p: dict, root: str) -> bool:
    is_lib = any("lib" in t["kind"] for t in p["targets"])
    harness = ((p.get("metadata") or {}).get("jam") or {}).get("harness", False)
    return (is_lib and not harness and "/crates/" in p["manifest_path"]
            and not opted_out(p, root))


meta = json.load(sys.stdin)
pkgs = {p["name"]: p for p in meta["packages"] if extracted(p, meta["workspace_root"])}
deps = {n: sorted(d["name"] for d in p["dependencies"] if d["name"] in pkgs) for n, p in pkgs.items()}

order, state = [], {}


def visit(n: str) -> None:
    if state.get(n) == "done":
        return
    if state.get(n) == "active":
        sys.exit(f"dependency cycle through {n}")
    state[n] = "active"
    for d in deps[n]:
        visit(d)
    state[n] = "done"
    order.append(n)


for n in sorted(pkgs):
    visit(n)

for n in order:
    print(f"crates/{n}:{module(n)}:{n.replace('-', '_')}:{','.join(module(d) for d in deps[n])}")
