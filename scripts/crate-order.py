#!/usr/bin/env python3
"""The workspace crates to extract, in dependency order, for scripts/extract.sh.

Reads `cargo metadata --no-deps` on stdin. Prints one line per library crate under crates/, except
test harnesses (`[package.metadata.jam] harness = true`), each after the workspace crates it depends on:

    crates/<name>:<LeanModule>:<aeneas_namespace>:<LeanModule of each workspace dependency, comma-separated>
"""
import json
import sys


def module(name: str) -> str:
    return "".join(w.capitalize() for w in name.split("-"))


def extracted(p: dict) -> bool:
    is_lib = any("lib" in t["kind"] for t in p["targets"])
    harness = ((p.get("metadata") or {}).get("jam") or {}).get("harness", False)
    return is_lib and not harness and "/crates/" in p["manifest_path"]


meta = json.load(sys.stdin)
pkgs = {p["name"]: p for p in meta["packages"] if extracted(p)}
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
