#!/usr/bin/env python3
"""The job matrix for .github/workflows/mutants.yml.

Reads `cargo metadata --no-deps --format-version 1` on stdin and, as arguments, `<crate>=<count>`
for each crate to mutate (its number of mutants, from `cargo mutants --list`). Prints a JSON list
with one entry per shard:

    {"crate": ..., "shard": k, "shards": n, "tests": "<p1>,<p2>,..."}

`tests` is the crate itself plus every workspace crate that depends on it, directly or not, through
normal, dev or build dependencies. Only those crates' tests can observe a mutant of the crate, so
testing them catches exactly what `--test-workspace=true` would, without the unrelated suites.
A crate gets ceil(count / SHARD_SIZE) shards (at least one).

With the environment variable ONLY (space-separated `<crate>` or `<crate>:<shard>` entries), only
those crates or shards are listed, so a rerun can repeat just the shards that failed.
"""
import os
import json
import sys

SHARD_SIZE = 120


def main() -> None:
    meta = json.load(sys.stdin)
    names = {p["name"] for p in meta["packages"]}
    # rdeps[x] = workspace crates that name x as a dependency of any kind.
    rdeps: dict[str, set[str]] = {n: set() for n in names}
    for p in meta["packages"]:
        for d in p["dependencies"]:
            if d["name"] in names and d["name"] != p["name"]:
                rdeps[d["name"]].add(p["name"])

    def closure(c: str) -> list[str]:
        seen, todo = {c}, [c]
        while todo:
            for r in rdeps[todo.pop()]:
                if r not in seen:
                    seen.add(r)
                    todo.append(r)
        return sorted(seen)

    only = os.environ.get("ONLY", "").split()
    out = []
    for arg in sys.argv[1:]:
        crate, count = arg.split("=")
        if crate not in names:
            sys.exit(f"not a workspace crate: {crate}")
        shards = max(1, -(-int(count) // SHARD_SIZE))
        tests = ",".join(closure(crate))
        for k in range(shards):
            if only and crate not in only and f"{crate}:{k}" not in only:
                continue
            out.append({"crate": crate, "shard": k, "shards": shards, "tests": tests})
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
