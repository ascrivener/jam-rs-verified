#!/usr/bin/env bash
# Rebuild the proved functions under the proof profile and regenerate every
# lean-isa/BinarySpike/Code/*.lean from its own header (symbol, object, byte limit), so the words
# the proofs are about are the words rustc emits today. CI runs this and fails on any diff.
# Also checks the trampoline's return-label offset: `EXIT_OFFSET` in crates/jam-recomp-native
# must equal the target of the trampoline's `adr x24` in the assembled object.
# Run from lean-isa/ after `lake build` (gencode.py decodes with LNSym).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT/lean-isa"
# (name, symbol suffix without the crate hash, object crate, byte limit) from each header.
mapfile -t ENTRIES < <(python3 - "$HERE/Code" <<'PY'
import os, re, sys
d = sys.argv[1]
for f in sorted(os.listdir(d)):
    if not f.endswith(".lean"):
        continue
    head = open(os.path.join(d, f)).read(600)
    m = re.search(r"`([^`]+)`, from `([^`]+)\.o`(?:, bytes `0x0\.\.0x([0-9a-f]+)`)?", head)
    if not m:
        sys.exit(f"{f}: no gencode header")
    sym, crate, limit = m.group(1), m.group(2), m.group(3) or ""
    # Rust v0 mangling: drop the crate-root disambiguator (`Cs<hash>_`), which a profile change
    # may alter; the rest of the path names the function.
    suffix = re.sub(r"^_R.*?C(s[0-9A-Za-z]+_)?", "", sym)
    print(f"{f[:-5]} {suffix} {crate} {limit}")
PY
)
CRATES=$(printf '%s\n' "${ENTRIES[@]}" | awk '{print $3}' | sort -u)
# shellcheck disable=SC2086
"$HERE/build.sh" $CRATES >/dev/null
for e in "${ENTRIES[@]}"; do
  read -r name suffix crate limit <<<"$e"
  python3 "$HERE/gencode.py" "$HERE/obj/$crate.o" "$name" "$suffix" $limit >/dev/null
done
# EXIT_OFFSET against the assembled `adr x24, <label>` (fails closed: any parse failure is an error).
python3 - "$ROOT/crates/jam-recomp-native/src/lib.rs" "$HERE/obj/jam-recomp-native.o" <<'PY'
import re, subprocess, sys
src, obj = sys.argv[1:]
m = re.search(r"^pub const EXIT_OFFSET: u64 = (\d+);", open(src).read(), re.M)
if not m:
    sys.exit("EXIT_OFFSET not found in lib.rs")
want = int(m.group(1))
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", obj], check=True,
                     capture_output=True, text=True).stdout
body = dis.split("<jam_trampoline>:", 1)
if len(body) != 2:
    sys.exit("jam_trampoline not found in the object")
m = re.search(r"\badr\s+x24,\s*0x([0-9a-f]+)", body[1])
if not m:
    sys.exit("no `adr x24` in jam_trampoline")
got = int(m.group(1), 16)
if got != want:
    sys.exit(f"EXIT_OFFSET = {want} in lib.rs, but the trampoline's adr x24 targets {got:#x}")
print(f"EXIT_OFFSET = {want} matches the trampoline's adr x24")
PY
echo "regenerated ${#ENTRIES[@]} Code files"
