#!/usr/bin/env bash
# Recompiler spike (RV64): fetch Sail and the Sail RISC-V model at pinned commits, apply our
# patches, and generate the model's Lean translation into lean/Spike/Rv64/.gen/Lean_RV64D.
# Nothing generated is committed; lean/Spike/Rv64 requires it as a path dependency.
#
# Prerequisites: opam (with a system OCaml >= 4.14 or a switch), cmake, z3, libgmp-dev, elan.
# Usage: scripts/spike-rv64-gen.sh [WORK_DIR]   (default: lean/Spike/Rv64/.work)
# Environment: SAIL_MODULES (default below; "--all-modules" for the whole model).
set -euo pipefail

SAIL_REV=996bda46dbda6fdf1290fa2ffb01a3eac7536746        # rems-project/sail master, 2026-11-26
RISCV_REV=e81a4367075cb8ca5c1771aeaf3b9495025c4223       # riscv/sail-riscv master, 2026-11-26
LEAN_SAIL_REV=e4745c82fe329f162700020dcd31da6b342473b9   # rems-project/lean-sail tag v10
LEAN_TOOLCHAIN=leanprover/lean4:v4.36.0

ROOT=$(cd "$(dirname "$0")/.." && pwd)
SPIKE=$ROOT/lean/Spike/Rv64
WORK=${1:-$SPIKE/.work}
OUT=$SPIKE/.gen
mkdir -p "$WORK" "$OUT"
WORK=$(cd "$WORK" && pwd)

# The whole model by default (the configuration the spike built and measured). A restriction such
# as SAIL_MODULES="I_insts;M_insts;Zba;Zbb;postlude;main" keeps F/D/H/A too (Sail closes it over
# `requires`); see docs/spike-rv64.md.
SAIL_MODULES=${SAIL_MODULES:---all-modules}

fetch() { # repo rev dir
  if [ ! -d "$3/.git" ]; then git clone -q --filter=blob:none "https://github.com/$1" "$3"; fi
  git -C "$3" fetch -q origin "$2" 2>/dev/null || true
  git -C "$3" checkout -q --force "$2"
}

# 1. Sail, patched, built in-tree with dune (opam provides the OCaml dependencies).
fetch rems-project/sail "$SAIL_REV" "$WORK/sail"
git -C "$WORK/sail" apply "$SPIKE/patches/sail-regtype-exist.patch"
export OPAMYES=1 OPAMROOT=${OPAMROOT:-$WORK/opam}
if [ ! -d "$OPAMROOT/sail" ]; then
  opam init --disable-sandboxing --bare -n -q
  opam switch create sail ocaml-system
fi
eval "$(opam env --switch=sail)"
(cd "$WORK/sail" && opam install -y . --deps-only && dune build --release @install)
B=$WORK/sail/_build/install/default
mkdir -p "$WORK/bin"
{
  echo '#!/usr/bin/env bash'
  echo "export SAIL_DIR=$B/share/sail"
  printf 'exec %s' "$B/bin/sail"
  for p in "$B"/share/libsail/plugins/*.cmxs; do printf ' --plugin %s' "$p"; done
  echo ' "$@"'
} > "$WORK/bin/sail"
chmod +x "$WORK/bin/sail"
git -C "$WORK/sail" checkout -q -- .

# 2. The RISC-V model's Lean translation (RV64, the default build's configuration).
fetch riscv/sail-riscv "$RISCV_REV" "$WORK/sail-riscv"
cmake -S "$WORK/sail-riscv" -B "$WORK/sail-riscv/build" -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DDOWNLOAD_CPP_DEPENDENCIES=FALSE -DSAIL_BIN="$WORK/bin/sail" -DSAIL_MODULES="$SAIL_MODULES"
cmake --build "$WORK/sail-riscv/build" --target generated_lean_rv64d

# 3. Copy out, at our Lean version and with lean-sail pinned by commit.
rm -rf "$OUT/Lean_RV64D"
cp -r "$WORK/sail-riscv/build/model/Lean_RV64D" "$OUT/Lean_RV64D"
echo "$LEAN_TOOLCHAIN" > "$OUT/Lean_RV64D/lean-toolchain"
sed -i "s/^rev = .*/rev = \"$LEAN_SAIL_REV\"/" "$OUT/Lean_RV64D/lakefile.toml"
# Lean v4.36 requires a structure-instance field's value to start right of the field name; Sail's
# pretty-printer sometimes breaks the line after `:=` in a `{ s with f := v, g := v' }` update and
# puts the value further left. Join those lines (whitespace only, and only in `with` updates:
# newline-separated structure literals rely on their columns).
perl -i -pe 'while (/ with .*:= $/) { my $n = <>; $n =~ s/^[ \t]+//; s/:= \n/:= $n/; }' \
  "$OUT"/Lean_RV64D/LeanRV64D/*.lean
echo "Generated $(find "$OUT/Lean_RV64D" -name '*.lean' | xargs cat | wc -l) lines in $OUT/Lean_RV64D"
