#!/usr/bin/env bash
# Drive a running target with jam-fuzzing's minifuzz over its Unix socket, one recorded session
# directory per call, and fail unless every request got the recorded response. minifuzz itself
# exits 0 after a mismatch (it prints and stops), so this counts its output instead.
# Usage: minifuzz-check.sh PYTHON MINIFUZZ SOCK SPEC DIR...
# SPEC is the sessions' spec (tiny, fuzz or full; jam-fuzzing's 0.8.1 examples are on fuzz) and must
# be the target's JAM_FUZZ_SPEC. PYTHON must have jam-types-py v0.8.1 installed (fea2be3).
set -euo pipefail
PY=$1; MF=$2; SOCK=$3; SPEC=$4; shift 4
for d in "$@"; do
  n=$(ls "$d" | grep -c '_fuzzer_.*\.bin$')
  out=$("$PY" "$MF" -d "$d" --target-sock "$SOCK" --spec "$SPEC" 2>&1) || { echo "$out"; echo "::error::minifuzz failed on $d"; exit 1; }
  pairs=$(echo "$out" | grep -c '^Processing pair' || true)
  rx=$(echo "$out" | grep -c '^RX: ' || true)
  bad=$(echo "$out" | grep -E '^(Unexpected|Error)' || true)
  if [ "$pairs" != "$n" ] || [ "$rx" != "$n" ] || [ -n "$bad" ]; then
    echo "$out" | tail -40
    echo "::error::$d: $rx/$n responses, mismatch: ${bad:-none}"
    exit 1
  fi
  echo "$d: $n/$n responses as recorded (minifuzz)"
done
