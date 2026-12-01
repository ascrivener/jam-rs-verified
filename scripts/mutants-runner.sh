#!/usr/bin/env bash
# Cargo target runner for the mutation-testing workflow (.github/workflows/mutants.yml): runs a test
# binary with its data segment capped at 6 GiB (jam-recomp-rt's native memory is a 4 GiB
# zeroed region). A mutant that turns a loop counter's `+= 1` into
# `*= 1` loops forever while pushing to a vector; without the cap it exhausts the runner's memory
# and the runner dies (2026-12-01), taking the shard's results with it. With it, the allocation fails
# and the test aborts, so the mutant counts as caught. RLIMIT_DATA, unlike RLIMIT_AS, leaves large
# PROT_NONE reservations alone.
ulimit -d 6291456
exec "$@"
