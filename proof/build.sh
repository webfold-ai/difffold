#!/usr/bin/env bash
# Build all Difffold modules with plain `lean` (no Mathlib, no lake). Usage: source env.sh; ./build.sh
set -euo pipefail
cd "$(dirname "$0")"
# The full five-module model is the default, including on a fresh checkout.
if (( $# == 0 )); then set -- Basic Prune Decision Link Strip; fi
[[ $(lean -v) == "Lean (version $(sed 's/.*:v//' lean-toolchain),"* ]] || exit 1
mkdir -p build/Difffold
export LEAN_PATH="$PWD/build:${LEAN_PATH:-}"
for m in "$@"; do
  echo "== $m"; lean -j1 -o build/Difffold/$m.olean Difffold/$m.lean
done
