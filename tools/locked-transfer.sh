#!/usr/bin/env bash
# Build the dispatcher and exercise the process boundary without the tree engine.
set -euo pipefail
source "$(dirname "$0")/ci-memory.sh"
cd "$(dirname "$0")/.."
export CARGO_PROFILE_RELEASE_DEBUG=0
flags=(--locked --release -p difffold --no-default-features --bin dfdiff)
bash tools/ci-memory.sh --require cargo "$@" build "${flags[@]}"
bash tools/ci-memory.sh --require cargo "$@" test "${flags[@]}" --test binary_process
