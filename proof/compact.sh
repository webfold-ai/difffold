#!/usr/bin/env bash
# A read-only translation check; the full backend still needs Lake and Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --worker ]]; then
    core=${APEIRON_HOME:?set APEIRON_HOME}/tools/cloud-proof/core
    flags=()
    if [[ ${1:-} == --install ]]; then flags+=(--install); shift; fi
    if [[ $# == 1 && $1 == --models ]]; then exec "$core" "${flags[@]}" ./build.sh; fi
    (( $# == 0 )) || { echo "usage: $0 [--install] [--models]" >&2; exit 2; }
    exec "$core" "${flags[@]}" bash ./compact.sh --worker
fi
./build.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OCAMLRUNPARAM=o=40
drift=0
translate() {
    local dir=$1 file=$2 expected=$3
    shift 3
    local name
    name=$(sed -n 's/^name = "\(.*\)"/\1/p' "$dir/Cargo.toml")
    (cd "$dir" && charon rustc --sysroot "$JOIN_SYSROOT" --preset aeneas \
        --dest-file "$tmp/$file.llbc" "$@" -- --crate-name "$name" --crate-type lib --edition=2021 lib.rs)
    aeneas -backend lean -dest "$tmp" -no-progress-bar "$tmp/$file.llbc"
    if cmp "$tmp/${expected##*/}" "gen/$expected"; then
        echo "Fresh: $expected"
    else
        echo "DRIFT: $expected" >&2
        drift=1
    fi
}
source ./roots.sh
unset ROOTS
kernel_roots
translate extract difffold_kernel lean/DifffoldKernel.lean "${args[@]}"
lines_roots
translate extract-lines difffold_lines lean-lines/DifffoldLines.lean "${args[@]}"
myers_roots
translate extract-myers difffold_myers lean-myers/DifffoldMyers.lean "${args[@]}"
real_roots
translate extract-myers difffold_real lean-real/DifffoldReal.lean "${args[@]}"
ted_roots
translate extract-lines difffold_ted lean-ted/DifffoldTed.lean "${args[@]}"
exit "$drift"
