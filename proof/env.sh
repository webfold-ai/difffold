# Source from Bash when using a full Lean installation.
if [[ -n ${LEAN_HOME:-} ]]; then export PATH="$LEAN_HOME/bin:$PATH"; fi
if ! command -v lean >/dev/null; then
    echo 'Set LEAN_HOME or use proof/compact.sh --install with APEIRON_HOME.' >&2
    return 1
fi
