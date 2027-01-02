# Native binary transfer

The text and tree engines retain their existing contracts. For binary
operations choose a trusted native Wirefold inventory executable built
with the optional fastcdc-transfer feature. Keep the base independently.

```sh
dfdiff --binary-plan --wirefold-bin /path/to/wirefold-inventory FILE
dfdiff --binary-pack --wirefold-bin /path/to/wirefold-inventory BASE TARGET NEW_DIR
dfdiff --binary-apply --wirefold-bin /path/to/wirefold-inventory BASE DIR MANIFEST_PIN BASE_PIN TARGET_PIN OUT
```

## Format and compatibility

Update readers before enabling WFD2 writers. The updated Wirefold #45
defaults to WFD2 and accepts v1, WFD2 and WFD3 on apply. To write for older
readers, choose v1. The optional pack selector overrides the inherited
WIREFOLD_DELTA_FORMAT for this child only. Older executables may ignore
the variable. Pin a compatible executable if format selection is required.

```sh
dfdiff --binary-pack --wirefold-format=v1 --wirefold-bin "$WF" BASE TARGET NEW_DIR
dfdiff --binary-pack --wirefold-format=v2 --wirefold-bin "$WF" BASE TARGET NEW_DIR
dfdiff --binary-pack --wirefold-format=v3 --wirefold-bin "$WF" BASE TARGET NEW_DIR
```

V1 stores JSON plus addressed literal files. V2 stores one binary manifest
with exact copies and inline literals, recurring edits, identity or a raw
target. Wirefold chooses raw when a bounded program cannot save space.
The largest v2 pack is the target size plus five bytes. This excludes the
three independently trusted SHA-256 pins, which remain mandatory even for
raw transfers. Pack prints the manifest digest. Authenticate it and obtain
base and target digests from trusted metadata. No mode implements
VCDIFF or Git patches. No working tree changes or network access are needed.

The opt-in v3 packer tries one Zstandard frame over the copy program
or the target with the base as a raw prefix. It can emit an ordinary WFD2
packet when compression does not save bytes. Upgrade all readers before
using this selector. The CLI still takes three pins, which cost 195 bytes
if transported as three newline-terminated lowercase hexadecimal strings.
The benchmark counts all three. A signed envelope would add further bytes.

On Unix the transfer replaces the wrapper process, preserving stdout,
stderr, the PID, exit codes and signals. Other platforms wait for the
child and propagate its exit code. A failed invocation can follow a
successful hard link (for example if the caller cannot receive the pin).
Check the destination against independent pins before deciding to retry.
Never delete a racing writer's destination.

## Locked checks on a memory-limited host

Use the same Linux cgroup v2 limits as Apeiron #157 for each build and
its children. The guard verifies a 6 GiB reclaim threshold, 8 GiB RAM cap
and 12 GiB swap ceiling or tighter limits before invoking Cargo. It does
not allocate swap or reserve RAM. Run phases sequentially. Use a bounded
group, delegated systemd user scope or GitHub-hosted Ubuntu runner.
Without enforcement the launcher exits before compilation. Cargo in this
checkout requires a verified scope for rustc and Linux test processes.
Wrap the entire invocation with `bash tools/ci-memory.sh cargo ...` so
the compiler, build scripts and tests share one phase budget. Proof
launchers use the same guard. Prefix direct Lean and Lake commands with
`bash tools/ci-memory.sh` as well.

For dfdiff alone, omit the tree engine. This builds the same source for
line diffs and all three binary commands. Normal builds keep trees enabled.
The ts feature also enables trees. The worker is still a separate executable.

```sh
bash tools/locked-transfer.sh
python3 ../wirefold/verification/transfer/dense.py target/release/dfdiff "$WF"
```

Use the default features for the full tree tests.

```sh
CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_CODEGEN_UNITS=512 \
  bash tools/ci-memory.sh cargo test --locked -j1 -p difffold --lib --tests
CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_INCREMENTAL=0 \
  bash tools/ci-memory.sh cargo --config profile.release.package.apeiron.opt-level=0 \
  --config profile.release.package.apeiron.codegen-units=512 \
  build --locked -j1 --release -p difffold --bin dfdiff
python3 ../wirefold/verification/transfer/contract.py target/release/dfdiff "$WF"
```

The release override reduces compiler memory for Difffold's pinned Apeiron
dependency. Binary dispatch execs the independently optimised Wirefold
executable. The Unix process test covers the three commands, argument
boundaries, format selection, short argument lists, spawn failure, stderr,
status 37 and SIGTERM. See [Wirefold #45](https://github.com/webfold-ai/wirefold/pull/45)
for the decoder, publication controls, paired timings and upstream checks.

Before adding the guard, the Linux x86-64 run with Rust 1.101.0 passed 61 package
tests, built the release dispatcher and exercised both actual Wirefold
formats end to end. Explicit selection overrode a conflicting environment
in both directions. No workspace-wide or optional parser test result
is implied.

## Replay proof and process witnesses

Wirefold owns the decoder and checks the Aeneas-generated extent guard.
Its verification/transfer/Replay.lean proves that accepted COPY and literal
traces for the same base and decoded program agree byte for byte. The
Difffold test exercises those boundaries through the actual CLI.

```sh
WIREFOLD_INVENTORY="$WF" CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 \
  CARGO_PROFILE_DEV_CODEGEN_UNITS=512 bash tools/ci-memory.sh cargo test --locked -j1 -p difffold \
  --test binary_refinement -- --ignored
```

The test requires a WFD2 reader and runs explicitly. A valid program
copies the last source byte, emits a literal and finishes with an aligned
copy ending exactly at both limits. Six rejected packets each have a
correct independent manifest pin. They cover source and destination
overruns, an empty span, a short output, a noncanonical integer and
raw corruption. Each rejection checks the diagnostic and absence of
output or staging files. These examples exercise the Rust implementation.
The Lean trace model starts after parsing.

[Wirefold proof record and dependency scope](https://github.com/webfold-ai/wirefold/blob/a4b6cead9f82f16aadf155f4f08e38c0374a5e51/verification/transfer/PROOF.md)

To exercise an existing release pair without rebuilding either binary,
provide absolute paths in DF and WF and run from the repository root.

```sh
CARGO_BIN_EXE_dfdiff="$DF" rustc --edition=2021 -D warnings --test \
  tests/binary_refinement.rs -o /tmp/dfdiff-replay-test
WIREFOLD_INVENTORY="$WF" /tmp/dfdiff-replay-test --ignored
```

## Verification of v3 dispatch

The standalone locked release passed the argument and process tests, the
independently repinned replay witnesses and the v1 and v2 integration
suite. The dense CLI suite checked 17 SHA-256 round trips, 54 invalid
inputs and six dangling destination symlinks. The latter runs used a
native worker built from the production transfer, inventory and reconcile
sources with Cargo's locked dependency artifacts. See
[Wirefold #45](https://github.com/webfold-ai/wirefold/pull/45) for the
paired run, exact worker build scope and remaining proof boundaries.
