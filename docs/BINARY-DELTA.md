# Native binary transfer

The existing text/tree engines and their SPEC contracts are unchanged.
Binary mode delegates to an explicitly configured native Wirefold inventory
executable built with its optional FastCDC transfer feature. This avoids
another chunker, another hash implementation, or an extra transitive crate
dependency. A binary transfer is not a git unified patch.

```sh
dfdiff --binary-plan --wirefold-bin /path/to/wirefold-inventory FILE
dfdiff --binary-pack --wirefold-bin /path/to/wirefold-inventory BASE TARGET NEW_DIR
dfdiff --binary-apply --wirefold-bin /path/to/wirefold-inventory BASE DIR MANIFEST_PIN BASE_PIN TARGET_PIN OUT
```

The executable is operator-selected trusted code; arguments are separate
process arguments, never shell interpolation. Apply requires independent
base, target and manifest digest pins, checks ordered extents and literal
identities, and verifies the complete target before no-clobber publication
in the upstream tool. No automatic application to a working tree,
remote fetch, or delta chains. Preserve independent base retention.

This is an opt-in binary copy/literal transfer path, not an RFC 3284
VCDIFF encoder. Use a separately installed upstream Xdelta tool for
interoperable VCDIFF where needed; do not treat two delta formats as
interchangeable.

On Unix the transfer replaces the wrapper process, preserving stdout,
stderr, the PID, exit codes and signals. Other platforms wait for the
child and propagate its exit code. A failed invocation can follow a
successful hard link (for example if the caller cannot receive the pin).
Check the destination against independent pins before deciding to retry.
Never delete a racing writer's destination.

## Native checks

```sh
CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_CODEGEN_UNITS=512 \
  cargo test --locked -j1 -p difffold --lib --bin dfdiff --test binary_process
python3 ../wirefold/verification/transfer/contract.py target/debug/dfdiff /path/to/wirefold-inventory
```

The targeted locked Linux build passed two library tests, one parser test
and the Unix process test on Rust 1.101.0. The process test covers all
three operations, exact argument boundaries, short argument lists,
spawn failure, stderr, status 37 and SIGTERM. The second command passed
against an isolated release build of the Wirefold inventory CLI. See
webfold-ai/wirefold#45 for the paired workloads and build scope.
