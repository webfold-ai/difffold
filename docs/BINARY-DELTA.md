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
interchangeable. Seeded Rust command-dispatch test added; no Rust compiler
available in the current environment, so not compiled or integration
tested. Existing text/tree modes are not intentionally changed. No
production or performance claim.
