# difffold

![difffold](assets/social-card.png)

A Rust library that finds the differences between two texts or two trees, and writes patches that `git apply` accepts.

## Status

Research build, version 0.0.1. The API is unstable. The crate is not published on crates.io (`publish = false`). It needs Rust 1.89.0 or later. The test commands below are the ones from the previous README. They were not re-run for this rewrite, so treat them as not verified here.

## What it does

The library has three engines that solve different problems. `lines` finds a minimal line diff of two byte strings, with the same objective as `git diff --minimal`. `diff` computes a top-down edit distance between two ordered trees. It accepts a result only when a bound proves it, and it replays every edit script on the "before" tree. `ted` computes the general ordered-tree edit distance (the Zhang-Shasha objective) with an optimal node mapping and a checker for that mapping.

A separate step, `refine`, repairs the top-down mapping across levels to find moves, reorders, wraps and unwraps. Its result is a heuristic, not an optimum. `unified` writes unified patches, and the `dfdiff` binary prints them. There is also a three-way line merge (`merge`).

The tree engines measure different things, so their distances and mappings cannot be compared. The tree engines have been measured on eight languages with tree-sitter parsers (C, Go, Java, JavaScript, Python, Rust, TSX, TypeScript). The library itself has no parser dependency.

Part of the correctness argument is in Lean 4 (`proof/`). Some proofs cover a model of the algorithm and some cover Rust code extracted with Aeneas. No proof covers the `ted` solver as a whole, or `diff` from end to end. Read [docs/EVIDENCE.md](docs/EVIDENCE.md) for the evidence table, the limits and the comparisons with other tools. Their speed and accuracy figures sit there, each with its method and the machine it ran on. [SPEC.md](SPEC.md) states the contracts of `diff`.

## Quick start

```sh
cargo test --locked --workspace
cargo test --locked -p difffold --features ts
cargo run --locked -p difffold --bin dfdiff -- -U3 OLD NEW
```

`dfdiff` prints a unified diff. You can also use it as a git external diff helper: `GIT_EXTERNAL_DIFF=dfdiff git diff`. The benchmark harness and accuracy scorer need an OmniDiff checkout. See [docs/REPRODUCING.md](docs/REPRODUCING.md).

## Scope and non-goals

- `diff` supports unit cost per node only. Custom costs are not supported.
- `ted` has no move operation. A moved subtree is a delete plus an insert.
- Accuracy was scored against two ground truths (OmniDiff and the DiffBenchmark Defects4J oracle). It has not been measured against difftastic, diffsitter or imara-diff.
- Timing numbers depend on machine load. Many are historical or preliminary. See `docs/EVIDENCE.md`.

## Licence

Apache-2.0. See [LICENSE](LICENSE).

## Attribution

Related tools used as baselines: GumTree, APTED (through the `apted` crate), OmniDiff, difftastic and imara-diff. They are described in the "Related work" notes in [docs/EVIDENCE.md](docs/EVIDENCE.md) and keep their own licences. See [CONTRIBUTORS.md](CONTRIBUTORS.md) for people.

## Security contact

See [SECURITY.md](SECURITY.md). The library forbids `unsafe` code. Report vulnerabilities privately as that file describes.
