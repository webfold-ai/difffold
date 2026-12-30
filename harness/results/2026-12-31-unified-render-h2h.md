# 2026-12-31 unified patch output renderer

Actual local run, Rust 1.97.0, x86_64 Linux shared host. Baseline: PR head 6dae100f6f4f9941a13fb4f139e564b781f8689d. New renderer: d1524f1cf3ed2eb57d8959a9f982eabd02fccc5a. Identical line algorithm (`src/lines.rs`) in both arms; no alignment/proof code changed. Standalone rustc -O of the two actual source modules. Reproduce: `bash harness/unified_render_h2h.sh`. 8,000 generated pairs × both algorithms × five contexts, plus 24 create/delete checks: **80,024 byte-identical**. Three focused Rust tests passed. Each speed arm alternated, five blocks × three iterations, median of medians. 100k deterministic source lines.

| Workload | Before ms | After ms | before/after | Patch bytes |
|---|---:|---:|---:|---:|
| unchanged | 37.9595 | 0.5601 | 67.767 | 0 |
| sparse ctx3 | 92.1357 | 92.3081 | 0.998 | 3418 |
| spread ctx3 | 117.3071 | 116.6871 | 1.005 | 695540 |
| spread ctx0 | 265.2982 | 144.0154 | 1.842 | 95643 |
| dense ctx3 | 274.9613 | 235.8010 | 1.166 | 5800089 |

Separate one-process observations (Python getrusage child max RSS): unchanged 16,292 vs 10,680 KiB; spread ctx0 18,720 vs 18,712 KiB. Not a stable peak-RSS estimate. No-op check avoids split/diff; streaming hunk cursor removes per-line Op and changed-index vectors, and repeated prefix scans for pure insertion/deletion hunks. Does not claim better patch size or faster apply, or parity with binary delta formats. Corpus-wide peer rerun and Lean extraction remain separate, unexecuted here.
