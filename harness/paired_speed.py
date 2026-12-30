#!/usr/bin/env python3
"""Interleaved, paired in-process timing of difffold and OmniDiff, fixture by fixture.

usage: paired_speed.py --manifest M.tsv --diffs DIFFS --dfold-cli BIN --omni-time BIN --out out.csv
                       [--n 100] [--reps 10] [--seed 1]

For each of `n` fixtures drawn (seeded) from the manifest, the three measurements
  dfold-cli --algo difffold        --reps R   (top-down)
  dfold-cli --algo difffold-refine --reps R   (top-down + refinement)
  omni_time  DIFFS out R fixture.txt          (OmniDiff parse, load, diff)
run back to back in a shuffled order, so the machine load seen by one is, to first order, the load seen
by the others. Each measurement reports per-stage median/min/max over R in-process passes. The 1-minute
load average is recorded before every fixture. This replaces nothing in the cold-process harness; it
answers the question the cold-process timings cannot, which is how the three compare on the same
fixture under the same load.
"""
import argparse, csv, hashlib, json, math, os, random, subprocess, sys, tempfile

ap = argparse.ArgumentParser()
ap.add_argument("--manifest", required=True); ap.add_argument("--diffs", required=True)
ap.add_argument("--dfold-cli", required=True); ap.add_argument("--omni-time", required=True)
ap.add_argument("--out", required=True); ap.add_argument("--n", type=int, default=100)
ap.add_argument("--reps", type=int, default=10); ap.add_argument("--seed", type=int, default=1)
ap.add_argument('--timeout', type=float, default=120)
a = ap.parse_args()
if a.n < 1 or a.reps < 1 or a.timeout <= 0:
    ap.error('positive n, reps and timeout required')
if os.path.exists(a.out) or os.path.exists(a.out + '.attempts.jsonl'):
    ap.error('refusing to overwrite a previous run')

rows = list(csv.DictReader(open(a.manifest), delimiter="\t"))
rng = random.Random(a.seed)
rng.shuffle(rows)
rows = rows[: a.n]

def kv(line):
    return dict(t.split("=", 1) for t in line.split() if "=" in t)

fields = ["fixture", "order", "loadavg1", "nodes_before", "nodes_after", "reps"]
for pre in ("td", "rf"):
    for st in ("parse", "convert", "match", "prod", "refine"):
        for k in ("med", "min", "max"):
            fields.append(f"{pre}_{st}_{k}")
for st in ("parse", "load", "diff"):
    for k in ("med", "min", "max"):
        fields.append(f"omni_{st}_{k}")
def digest(p):
    with open(p, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def invoke(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=a.timeout)
    if p.returncode:
        raise RuntimeError(f'exit={p.returncode}: {p.stderr[-500:]}')
    return p

def number(x):
    v = float(x)
    if not math.isfinite(v) or v < 0:
        raise ValueError('invalid timing')
    return x

failed = 0
with open(a.out + '.attempts.jsonl', 'x') as log, open(a.out, 'x', newline='') as fh:
    log.write(json.dumps({'type':'manifest', 'requested': len(rows), 'seed':a.seed,
        'reps':a.reps, 'timeout_s':a.timeout, 'input_sha256':digest(a.manifest),
        'dfold_sha256':digest(a.dfold_cli), 'omni_sha256':digest(a.omni_time)}) + '\n')
    log.flush()
    w = csv.DictWriter(fh, fieldnames=fields); w.writeheader()
    for i, r in enumerate(rows):
        key = f"{r['dataset']}/{r['fixture']}"
        order = ["td", "rf", "omni"]; rng.shuffle(order)
        with open("/proc/loadavg") as f:
            load = f.read().split()[0]
        out = {"fixture": key, "order": ",".join(order), "loadavg1": load, "reps": a.reps}
        errors = {}
        for tool in order:
            try:
                if tool in ("td", "rf"):
                    algo = "difffold" if tool == "td" else "difffold-refine"
                    p = invoke(["nice", "-n", "10", a.dfold_cli, "--algo", algo, "--reps", str(a.reps), r["before"], r["after"]])
                    d = kv(p.stdout.strip().splitlines()[-1]) if p.stdout.strip() else {}
                    if d.get("status") != "ok":
                        raise RuntimeError("invalid or failed status")
                    out["nodes_before"], out["nodes_after"] = int(d["nodes_b"]), int(d["nodes_a"])
                    for st in ("parse", "convert", "match", "prod", "refine"):
                        for k in ("med", "min", "max"):
                            if st == "refine" and tool == "td" and f"{st}_{k}" not in d:
                                continue
                            out[f"{tool}_{st}_{k}"] = number(d[f"{st}_{k}"])
                else:
                    with tempfile.TemporaryDirectory() as t:
                        lst = os.path.join(t, "f.txt")
                        with open(lst, "w") as f: f.write(key + "\n")
                        csvp = os.path.join(t, "o.csv")
                        invoke(["nice", "-n", "10", a.omni_time, a.diffs, csvp, str(a.reps), lst])
                        with open(csvp) as f: rr = list(csv.DictReader(f))
                        if len(rr) != 1:
                            raise ValueError("expected exactly one result")
                        for st in ("parse", "load", "diff"):
                            for k in ("med", "min", "max"):
                                out[f"omni_{st}_{k}"] = number(rr[0][f"{st}_{k}_ms"])
                log.write(json.dumps({"fixture":key,"arm":tool,"status":"ok"}) + "\n")
            except (OSError, subprocess.TimeoutExpired, RuntimeError, ValueError, KeyError) as exc:
                errors[tool] = str(exc)
                log.write(json.dumps({"fixture":key,"arm":tool,"status":"failed","reason":str(exc)}) + "\n")
            log.flush()
        if errors:
            failed += 1
        else:
            w.writerow({k: out.get(k, "") for k in fields}); fh.flush()
        print(f"{i + 1}/{len(rows)} {key}", file=sys.stderr)
    log.write(json.dumps({"type":"summary","requested":len(rows),"complete":len(rows)-failed,"incomplete":failed})+"\n")
if failed or not rows:
    sys.exit(1)
