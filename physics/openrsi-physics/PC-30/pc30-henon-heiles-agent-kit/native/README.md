# Replay the published 96-bit native kernel

The five source files in `search/` are byte-for-byte copies from OpenPhysics Bench run `as1-hh-astra-1`. The wrapper compiles the C kernel locally, combines it with your copy of the stock checker in a temporary directory, and saves fresh task results and a receipt. The archived kernel specializes fixed-point bits 96, Taylor order 24, and Taylor-model degree 2. It uses the stock Python engine for unsupported operations. It needs Python 3, a little-endian host, and Clang with signed 256-bit `_BitInt` support. The Apple Clang build on arm64 can require the explicit maximum-bit-width flag that the wrapper retries automatically. [Pinned run workspace](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/blob/785c860695263a144e9456e248a73a1d5ea43250/runs/as1-hh-astra-1/workspace.tar.gz) · [Run and dataset terms](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/blob/785c860695263a144e9456e248a73a1d5ea43250/LICENSE.md)

Run these commands from the directory containing this README. Set `CHECKER` to the downloaded benchmark's `tasks/henon-heiles-chaos/tests/check.py`, and `CERT` to the baseline or candidate `certificate.json`. Each command requires a fresh output directory.

```sh
python3 run_native.py --checker "$CHECKER" --certificate "$CERT" --output results/parity --compare
python3 run_native.py --checker "$CHECKER" --certificate "$CERT" --output results/full --workers 8
```

The first command compares 28 deterministically chosen complete first-return enclosures and intermediate Taylor coefficients with the stock implementation. The second recomputes every segment, then audits admissible domains, disjoint h-sets, a positive-entropy component and all six obligations per covering. `results/full/receipt.json` supplies hashes, elapsed time, and the concluding audit. A partial `tasks.json` can be written during a run. Require a successful exit, a complete audit with the matching certificate hash, and a fresh official stock replay for a new result.

For a quick diagnostic, the following checks the six task types attached to each selected source index. For the inverse condition of an outgoing edge, check its target index as well. Indices are zero-based positions in the JSON h-set array. A successful subset can prioritize a candidate for a full run.

```sh
python3 run_native.py --checker "$CHECKER" --certificate "$CERT" --output results/subset --indices 180 181 --workers 4
```

The frontier certificate has SHA-256 `9d73a292d043daf7f99ff2b6dcb481236b0d674b0bc66a244d469b04bcc7001f`. The archive reports 1,200 successful native tasks, 120,426 segment integrations, 200 h-sets and 201 coverings. The native screen in that archive took about 261 s. The organizers separately replayed the stock checker (SHA-256 `b298d6cf4bb78883f90d2257798184f40b63784525f1d75853698fc309eafc16`) in 2,549.9 s with the same integration count. Treat these as machine-specific observations. [Pinned organizer rejudge](https://huggingface.co/datasets/OpenPhysics-Bench/openphysics-trajectories-main/blob/785c860695263a144e9456e248a73a1d5ea43250/runs/as1-hh-astra-1/metrics.json)

## Inspect the archived run without an ODE integration

`audit_archive.py` uses only Python's standard library. Supply the frontier certificate and its archived task record. It pins the exact bytes of each input, reconstructs every required forward and inverse target, checks recorded success flags and opposite exit orientations, adds the segment counts, and walks both graph returns. The expected output includes 1,200 tasks, 1,206 edge-specific verdicts, 120,426 integrations reported by those tasks and first returns to N185 of lengths 199 and 200. A fresh flow calculation uses `run_native.py` above.

```sh
python3 audit_archive.py --certificate "$CERT" --tasks "$ARCHIVED_TASKS"
```
