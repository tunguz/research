#!/bin/sh
# Track Z replay.  PY = venv python for the numerical steps; the exact verifier needs only python3.
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
# exact re-check of every certificate (standard library only)
python3 -B verify_certs.py
# numerical pipeline (each step writes into data/ or certs/):
# $PY -B dedup.py                       # classes and equivalences -> data/z6c_classes.json
# $PY -B scan.py 0 2; $PY -B scan.py 1 2   # unexcludable words at I, W by cutting planes
# $PY -B cert_batch.py 0 1              # exact dead / W-empty certificates
# $PY -B rescan.py 110 153              # recheck of two W verdicts
# $PY -B batch_pairs.py I               # exact anticliques at I for classes alive at I
# $PY -B do_pairs.py 24 1 3 --mode I --target 7 --extra 3 --tag target
# $PY -B wext_batch.py 0 2; $PY -B wext_batch.py 1 2; $PY -B wext.py 24 1 3 --tag target
# $PY -B batch_pairs.py P 0 2 --want 8; $PY -B wpoints.py 24 1 3 --tag target
# $PY -B probe_c000.py 0.05,0.15,0.3 2
# any-state anticliques (W-uniform pairs, exact pairW certificates):
# for p in 0 1 2; do $PY -B wgraph.py 24 1 3 --tag target --top 22 --part $p --nparts 3; done
# for p in 0 1 2; do $PY -B wgraph.py 24 1 3 --tag target --top 32 --part $p --nparts 3 --round 1; done
# $PY -B wgraph.py 24 1 3 --tag target --top 32 --combine
# for p in 0 1; do $PY -B wgraph.py 23 2 5 --tag c157 --top 22 --part $p --nparts 2; done; $PY -B wgraph.py 23 2 5 --tag c157 --top 22 --combine
# $PY -B make_results.py
