#!/usr/bin/env python3
"""EXPLORATORY side check (numerical, not part of the exact re-check):
fractional cover number over ALL Bob POVMs at Phi_3 for orbit representatives of
the unblocked 6-subsets, using the folder's original tool search/povm_check.py
(column_generation; imported read-only, not modified; SDP via CVXPY/Clarabel).
Alice measured library vectors alpha are passed as steered rays conj(alpha)
(evaluator convention: zero iff <a,b> = 0, i.e. alpha^T b = 0).
At each iteration the Farley bound LP/wbest is a valid (numerical) lower bound.
Usage: python -u -B c1a_povm_probe.py OUT_JSON SUBSET [SUBSET ...]   (SUBSET like 0,10,11,12,16,19)
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[3] / 'search'))
import c1a_verify as V          # my library construction
import povm_check as PC          # folder's original tool (read-only)


def main(out, subsets):
    rays, H, Bz, bases = V.build_library()
    lb = V.map_lib_check_indexing(rays, bases, str(HERE.parents[2] / 'povm' / 'verify' / 'lib_check_results.json'))
    res = {}
    for s in subsets:
        S = [int(t) for t in s.split(',')]
        alice = [[np.conj(V.cvec(rays[i])) / np.linalg.norm(V.cvec(rays[i])) for i in lb[x]] for x in S]
        t0 = time.time()
        print('=== subset', S, flush=True)
        try:
            tstar, conv = PC.column_generation(alice, verbose=True, max_iter=60, node_limit=400_000)
            res[s] = {'fractional_cover_all_povm': tstar, 'converged': conv, 'seconds': round(time.time() - t0, 1)}
        except Exception as e:  # node limit etc.
            res[s] = {'error': repr(e), 'seconds': round(time.time() - t0, 1)}
        print(res[s], flush=True)
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2:])
