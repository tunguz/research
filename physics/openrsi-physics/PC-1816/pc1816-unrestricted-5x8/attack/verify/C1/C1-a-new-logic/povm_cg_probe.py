#!/usr/bin/env python3
"""Optional NUMERICAL probe (SDP-based, not exact): fractional cover number
over ALL Bob POVMs at the maximally entangled state for one representative
of each non-Cabello orbit of unblocked 6-subsets, using the archived
search/povm_check.column_generation (imported read-only, run with -B).
Convention of search/evaluator.Config: Alice rays a = conj(alpha), where
alpha is Alice's physical measured vector (zero iff alpha^T beta = 0).

Usage: python -B povm_cg_probe.py "0,10,11,12,16,19" OUT.json
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[3] / 'search'))
import indep_unblocked6 as I          # noqa: E402
import povm_check as PC               # noqa: E402


def main(idx_str, out):
    idx = [int(t) for t in idx_str.split(',')]
    rays, bm, Bz = I.build_library()
    perm = I.lib_check_order(rays, bm, HERE.parents[3] / 'attack' / 'povm' / 'verify' / 'lib_check_results.json')
    bases = [bm[perm[k]] for k in range(22)]
    alice = []
    for x in idx:
        B = []
        for i in bases[x]:
            v = I.to_c(rays[i])
            v = v / np.linalg.norm(v)
            B.append(np.conj(v))          # evaluator convention a = conj(alpha)
        alice.append(B)
    t = time.time()
    try:
        tstar, done = PC.column_generation(alice, verbose=True, max_iter=60, node_limit=400_000)
        rec = {'alice': idx, 'fractional_cover_all_povms_phi3': float(tstar),
               'converged': bool(done), 'seconds': round(time.time() - t, 1)}
    except RuntimeError as e:
        rec = {'alice': idx, 'error': str(e), 'seconds': round(time.time() - t, 1)}
    print(json.dumps(rec), flush=True)
    json.dump(rec, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
