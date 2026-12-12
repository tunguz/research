#!/usr/bin/env python3
"""Check that each of the 27 pool_big600 representatives is excludable at G = I/3
(I/3 in cone(elig T)), with cvxpy/SCS: min ||I/3 - sum generators||_F.
Usage: big27_at_I.py out.json"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402
import undecided_wa as UW  # noqa: E402
import cvxpy as cp  # noqa: E402
from fl_common import Setup, NW, bool_to_bits  # noqa: E402


def main():
    out = sys.argv[1]
    S = Setup()
    d = np.load(os.path.join(IP.LAND, 'pool_big600.npz'))
    res = []
    for r in d['packed']:
        T = bool_to_bits(np.unpackbits(r)[:NW].astype(bool))
        E = S.elig(T)
        cons = []
        G1 = UW.cone_expr(S, E, cons)
        prob = cp.Problem(cp.Minimize(cp.norm(G1 - np.eye(3) / 3, 'fro')), cons)
        prob.solve(solver=cp.SCS, eps=1e-10, max_iters=100000)
        res.append({'size': int(np.unpackbits(r)[:NW].sum()), 'dist_to_I3': float(prob.value), 'status': prob.status})
        print(res[-1], flush=True)
    json.dump({'max_dist': max(x['dist_to_I3'] for x in res), 'items': res}, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
