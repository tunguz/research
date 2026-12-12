#!/usr/bin/env python3
"""Borderline core 342 at fixed states just inside the triangle edge (verifier A3/C1-stress).

The track's scan (results/scan342.json) shows f(delta) ~ 4.5e-6 delta^2 along s3 = 1/26
(delta = triangle slack s2 + s3 - 1), down to delta = 1e-6.  The loop counts a realization when
residual^2 < 1e-20 (TOL) at slack > 1e-8 (INTERIOR).  Extrapolating, f < TOL already for
delta < ~4.7e-8, i.e. inside the band (1e-8, 4.7e-8) the core would pass the loop's own
operational realization test although it is (numerically) realizable only on the edge.
Here we minimize over Alice's bases at FIXED states delta in {1e-6, 1e-7, 5e-8, 2e-8} with the
independent Riemannian LM (rlm.py) and report the least residual^2.  Writes fixed342.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import rlm  # noqa: E402

STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')


class Fixed(rlm.RLM):
    def __init__(self, edges, s2, s3):
        super().__init__(edges, 13)
        self.g = np.array([1.0, s2 * s2, s3 * s3])
        self.s2, self.s3 = s2, s3

    def state(self, t):
        return self.g, np.zeros((2, 3)), self.s2, self.s3


def main():
    st = json.load(open(STATE))
    C = st['cores'][342]
    rng = np.random.default_rng(342)
    out = {'core': 342, 'n_edges': len(C), 'track_residual2': st['core_info'][342]['residual2'], 'lines': []}
    s3 = 1.0 / 26
    for delta in [1e-6, 1e-7, 5e-8, 2e-8]:
        s2 = 1.0 - s3 + delta
        pb = Fixed(C, s2, s3)
        best = np.inf
        bestU = None
        for k in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
            f, U, t, _, _ = pb.solve(rng, 1500, t=np.zeros(2))
            if f < best:
                best, bestU = f, U
        # re-evaluate after exact re-orthonormalization
        Uo = np.array([W @ Vh for W, _, Vh in (np.linalg.svd(Ux) for Ux in bestU)])
        f2 = float(np.sum(pb.residual(Uo, np.zeros(2)) ** 2))
        rec = {'delta': delta, 's2': s2, 's3': s3, 'slack': s2 + s3 - 1, 'min_res2': float(best),
               'min_res2_reorth': f2, 'passes_loop_test': bool(f2 < 1e-20 and s2 + s3 - 1 > 1e-8),
               'ratio_to_4.5e-6_delta2': float(f2 / (4.5e-6 * delta ** 2))}
        out['lines'].append(rec)
        print(rec, flush=True)
        json.dump(out, open(os.path.join(HERE, 'fixed342.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
