#!/usr/bin/env python3
"""C4-stress: at FIXED interior states G = diag(1, s2^2, s3^2), find the least residual over
Alice's bases (float64 LM, several starts), then refine the best point with minimum-norm
Gauss-Newton in 60-digit arithmetic with G held fixed.  Convergence to ~0 => a realization at
that (interior) state; a plateau => a positive local minimum.
Usage: python -B newton_fixed.py CORE_INDEX s2 s3 [s2 s3 ...]"""
import json, os, sys, time
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa
from scan_core import Fixed, lmfix  # noqa
from newton_mp import mp_res  # noqa
mp.mp.dps = 60


def newton_fixed(x0, ia, ib, P, s2, s3, iters=10):
    x = [mp.mpf(float(t)) for t in x0] + [mp.mpf(s2), mp.mpf(s3)]
    n = 18 * P
    hist = []
    for it in range(iters):
        r = mp_res(x, ia, ib, P)
        nr2 = sum(t * t for t in r)
        hist.append(float(nr2))
        if nr2 < mp.mpf(10) ** -90:
            break
        eps = mp.mpf(10) ** -30
        J = mp.matrix(len(r), n)
        for j in range(n):
            xp = x[:]
            xp[j] += eps
            rp = mp_res(xp, ia, ib, P)
            for i in range(len(r)):
                J[i, j] = (rp[i] - r[i]) / eps
        JJt = J * J.T
        for i in range(len(r)):
            JJt[i, i] += mp.mpf(10) ** -40
        y = mp.lu_solve(JJt, mp.matrix(r))
        dx = J.T * y
        x = [x[j] - dx[j] for j in range(n)] + x[n:]
    r = mp_res(x, ia, ib, P)
    return hist + [float(sum(t * t for t in r))]


def main():
    k = int(sys.argv[1])
    pts = [(float(sys.argv[i]), float(sys.argv[i + 1])) for i in range(2, len(sys.argv), 2)]
    st = json.load(open(os.path.join(IR.TR, 'results/coincident_state.json')))
    ce, P = IR.compress(st['cores'][k])
    rng = np.random.default_rng(7 + k)
    out = []
    for s2, s3 in pts:
        pb = Fixed(ce, P, s2, s3)
        best = []
        for _ in range(10):
            c, x = lmfix(pb, rng.normal(size=18 * P), 6000)
            best.append((c, x))
        best.sort(key=lambda t: t[0])
        for c, x in best[:2]:
            hist = newton_fixed(x, pb.ia, pb.ib, P, s2, s3)
            rec = {'s2': s2, 's3': s3, 'slack': s2 + s3 - 1, 'lm_cost': c, 'newton_res2_history': hist}
            out.append(rec)
            print(json.dumps(rec), flush=True)
            json.dump({'core_index': k, 'results': out}, open(os.path.join(HERE, f'newton_fixed_{k}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
