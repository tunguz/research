#!/usr/bin/env python3
"""Robustness of 'W empty' verdicts where the bad-word relaxation was FEASIBLE but the
full W SDP was reported infeasible (16 configurations).  A thin (lower-dimensional or
single-point) W could be misreported as infeasible by an interior-point solver.

For each configuration we solve the slack problem
    d* = min_{G >= 0, tr G = 1, Y >= 0}  max_w || sum_x U_{x,w_x} Y_{w,x} U^dag - G ||_F
(d* = 0 iff W contains a PSD point, possibly rank-deficient) and report d*, plus the
best lambda_min(G) among G with all residuals <= 1e-6 if d* is ~0.
Writes p4_results.json.  Numerical (Clarabel).
"""
import json
import os
import sys
import time
import warnings

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import wset  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p4_results.json')


def slack(al):
    import cvxpy as cp
    C = FC.Config(al)
    G = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable(nonneg=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    planes = {C.slot[q]: wset.plane_basis(a) for q, a in enumerate(C.rays)}
    for w in C.words:
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
        acc = 0
        for x, Y in enumerate(Ys):
            U = planes[(x, w[x])]
            acc = acc + U @ Y @ U.conj().T
        D = acc - G
        cons += [cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2) <= s] + [Y >> 0 for Y in Ys]
    prob = cp.Problem(cp.Minimize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    Gv = None if G.value is None else (G.value + G.value.conj().T) / 2
    return {'status': prob.status, 'd_star': None if s.value is None else float(s.value),
            'eig_G': None if Gv is None else np.sort(np.linalg.eigvalsh(Gv))[::-1].tolist(), 'm': C.m, 'words': len(C.words)}


def main():
    names = sys.argv[1].split(',')
    files = [os.path.join(FAM, 'data', f) for f in ('cfg_queue1.json', 'cfg_queue2.json')]
    cfgs = {}
    for f in files:
        for c in json.load(open(f)):
            cfgs[c['name']] = c
    out = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for nm in names:
        if nm in out:
            continue
        t = time.time()
        al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
        try:
            r = slack(al)
        except Exception as e:
            r = {'error': repr(e)}
        r['time'] = round(time.time() - t, 1)
        print(nm, r, flush=True)
        out[nm] = r
        json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
