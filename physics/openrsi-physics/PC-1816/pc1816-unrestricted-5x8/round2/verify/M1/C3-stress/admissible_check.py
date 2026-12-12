#!/usr/bin/env python3
"""Realizability floor of provisional cores restricted EXACTLY to the 5x8 admissible region (numerical).

real3 parametrises G = diag(1, e^{s1}, e^{s2}) with |s_i| < SMAX (a box).  Here G is sorted WLOG
(a permutation is unitary) and constrained to g_max/g_min <= R (R = 676 for 5x8, i.e. s1 <= 2*13*s3):
    u = ln(R) (1 + tanh t1)/2,  a = u (1 + tanh t2)/2,  g = (1, e^a, e^u).
Same residuals and analytic Jacobian as nonmax/real3.py otherwise.

usage: admissible_check.py --prov 147,80,... [--R 676] [--starts 16] [--nfev 4000] --out OUT.json
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
sys.path.insert(0, M1)
import m1util as U  # noqa: E402
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402


def make_problem(R3, LR):
    class AdmProblem(R3.Problem):
        def split(self, z):
            V = (z[:3 * self.nvec] + 1j * z[3 * self.nvec:6 * self.nvec]).reshape(self.nvec, 3)
            t1, t2 = z[6 * self.nvec:6 * self.nvec + 2]
            th1, th2 = np.tanh(t1), np.tanh(t2)
            u = LR * (1 + th1) / 2
            du1 = LR * (1 - th1 ** 2) / 2
            a = u * (1 + th2) / 2
            da1 = du1 * (1 + th2) / 2
            da2 = u * (1 - th2 ** 2) / 2
            g = np.array([1.0, np.exp(a), np.exp(u)])
            dg = np.zeros((2, 3))
            dg[0, 1] = g[1] * da1
            dg[0, 2] = g[2] * du1
            dg[1, 1] = g[1] * da2
            return V, g, dg
    return AdmProblem


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--prov', required=True)
    ap.add_argument('--R', type=float, default=676.0)
    ap.add_argument('--starts', type=int, default=16)
    ap.add_argument('--nfev', type=int, default=4000)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    import cegar as CG
    import real3 as R3
    AP = make_problem(R3, np.log(a.R))
    st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
    res = json.load(open(a.out)) if os.path.exists(a.out) else {}
    # Jacobian sanity check against finite differences on a random point
    E0 = U.edges_from_json(st['provisional'][int(a.prov.split(',')[0])]['blocked'])
    ce0, Pc0, _ = CG.compress(E0)
    pb0 = AP(Pc0, ce0)
    z = pb0.start(np.random.default_rng(1))
    J = pb0.jac(z)
    h = 1e-7
    Jn = np.zeros_like(J)
    for j in range(len(z)):
        dz = np.zeros_like(z); dz[j] = h
        Jn[:, j] = (pb0.fun(z + dz) - pb0.fun(z - dz)) / (2 * h)
    jerr = float(np.max(np.abs(J - Jn)))
    print('jacobian max abs error vs finite differences:', jerr, flush=True)
    res['_jacobian_check'] = jerr
    for k in [int(x) for x in a.prov.split(',')]:
        key = f'prov{k}|R{a.R}'
        if key in res:
            continue
        E = U.edges_from_json(st['provisional'][k]['blocked'])
        ce, Pc, _ = CG.compress(E)
        pb = AP(Pc, ce)
        t0 = time.time()
        best = None
        allr = []
        for s in range(a.starts):
            z0 = pb.start(np.random.default_rng(s))
            r1 = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                               max_nfev=1000)
            r2 = least_squares(pb.fun, r1.x, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                               max_nfev=a.nfev)
            allr.append((float(2 * r1.cost), float(2 * r2.cost)))
            if best is None or 2 * r2.cost < best[0]:
                best = (2 * r2.cost, r2.x)
        V, g, _ = pb.split(best[1])
        rec = {'edges': len(ce), 'settings': Pc, 'R': a.R, 'starts': a.starts, 'nfev_extra': a.nfev,
               'best_res2': float(best[0]), 'best_g': [float(x) for x in g], 'best_ratio': float(g.max() / g.min()),
               'realizable_TOL_1e-20': bool(best[0] < R3.TOL), 'seconds': round(time.time() - t0, 1),
               'loop_recheck_res2_smax7': st['provisional'][k].get('numcore_res2'), 'all': allr}
        res[key] = rec
        print(key, json.dumps({kk: v for kk, v in rec.items() if kk != 'all'}), flush=True)
        json.dump(res, open(a.out, 'w'), indent=1)
    json.dump(res, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
