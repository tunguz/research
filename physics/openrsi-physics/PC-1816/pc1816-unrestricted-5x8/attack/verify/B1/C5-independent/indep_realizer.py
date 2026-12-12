#!/usr/bin/env python3
"""Independent numerical realizer for the one-edge-deleted subgraphs (claim C5 soundness control).

Different method from nonmax/real3.py (LM with analytic Jacobian in its own parameterization):
  * WLOG (unitary change of basis) K^-1 = D = diag(1, e^{s1}, e^{s2}), s bounded in [-SB, SB];
  * setting x: orthonormal basis = Q factor of the QR decomposition of a free complex 3x3
    matrix A_x (redundant 18-parameter chart, exact orthonormality by construction);
  * vertex vectors v = D^{1/2} phi, so within-setting v^* K v' = phi^* phi' = 0 exactly and an
    edge u ~ w requires phi_u^* D phi_w = 0;
  * scipy least_squares, method 'trf' with finite-difference Jacobian, own random seeds.
Reported: best sum |phi_u^* D phi_w|^2 (D scaled so max entry = 1), cond(D) = max/min entry,
smallest singular value of the residual Jacobian at the solution (full row rank + tiny residual
=> an exact solution nearby), min angle between distinct rays (diagnostic only).
usage: indep_realizer.py OUT_JSONL [--starts N] [--sb 6]
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

BASE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
P4 = BASE + '/nonmax/results/cegar_P4B11_state.json'
X4 = BASE + '/attack/exact/certify/exact_cegar_X4_state.json'


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class Prob:
    def __init__(self, P, edges, sb):
        self.P, self.edges, self.sb = P, edges, sb
        self.n = 2 + 18 * P

    def unpack(self, z):
        s = z[:2]
        D = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
        Us = []
        for x in range(self.P):
            a = z[2 + 18 * x: 2 + 18 * (x + 1)]
            A = (a[:9] + 1j * a[9:]).reshape(3, 3)
            Q, R = np.linalg.qr(A)
            Us.append(Q)
        return D, Us

    def res(self, z):
        D, Us = self.unpack(z)
        Dn = D / D.max()
        out = []
        for (u, w) in self.edges:
            pu = Us[u[0]][:, u[1]]
            pw = Us[w[0]][:, w[1]]
            val = np.vdot(pu, Dn * pw)
            out += [val.real, val.imag]
        return np.array(out)


def solve(P, edges, starts, sb, seed0):
    pr = Prob(P, edges, sb)
    lb = np.full(pr.n, -np.inf)
    ub = np.full(pr.n, np.inf)
    lb[:2], ub[:2] = -sb, sb
    best = None
    for st in range(starts):
        rng = np.random.default_rng(seed0 + 7919 * st)
        z0 = rng.normal(size=pr.n)
        z0[:2] = rng.uniform(-2, 2, size=2)
        try:
            r = least_squares(pr.res, z0, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15,
                              gtol=1e-15, max_nfev=4000, x_scale='jac')
        except Exception as ex:  # pragma: no cover
            continue
        c = float(np.sum(pr.res(r.x) ** 2))
        if best is None or c < best[0]:
            best = (c, r.x.copy(), r.jac.copy(), st)
        if c < 1e-26:
            break
    c, z, J, st = best
    D, Us = pr.unpack(z)
    sv = np.linalg.svd(J, compute_uv=False)
    # rays distinctness diagnostic (vectors v = D^{1/2} phi)
    vs = [np.sqrt(D) * Us[x][:, i] for x in range(P) for i in range(3)]
    minang = 1.0
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            a, b = vs[i] / np.linalg.norm(vs[i]), vs[j] / np.linalg.norm(vs[j])
            minang = min(minang, float(np.sqrt(max(0.0, 1 - abs(np.vdot(a, b)) ** 2))))
    return {'residual2': c, 'start_used': st, 'condD': float(D.max() / D.min()),
            'D': [float(x) for x in D / D.max()], 'jac_rows': int(J.shape[0]),
            'jac_sigma_min': float(sv[min(J.shape) - 1]) if J.shape[0] <= J.shape[1] else float(sv[-1]),
            'min_ray_sine': minang}


def main():
    out = sys.argv[1]
    starts = 12
    sb = 6.0
    args = sys.argv[2:]
    if '--starts' in args:
        starts = int(args[args.index('--starts') + 1])
    if '--sb' in args:
        sb = float(args[args.index('--sb') + 1])
    p4 = json.load(open(P4))['cores']
    x4 = json.load(open(X4))['cores']
    jobs = [('P4', k, p4[k]) for k in (1, 8, 19, 13)] + [('X4', 0, x4[0])]
    with open(out, 'w') as fh:
        for tag, k, core in jobs:
            core = [tuple(map(tuple, e)) for e in core]
            # sanity: the full core itself should NOT be realizable
            ce, Pc = compress(core)
            t0 = time.time()
            full = solve(Pc, ce, starts, sb, 12345 + 1000 * k)
            rec = {'tag': tag, 'core': k, 'dropped_edge': None, 'n_edges': len(ce), 'P': Pc, **full,
                   'seconds': round(time.time() - t0, 1)}
            fh.write(json.dumps(rec) + '\n'); fh.flush(); print(json.dumps(rec), flush=True)
            for drop in range(len(core)):
                sub = core[:drop] + core[drop + 1:]
                ce, Pc = compress(sub)
                t0 = time.time()
                r = solve(Pc, ce, starts, sb, 777 + 100 * drop + 1000 * k)
                rec = {'tag': tag, 'core': k, 'dropped_edge': drop, 'n_edges': len(ce), 'P': Pc, **r,
                       'seconds': round(time.time() - t0, 1)}
                fh.write(json.dumps(rec) + '\n'); fh.flush(); print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
