#!/usr/bin/env python3
"""Positive control for the real3 realizability test (numerical): planted realizable G-orthogonality
graphs on 5 settings (3 edges per new setting, 12 edges in all, the size of the provisional cores),
at a moderate G and at G near the edge of the 5x8 admissible region (g_max/g_min ~ 600 < 676).
The loop's candidate test (12 LM starts, SMAX 7, TOL 1e-20) must declare them realizable.
"""
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
sys.path.insert(0, M1)
import m1util as U  # noqa: E402
import numpy as np  # noqa: E402


def null1(rows):
    _, _, vh = np.linalg.svd(np.array(rows))
    return np.conj(vh[-1])


def planted(rng, g, P=5):
    G = np.diag(g)
    V = {}
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    for i in range(3):
        V[(0, i)] = Q[:, i]
    edges = []
    for x in range(1, P):
        prev = [k for k in V if k[0] < x]
        idx = rng.choice(len(prev), 3, replace=False)
        a, b, c = [prev[i] for i in idx]
        # phi0: G-orthogonal to a and b  (phi^* G a = 0  <=>  phi orthogonal to G a)
        phi0 = null1([np.conj(G @ V[a]), np.conj(G @ V[b])])
        phi0 /= np.linalg.norm(phi0)
        phi1 = null1([np.conj(phi0), np.conj(G @ V[c])])
        phi1 /= np.linalg.norm(phi1)
        phi2 = null1([np.conj(phi0), np.conj(phi1)])
        phi2 /= np.linalg.norm(phi2)
        V[(x, 0)], V[(x, 1)], V[(x, 2)] = phi0, phi1, phi2
        edges += [((x, 0), a), ((x, 0), b), ((x, 1), c)]
    E = U.canon_edges(edges)
    res = max(abs(np.vdot(V[u], G @ V[v])) for u, v in E)
    return E, res


def main():
    import cegar as CG
    import real3 as R3
    R3.SMAX = 7.0
    rng = np.random.default_rng(12345)
    out = []
    for kind, g in [('moderate', np.array([1.0, 2.5, 0.4])), ('moderate', np.array([1.0, 0.2, 3.0])),
                    ('moderate', np.array([1.0, 1.7, 6.0])),
                    ('near_admissible_edge', np.array([1.0, np.exp(-6.4), 1.0])),
                    ('near_admissible_edge', np.array([1.0, np.exp(-3.2), np.exp(3.2)])),
                    ('near_admissible_edge', np.array([1.0, np.exp(6.3), np.exp(0.5)]))]:
        E, pres = planted(rng, g)
        ce, Pc, parts = CG.compress(E)
        best, nstart = np.inf, 0
        for k in range(12):          # same protocol as the loop's candidate test (12 starts, stop early)
            c, z = R3.one_start((Pc, ce, 50_000 + k, {}))
            nstart += 1
            best = min(best, c)
            if best < R3.TOL:
                break
        rec = {'kind': kind, 'g_ratio': float(g.max() / g.min()), 'edges': len(E), 'planted_max_res': float(pres),
               'best_res2': float(best), 'starts_used': nstart, 'declared_realizable': bool(best < R3.TOL)}
        print(json.dumps(rec), flush=True)
        out.append(rec)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'positive_control.json'), 'w'),
              indent=1)


if __name__ == '__main__':
    main()
