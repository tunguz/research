#!/usr/bin/env python3
"""Deeper look at distinct-ray exact cores that the sanity budget did NOT realize in the region.

For each core: (1) bigger region test (m = 13, closed mode, coincident rays allowed), fresh seeds;
(2) unrestricted-metric test with the archived realizer nonmax/real3.py (G = diag(1, e^s1, e^s2),
|s| <= 5, no ordering, no triangle or 2m condition; rays may coincide), reporting the Schmidt
amplitudes of the best point sorted, the triangle slack s2 + s3 - s1 and s1/s3, and the coincident
ray pairs.  Single process.

Usage: python -B deep_fail.py --cores 193,94 --starts 100 --nfev 2000 --out deep_fail.json
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
from stress_c3 import region_test, indep_verify, STATE, M, CG, ROOT  # noqa: E402
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
import real3 as R3  # noqa: E402


def unrestricted(P, edges, starts, nfev, seed0):
    pb = R3.Problem(P, edges)
    best = (np.inf, None)
    for k in range(starts):
        try:
            rng = np.random.default_rng(seed0 + k)
            z0 = pb.start(rng)
            from scipy.optimize import least_squares
            res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                max_nfev=nfev)
            c, z = 2 * res.cost, res.x
        except Exception:
            continue
        if c < best[0]:
            best = (c, z)
        if c < R3.TOL:
            break
    c, z = best
    out = {'ok': bool(c < R3.TOL), 'cost': float(c), 'starts_run': k + 1}
    if z is not None:
        U, g, _ = R3.unpack(z, P)
        s = np.sort(np.sqrt(g))[::-1]
        s = s / s[0]
        out.update({'amplitudes_sorted_s1_1': s.tolist(), 'triangle_slack': float(s[1] + s[2] - 1),
                    's1_over_s3': float(1 / s[2]), 'in_region_m13': bool(s[1] + s[2] > 1 and 26 * s[2] >= 1)})
        ncoinc, dmin = 0, 2.0
        Uo = []
        for x in range(P):
            W_, _, Vh = np.linalg.svd(U[x])
            Uo.append(W_ @ Vh)
        for x in range(P):
            for y in range(x + 1, P):
                for i in range(3):
                    for j in range(3):
                        d = 1 - abs(np.vdot(Uo[x][:, i], Uo[y][:, j])) ** 2
                        dmin = min(dmin, d)
                        ncoinc += d < 1e-6
        out.update({'n_coincident_pairs': int(ncoinc), 'min_cross_ray_distance': float(dmin)})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cores', required=True)
    ap.add_argument('--starts', type=int, default=100)
    ap.add_argument('--nfev', type=int, default=2000)
    ap.add_argument('--polish', type=int, default=3)
    ap.add_argument('--polish-nfev', type=int, default=20000)
    ap.add_argument('--ustarts', type=int, default=60)
    ap.add_argument('--skip-region', action='store_true')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(STATE))
    rows = []
    for k in [int(c) for c in a.cores.split(',') if c]:
        C = st['cores'][k]
        inf = st['core_info'][k]
        ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in C])
        row = {'core': k, 'it': inf.get('it'), 'rule': (inf.get('certificate') or {}).get('rule'),
               'exact_coincident': inf.get('exact_coincident'), 'n_edges': len(C), 'settings': Pc}
        if not a.skip_region:
            t0 = time.time()
            r = region_test(Pc, ce, M, a.starts, a.nfev, a.polish, a.polish_nfev, 5_000_000 + 1000 * k)
            row['region_big'] = {'ok': r['ok'], 'cost': r['cost'], 'nstarts': r['nstarts'], 'retry': r['retry'],
                                 'time': time.time() - t0}
            if r['z'] is not None:
                row['region_big']['state_info'] = {kk: vv for kk, vv in r['pb'].state_info(r['z']).items()
                                                   if kk in ('amplitudes_s1_1', 'triangle_slack', 'active')}
                row['region_big']['verify'] = indep_verify(r['z'], Pc, ce, M)
        t0 = time.time()
        row['unrestricted'] = unrestricted(Pc, ce, a.ustarts, a.nfev, 8_000_000 + 1000 * k)
        row['unrestricted']['time'] = time.time() - t0
        rows.append(row)
        print(json.dumps({kk: (vv if kk != 'region_big' else {q: vv.get(q) for q in ('ok', 'cost', 'nstarts', 'time', 'state_info')})
                          for kk, vv in row.items()}), flush=True)
        json.dump(rows, open(a.out, 'w'), indent=1)
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
