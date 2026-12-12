#!/usr/bin/env python3
"""C3 stress test (verifier): re-test provisional cores / candidates with real3 using more starts and
more function evaluations, and report where the best solutions sit (log-eigenvalues s of G, whether
rays of different settings collapse).  Numerical only.

usage: num_stress.py --which prov:147,80,... | final:FILE.json | cabello --starts 24 --nfev 4000 --smax 7 --out OUT.json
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


def analyse(pb, R3, z, Pc, ce):
    V, g, _ = pb.split(z)
    s = np.log(g)
    # collapse measure: max |<phi_a,phi_b>| over pairs from different settings (normalised)
    mx = 0.0
    for x in range(Pc):
        for y in range(x + 1, Pc):
            for i in range(3):
                for j in range(3):
                    a, b = V[3 * x + i], V[3 * y + j]
                    c = abs(np.vdot(a, b)) / (np.linalg.norm(a) * np.linalg.norm(b))
                    mx = max(mx, c)
    edge_res = [abs(np.vdot(V[3 * u[0] + u[1]], g * V[3 * v[0] + v[1]])) for u, v in ce]
    return {'s': [float(v) for v in s], 'g_ratio': float(g.max() / g.min()),
            'max_cross_overlap': float(mx), 'max_edge_res': float(max(edge_res) if edge_res else 0)}


def run(edges, starts, nfev, smax, seed0=0):
    import cegar as CG
    import real3 as R3
    R3.SMAX = float(smax)
    ce, Pc, parts = CG.compress(U.canon_edges(edges))
    pb = R3.Problem(Pc, ce)
    best = None
    allres = []
    t0 = time.time()
    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        z0 = pb.start(rng)
        try:
            r1 = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                               max_nfev=1000)
            c1 = 2 * r1.cost
            r2 = least_squares(pb.fun, r1.x, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                               max_nfev=nfev)
            c2 = 2 * r2.cost
        except Exception as ex:  # noqa
            continue
        allres.append((float(c1), float(c2)))
        if best is None or c2 < best[0]:
            best = (c2, r2.x, c1)
    out = {'edges': len(ce), 'settings': Pc, 'starts': starts, 'nfev_extra': nfev, 'smax': smax,
           'best_res2_after_1000': float(min(a for a, b in allres)) if allres else None,
           'best_res2_after_extra': float(best[0]) if best else None,
           'realizable_TOL_1e-20': bool(best and best[0] < R3.TOL),
           'seconds': round(time.time() - t0, 1), 'all': allres}
    if best is not None:
        out['best_analysis'] = analyse(pb, R3, best[1], Pc, ce)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--which', required=True)
    ap.add_argument('--starts', type=int, default=24)
    ap.add_argument('--nfev', type=int, default=4000)
    ap.add_argument('--smax', type=float, default=7.0)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
    jobs = []
    kind, _, rest = a.which.partition(':')
    if kind == 'prov':
        for k in [int(x) for x in rest.split(',')]:
            jobs.append((f'prov{k}', U.edges_from_json(st['provisional'][k]['blocked'])))
    elif kind == 'cand':
        for k in [int(x) for x in rest.split(',')]:
            jobs.append((f'cand_of_prov{k}', U.edges_from_json(st['provisional'][k]['candidate'])))
    elif kind == 'final':
        d = json.load(open(rest))
        jobs.append(('lazy_complete_final_S', U.edges_from_json(d['final']['minimal_S'])))
    elif kind == 'edges':
        d = json.load(open(rest))
        for name, E in d.items():
            jobs.append((name, U.edges_from_json(E)))
    res = {}
    if os.path.exists(a.out):
        res = json.load(open(a.out))
    for name, E in jobs:
        key = f'{name}|smax{a.smax}|nfev{a.nfev}'
        if key in res:
            continue
        r = run(E, a.starts, a.nfev, a.smax)
        res[key] = r
        print(name, json.dumps({k: v for k, v in r.items() if k != 'all'}), flush=True)
        json.dump(res, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
