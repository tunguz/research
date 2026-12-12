#!/usr/bin/env python3
"""Sweep all 165 archived cores with the independent formulation of indep.py.

Per core: NSTART TRF starts (own seeds, Haar W, uniform state with 30% on the 2m edge),
then continue the best one for POLISH more evaluations.  Also re-evaluates the track's
stored minimizer z_best with an independent implementation of its objective (penalized
formulation) and with exact polar re-orthonormalization.  Checkpoints after every core.
usage: python sweep.py OUT.json NSTART NFEV POLISH [first last]
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C1-independent')
from indep import ROOT, Core, load_cores  # noqa: E402


def track_objective(zb, edges, m):
    """Independent evaluation of the track's stored point (layout from region_real docstring)."""
    zb = np.asarray(zb, float)
    nv = (len(zb) - 2) // 6
    P = nv // 3
    V = (zb[:3 * nv] + 1j * zb[3 * nv:6 * nv]).reshape(nv, 3)
    a, b = zb[6 * nv], zb[6 * nv + 1]
    u, v = np.sin(a) ** 2, np.sin(b) ** 2
    h = 1 / (2 * m)
    P00, P10, P11, P01 = np.array([.5, .5]), np.array([1 - h, h]), np.array([1., h]), np.array([1., 1.])
    s = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    g = np.array([1.0, s[0] ** 2, s[1] ** 2])
    parts = sorted({u[0] for e in edges for u in e})
    mp = {x: k for k, x in enumerate(parts)}
    assert len(parts) == P, (len(parts), P)
    edges = [((mp[a[0]], a[1]), (mp[b[0]], b[1])) for a, b in edges]
    tot = 0.0
    for x in range(P):
        for i in range(3):
            for j in range(i, 3):
                val = np.vdot(V[3 * x + i], V[3 * x + j]) - (1.0 if i == j else 0.0)
                tot += val.real ** 2 + (val.imag ** 2 if i != j else 0.0)
    for (x, i), (y, j) in edges:
        val = np.vdot(V[3 * x + i], g * V[3 * y + j])
        tot += abs(val) ** 2
    # polar re-orthonormalization -> exactly unitary point, same state
    U = []
    for x in range(P):
        Wl, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
        U.append(Wl @ Vh)
    pol = sum(abs(np.vdot(U[x][:, i], g * U[y][:, j])) ** 2 for (x, i), (y, j) in edges)
    return float(tot), float(pol), [1.0, float(s[0]), float(s[1])]


def main():
    out, NSTART, NFEV, POLISH = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    cores = load_cores()
    lo, hi = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, len(cores))
    table = {r['source'] + ':' + str(r['index']): r
             for r in json.load(open(f'{ROOT}/attack/state/cores/core_table.json'))['cores']}
    try:
        results = json.load(open(out))
    except Exception:
        results = {}
    for cid in range(lo, hi):
        c = cores[cid]
        key = c['source'] + ':' + str(c['index'])
        if key in results:
            continue
        t0 = time.time()
        co = Core(c['edges'], c['m'])
        tr = table[key]
        assert [[tuple(a), tuple(b)] for a, b in tr['edges']] == c['edges']
        starts = []
        best = (np.inf, None, None)
        for k in range(NSTART):
            seed = int(os.environ.get('SEEDBASE', '7000000')) + 1000 * cid + k
            try:
                cost, z, W, nf = co.solve(seed, max_nfev=NFEV)
            except Exception as ex:          # noqa: BLE001
                starts.append(None)
                continue
            starts.append(cost)
            if cost < best[0]:
                best = (cost, z, W)
        cost, z, W = best
        lb = np.concatenate([np.full(9 * co.P, -np.inf), [0.0, 0.0]])
        ub = np.concatenate([np.full(9 * co.P, np.inf), [1.0, 1.0]])
        res = least_squares(co.fun, z, jac=co.jac, args=(W,), method='trf', bounds=(lb, ub),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=POLISH)
        pc = co.cost_at(res.x, W)
        if pc < cost:
            cost, z = pc, res.x
        d = co.describe(z, W)
        tobj, tpol, tamp = track_objective(tr['z_best'], c['edges'], c['m'])
        results[key] = {
            'source': c['source'], 'index': c['index'], 'm': c['m'], 'P': co.P, 'n_edges': co.ne,
            'my_min': cost, 'my_state': d, 'my_starts': starts,
            'my_n_below_1e20': int(sum(1 for s in starts if s is not None and s < 1e-20)),
            'track_min': tr['min_residual2_over_region'], 'track_amplitudes': tr['amplitudes_s1_1'],
            'track_realizable': tr['realizable_in_region'],
            'track_zbest_recomputed_penalized': tobj, 'track_zbest_polar_exact_unitary': tpol,
            'track_zbest_amplitudes_recomputed': tamp,
            'ratio_my_over_track': cost / tr['min_residual2_over_region'],
            'seconds': time.time() - t0,
        }
        json.dump(results, open(out, 'w'), indent=1)
        print(key, 'my %.3e track %.3e ratio %.3f s3 %.5f s2 %.5f | zbest pen %.3e polar %.3e | %.1fs'
              % (cost, tr['min_residual2_over_region'], cost / tr['min_residual2_over_region'],
                 d['s3'], d['s2'], tobj, tpol, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
