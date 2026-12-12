#!/usr/bin/env python3
"""C8 stress (run 2): deep polish of the closest interior near-realizations found by
indep_realize.py (sets whose best point had cond(G) strictly inside the bound).
Same independent formulation; long trf runs from several starts, then a long polish of the
best point, recording diagnostics that show what degenerates along the way.
usage: deep_polish.py NAME_INDEX(e.g. 18) CBOUND OUT_JSON
"""
import json
import math
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_realize as R  # noqa: E402

ROOT = R.ROOT


def diag(z, prob):
    verts, Ea, Eb, Wa, Wb, n = prob
    phi, g = R.unpack(z, n)
    phin = phi / np.linalg.norm(phi, axis=1)[:, None]
    # steered vectors s = Lambda conj(phi), Lambda = diag(sqrt g)
    s = np.sqrt(g)[None, :] * np.conj(phin)
    sn = s / np.linalg.norm(s, axis=1)[:, None]
    mincomp = float(np.min(np.abs(phin)))  # closeness of some ray to a coordinate plane
    maxcomp = float(np.max(np.abs(phin)))  # closeness of some ray to a G-eigenvector
    # smallest singular value of each setting's steered vectors present (near-dependence)
    smin = 1.0
    for x in sorted({v[0] for v in verts}):
        ids = [i for i, v in enumerate(verts) if v[0] == x]
        if len(ids) >= 2:
            smin = min(smin, float(np.linalg.svd(sn[ids].T, compute_uv=False)[-1]))
    return {'resid': float(np.linalg.norm(R.resid(z, prob))), 'cond': float(1 / min(g)),
            'g': [float(t) for t in g], 'min_cross_raysep': float(R.min_raysep(z, prob)),
            'min_abs_component': mincomp, 'max_abs_component': maxcomp,
            'min_sv_steered_in_setting': smin}


def main():
    k, Cb, out = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    x5 = json.load(open(os.path.join(R.CERT, 'exact_cegar_X5_state.json')))['cores']
    C = x5[k]
    prob = R.make_problem(C)
    n = prob[5]
    lnC = math.log(Cb)
    lo = np.full(6 * n + 2, -np.inf); hi = np.full(6 * n + 2, np.inf)
    lo[6 * n:] = -lnC; hi[6 * n:] = 0.0
    rng = np.random.default_rng(7 + k)
    best = None
    t0 = time.time()
    trace = []
    for s in range(10):
        z0 = np.clip(R.random_start(prob, rng, lnC), lo + 1e-12, hi - 1e-12)
        sol = least_squares(R.resid, z0, args=(prob,), bounds=(lo, hi), method='trf',
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        r = float(np.linalg.norm(sol.fun))
        trace.append(r)
        if best is None or r < best[0]:
            best = (r, sol.x.copy())
    z = best[1]
    stages = [dict(stage='best_of_10', **diag(z, prob))]
    for rep in range(6):
        # renormalise rays (gauge) and polish further
        zz = z.copy()
        Z = zz[:6 * n].reshape(n, 6)
        nrm = np.linalg.norm(Z, axis=1)
        Z /= nrm[:, None]
        zz[:6 * n] = Z.ravel()
        sol = least_squares(R.resid, zz, args=(prob,), bounds=(lo, hi), method='trf',
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        z = sol.x
        stages.append(dict(stage=f'polish_{rep}', **diag(z, prob)))
        if stages[-1]['resid'] < 1e-13 or time.time() - t0 > 420:
            break
    res = {'set': f'X5[{k}]', 'edges': len(C), 'C_bound': Cb, 'start_resids': trace, 'stages': stages,
           'secs': round(time.time() - t0, 1)}
    with open(out, 'w') as f:
        json.dump(res, f, indent=1)
    for st in stages:
        print(f"X5[{k}] C={Cb:.0f} {st['stage']}: resid={st['resid']:.3e} cond={st['cond']:.4g} "
              f"raysep={st['min_cross_raysep']:.2e} mincomp={st['min_abs_component']:.2e} "
              f"maxcomp={st['max_abs_component']:.6f} svmin={st['min_sv_steered_in_setting']:.2e}", flush=True)


if __name__ == '__main__':
    main()
