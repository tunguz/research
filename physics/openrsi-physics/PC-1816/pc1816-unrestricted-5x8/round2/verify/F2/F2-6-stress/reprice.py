#!/usr/bin/env python3
"""Re-price a stored best dual (checkpoint of a stopped F2 piece run) from a cold
oracle cache, to reproduce the logged Farley bound sum(mu)/max(1,U).
Imports (does not modify) the F2 track modules.  Writes only to this folder.
Usage: reprice.py TAG CKPT EXTRA_OR_NONE BALL_OR_NONE NODE_BUDGET
Numerical (Clarabel), same oracle and B&B as the track (reproducibility check)."""
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np

F2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, F2)
from geom import Geometry  # noqa: E402
from oracle import RegionOracle3, CompositeOracle, hmat  # noqa: E402
import cg  # noqa: E402


def main():
    tag, ckpt, extra, ball, budget = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
    ball = None if ball == 'None' else float(ball)
    geo = Geometry()
    cuts = [hmat(c['H']) for c in json.load(open(os.path.join(F2, 'data', 'wcuts_exact_c1_float.json')))['cuts']]
    ex = [hmat(x) for x in json.load(open(extra))] if extra != 'None' else []
    center = np.eye(3) / 3
    reg = RegionOracle3(geo, cuts + ex, ball=ball, center=center)
    wits = []
    cand = [np.eye(3) / 3, hmat(json.load(open(os.path.join(F2, 'data', 'wcenter.json')))['center']),
            np.diag([0.3, 0.3, 0.4]).astype(complex)]
    for Gw in cand:
        inside = all(np.real(np.trace(H @ Gw)) / np.linalg.norm(H) >= -1e-9 for H in cuts + ex)
        if ball is not None:
            inside = inside and np.linalg.norm(3 * (Gw - center)) <= ball + 1e-12
        if inside:
            wits.append(Gw)
    ro = CompositeOracle(geo, reg, wits)
    d = json.load(open(ckpt))
    mu = np.zeros(geo.nw)
    for k, v in d['mu'].items():
        mu[int(k)] = v
    t0 = time.time()
    best, bestE, U, nodes, exact, good = cg.price_multi(geo, mu, ro, budget, keep=30)
    T = [w for w in range(geo.nw) if mu[w] > 1e-9 and (bestE & ~geo.elig[w]) == 0] if bestE is not None else []
    # region margin of the best set (distance between C(E) and R) and a witness state
    m, G = reg.margin(bestE, want_G=True) if bestE is not None else (None, None)
    res = {'tag': tag, 'ckpt': ckpt, 'logged_best_lb': d.get('best_lb'), 'logged_cap': d.get('best_cap'),
           'sum_mu': float(mu.sum()), 'witnesses': len(wits), 'price_best': float(best), 'price_upper': float(U),
           'exact': bool(exact), 'nodes': nodes, 'farley_lb_recomputed': float(mu.sum() / max(1.0, U)),
           'best_set_words_with_mu': T, 'best_set_mu_weight': float(sum(mu[w] for w in T)),
           'best_set_region_margin': m, 'best_set_witness_G_hvec': (list(map(float, np.concatenate([np.real(np.diag(G)), [G[0,1].real, G[0,1].imag, G[0,2].real, G[0,2].imag, G[1,2].real, G[1,2].imag]]))) if G is not None else None),
           'best_E_hex': hex(bestE) if bestE is not None else None,
           'oracle_stats': ro.stats, 'time': round(time.time() - t0, 1)}
    json.dump(res, open(os.path.join(OUT, 'reprice_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('best_set_words_with_mu',)}))


if __name__ == '__main__':
    main()
