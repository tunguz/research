#!/usr/bin/env python3
"""Independent pricing of a stored track dual mu over a region.
Usage: check_mu.py TAG MU.json RADIUS|none CUTS.json|none [claimed_U]
Writes results/check_TAG.json.  Numerical."""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402

if __name__ == '__main__':
    tag, muf, rad, cutf = sys.argv[1:5]
    claimed = float(sys.argv[5]) if len(sys.argv) > 5 else None
    t0 = time.time()
    geo = indep.Geo()
    mu = indep.load_mu(muf, geo.nw)
    cuts = indep.load_cuts(cutf) if cutf != 'none' else None
    r = np.inf if rad == 'none' else float(rad)
    orc = indep.Rho(geo, cuts)
    best, bestE, T, nodes = indep.price(geo, mu, orc, r)
    out = {'tag': tag, 'mu_file': muf, 'radius': rad, 'cuts': (len(cuts) if cuts else 0), 'mu_sum': float(mu.sum()),
           'support': int((mu > 1e-12).sum()), 'max_weight': best, 'argmax_words': [int(w) for w in T],
           'farley_bound': float(mu.sum() / max(1.0, best)), 'claimed_U': claimed, 'nodes': nodes,
           'oracle_calls': orc.calls, 'solver_failures': len(orc.fail),
           'failure_status': sorted(set(orc.fail.values())), 'time': round(time.time() - t0, 1)}
    if bestE is not None:
        rr, st, G, x = orc.solve(bestE, want_G=True)
        ev = np.linalg.eigvalsh(G)
        out['argmax_witness'] = {'rho': rr, 'status': st, 'eig': [float(e) for e in ev],
                                 'dist': float(np.linalg.norm(3 * G - np.eye(3))),
                                 'min_cut': (float(min(np.real(np.trace(H @ G)) / np.linalg.norm(H) for H in cuts))
                                             if cuts else None),
                                 'closure_size': len(geo.closure(bestE))}
    # near-threshold sets: how close to r are the feasibility decisions?
    vals = np.array([v for v in orc.cache.values() if np.isfinite(v)])
    if np.isfinite(r) and len(vals):
        out['near_threshold_count_1e-4'] = int(np.sum(np.abs(vals - r) < 1e-4))
        out['near_threshold_count_1e-6'] = int(np.sum(np.abs(vals - r) < 1e-6))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'check_%s.json' % tag), 'w'), indent=1)
    print(json.dumps(out))
