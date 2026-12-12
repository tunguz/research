#!/usr/bin/env python3
"""K5 stress test: exact re-evaluation (z-slices) of the best searched frames per spectrum; writes
results/analysis.json.  Usage: analyse.py [top=6]"""
import glob
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import measure as M  # noqa: E402

top = int(sys.argv[1]) if len(sys.argv) > 1 else 6
recs = []
for f in sorted(glob.glob(os.path.join(HERE, 'results', 'search_*.jsonl'))):
    for line in open(f):
        recs.append(json.loads(line))
by = {}
for r in recs:
    by.setdefault(r['tag'], []).append(r)
out = {}
for tag, rs in by.items():
    rs.sort(key=lambda r: -r['grid200k'])
    s = np.array(rs[0]['s'])
    band, bound = M.band_value(s), M.pdF_bound(s)
    ex = []
    for r in rs[:top]:
        p, P, q = np.array(r['p']), np.array(r['P']), np.array(r['q'])
        # realisability check of the recorded data
        ok = abs(p.sum() - (s[0] + s[1])) < 1e-9 and np.allclose(P.sum(axis=0), [0, 0, s[0] - s[1]], atol=1e-9) \
            and abs(q.sum() - s[2]) < 1e-9
        e = M.exact_measure(p, P, q, s, Nz=20000, refine=200)
        h = P / p[:, None]
        sig = sorted([(round(float(pi), 4), [round(float(v), 3) for v in hi], round(float(qi / pi), 4))
                      for pi, hi, qi in zip(p, h, q) if pi > 1e-6], key=lambda z: -z[0])
        ex.append(dict(K=r['K'], kind=r['kind'], grid200k=r['grid200k'], exact=e, realisable=bool(ok),
                       exact_over_band=e / band, exact_over_bound=e / bound, outcomes_p_h_t=sig[:6]))
    best = max(ex, key=lambda d: d['exact'])
    out[tag] = dict(s=list(s), band=band, bound=bound, band_over_bound=band / bound, runs=len(rs),
                    best_exact=best['exact'], best_exact_over_band=best['exact_over_band'],
                    best_exact_over_bound=best['exact_over_bound'], best_K=best['K'], best_kind=best['kind'],
                    runs_by_K={str(K): sum(1 for r in rs if r['K'] == K) for K in sorted({r['K'] for r in rs})},
                    max_grid_by_K={str(K): max(r['grid200k'] for r in rs if r['K'] == K)
                                   for K in sorted({r['K'] for r in rs})},
                    top=ex)
    print('%-9s runs=%3d band=%.6f bound=%.6f best_exact=%.7f (K=%d %s) best/band=%.6f best/bound=%.4f' % (
        tag, len(rs), band, bound, best['exact'], best['K'], best['kind'], best['exact_over_band'],
        best['exact_over_bound']), flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'analysis.json'), 'w'), indent=1)
