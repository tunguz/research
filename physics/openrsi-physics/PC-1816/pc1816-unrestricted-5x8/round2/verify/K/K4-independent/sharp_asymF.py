#!/usr/bin/env python3
"""Extra (exact construction + numerical evaluation): the asymF one-input bound (s1-s2+s3)/s1 is attained
at s1 > s2 whenever s2^2 <= s3 (s1+s3): two top-block outcomes h=+z (p=s1, q1) and h=-z (p=s2, q2) with
q2 = s2^2/(s1+s3) (outcome 2 never good), q1 = s3 - q2; bad set = south cap of measure exactly the bound.
Also re-checks with scipy.quad the near-1 asymF frame found by part B at (1, 0.5, 0.45)."""
import os, json, glob
import numpy as np
from scipy.integrate import quad
import k4lib as L
HERE = os.path.dirname(os.path.abspath(__file__))


def quad_ratio(V, rule, s):
    K, a = L.caps(V, rule, s)
    hemi = L.is_hemi(rule); zlo = 0.0 if hemi else -1.0
    bps = L.breakpoints(K, a, zlo)
    f = lambda z: float(L._bad_len(np.array([z]), K, a)[0])
    A = sum(quad(f, za, zb, limit=400, epsabs=1e-14, epsrel=1e-13)[0] for za, zb in zip(bps[:-1], bps[1:]) if zb - za > 1e-15)
    return A / (2 * np.pi if hemi else 4 * np.pi) / L.bound(rule, s)


out = []
for s in ([1.0, 0.5, 0.45], [1.0, 0.7, 0.45], [1.0, 0.6, 0.3], [1.0, 0.8, 0.6]):
    s = np.array(s)
    q2 = s[1] ** 2 / (s[0] + s[2]); q1 = s[2] - q2
    Vrel = np.array([[np.sqrt(s[0]), 0, np.sqrt(q1)], [0, np.sqrt(s[1]), np.sqrt(q2)]], dtype=complex)
    V = L.doubled(Vrel)
    rec = dict(s=list(s), inside_condition_i=bool(s[0] < s[1] + s[2]), q2_ok=bool(q2 <= s[2]), resolves=bool(L.resolves(V, s)))
    for r in L.RULES:
        rec[r] = quad_ratio(V, r, s)
    out.append(rec); print(rec)
# near-1 frame from part B
best = None
for p in glob.glob(os.path.join(HERE, 'partB_*.json')):
    for r in json.load(open(p))['runs']:
        if r['rule'] == 'asymF' and r['s'] == [1.0, 0.5, 0.45] and (best is None or r['ratio_nG96'] > best['ratio_nG96']):
            best = r
V = L.relaxed_from_params(np.array(best['x']), best['K'], np.array(best['s']))
bq = quad_ratio(V, 'asymF', np.array(best['s']))
print('part B best asymF at (1,0.5,0.45): nG96', best['ratio_nG96'], 'quad', bq)
json.dump(dict(label='exact construction (closed form) + numerical evaluation', frames=out,
               partB_best_asymF_105045=dict(nG96=best['ratio_nG96'], quad=bq, K=best['K'])),
          open(os.path.join(HERE, 'sharp_asymF.json'), 'w'), indent=1, default=float)
