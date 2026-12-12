#!/usr/bin/env python3
"""Step 4: the track's 250 sampled support maximisers (w_map.jsonl, read as input data
only): recompute eigenvalues, Schmidt conditions s1 < s2+s3 and s1 <= 26 s3, and
re-test membership in W with the independent oracle (all 2187 words, nu_w <= tol).
Also: for each record, recompute the support value <D,G> and compare with an
independent support evaluation along the ray from I/3 through the maximiser
(boundary multiplier T; T ~ 1 means the maximiser is on bd W)."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *

src = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape', 'w_map.jsonl')
recs = [json.loads(l) for l in open(src)]
I3 = np.eye(3, dtype=complex) / 3
out = []
t0 = time.time()
for r in recs:
    G = np.array([[complex(*zz) for zz in row] for row in r['G']])
    G = (G + G.conj().T) / 2
    ev = np.linalg.eigvalsh(G)
    s = np.sqrt(np.clip(ev[::-1], 0, None))
    mx = -np.inf; wmx = None
    for wi in range(NW):
        v, st, _ = nu(WORDS[wi], G)
        if v > mx:
            mx, wmx = v, wi
    # boundary multiplier along the ray from I/3
    D = G - I3
    T = min(ray_exit(WORDS[wi], I3, D)[0] for wi in range(NW))
    out.append({'idx': r['idx'], 'kind': r['kind'], 'trace': float(np.trace(G).real), 'eig': ev.tolist(),
                'cond_i_margin': float(s[1] + s[2] - s[0]), 'cond_ii_ratio_s1_over_s3': float(s[0] / s[2]),
                'max_nu': mx, 'argmax_word': WORDS[wmx], 'T_boundary_multiplier': T,
                'track_verified': r['verified'], 'G33': float(G[2, 2].real)})
    if len(out) % 25 == 0:
        print(len(out), 'done %.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open(os.path.join(HERE, 'step4_samples.json'), 'w'))
ev = np.array([o['eig'] for o in out])
summ = {'n': len(out), 'eig_min': float(ev[:, 0].min()), 'eig_max': float(ev[:, 2].max()),
        'max_nu_over_samples': float(max(o['max_nu'] for o in out)),
        'n_nu_gt_1e-7': sum(1 for o in out if o['max_nu'] > 1e-7),
        'n_nu_gt_1e-8': sum(1 for o in out if o['max_nu'] > 1e-8),
        'T_min': float(min(o['T_boundary_multiplier'] for o in out)), 'T_max': float(max(o['T_boundary_multiplier'] for o in out)),
        'cond_i_min_margin': float(min(o['cond_i_margin'] for o in out)),
        'cond_ii_max_ratio': float(max(o['cond_ii_ratio_s1_over_s3'] for o in out)),
        'G33_min': float(min(o['G33'] for o in out)), 'G33_max': float(max(o['G33'] for o in out)),
        'trace_range': [float(min(o['trace'] for o in out)), float(max(o['trace'] for o in out))]}
json.dump({'summary': summ, 'records': out}, open(os.path.join(HERE, 'step4_samples.json'), 'w'), indent=1)
print(json.dumps(summ, indent=1))
