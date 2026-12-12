#!/usr/bin/env python3
"""Step 5: solver cross-check with SCS through CVXPY (complex Hermitian PSD variables,
3x3 P_x with P_x a_x = 0) of the shift measure nu_w(G) at the special points (word orbit
representatives of each point's stabiliser) and at 1.002x along the ray from I/3."""
import json, os, sys, time
import numpy as np
import cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *

perms = np.load(os.path.join(HERE, 'word_perms.npy'))
syms = enumerate_symmetries(6)


def nu_scs(word, G):
    rs = word_rays(word)
    E = E_of(word)
    t = cp.Variable()
    Ps = [cp.Variable((3, 3), hermitian=True) for _ in rs]
    cons = [P >> 0 for P in Ps] + [P @ RAYS[r] == 0 for P, r in zip(Ps, rs)]
    cons.append(sum(Ps) == G + t * E)
    pr = cp.Problem(cp.Minimize(t), cons)
    try:
        pr.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
        return float(t.value), pr.status
    except Exception as ex:
        try:
            pr.solve(solver=cp.SCS, eps=1e-8, max_iters=200000, acceleration_lookback=0)
            return float(t.value), pr.status + '_retry'
        except Exception as ex2:
            return float('nan'), 'failed'


I3 = np.eye(3, dtype=complex) / 3
z0 = -(np.sqrt(21) - 3) / 20
z8 = (2 * np.sqrt(3) - 3) / 10
pts = {'I3': I3, 'd334': np.diag([.3, .3, .4]).astype(complex),
       'X0': np.array([[.3, z0, 0], [z0, .3, 0], [0, 0, .4]], complex),
       'X8': np.array([[.3, z8, 0], [z8, .3, 0], [0, 0, .4]], complex),
       'X10': (np.diag([4, 3, 4]) / 11).astype(complex)}
out = {}
t0 = time.time()
for nm, X in pts.items():
    idx = [k for k, s in enumerate(syms) if np.linalg.norm(act_G(s, X) - X) < 1e-9]
    reps, sizes = orbit_reps([perms[i] for i in idx])
    vals = [(nu_scs(WORDS[w], X), w) for w in reps]
    mx = float(np.nanmax([v[0][0] for v in vals]))
    nfail = sum(1 for v in vals if v[0][1] == 'failed')
    rec = {'n_reps': len(reps), 'max_nu_scs': mx, 'n_failed': nfail, 'statuses': sorted(set(v[0][1] for v in vals))}
    if nm != 'I3':
        Xo = I3 + 1.002 * (X - I3)
        vo = [(nu_scs(WORDS[w], Xo)[0], w, sz) for w, sz in zip(reps, sizes)]
        rec['max_nu_scs_at_1.002x'] = float(np.nanmax([v[0] for v in vo]))
        rec['n_words_nu_gt_1e-6_at_1.002x'] = int(sum(sz for v, w, sz in vo if v > 1e-6))
    out[nm] = rec
    print(nm, rec, '%.0fs' % (time.time() - t0), flush=True)
json.dump(out, open(os.path.join(HERE, 'step5_scs.json'), 'w'), indent=1)
