#!/usr/bin/env python3
"""Is the fractional POVM cover a continuous function of Alice's bases?
Rotate Cabello's five bases by exp(i*eps*H) (H random Hermitian) and re-evaluate at G = I: W, the number of words
no POVM can exclude, and column generation with Farley lower bounds.
Usage: perturb_cabello.py EPS SEED [BASIS] [MAX_ITER]     BASIS = 0..4 rotates only that basis (default: all five)
NUMERICAL."""
import common
import sys
import time

import numpy as np
import scipy.linalg as sl
import core
import povm_check
import slack
from evaluator import Config

eps, seed = float(sys.argv[1]), int(sys.argv[2])
which = sys.argv[3] if len(sys.argv) > 3 else 'all'
max_iter = int(sys.argv[4]) if len(sys.argv) > 4 else 45
rng = np.random.default_rng(seed)
alice = []
for x, b in enumerate(core.alice_from('e57', common.CABELLO5)):
    M = np.array(b, dtype=complex).T
    M = M / np.linalg.norm(M, axis=0)
    if eps > 0 and (which == 'all' or int(which) == x):
        Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        M = sl.expm(1j * eps * (Z + Z.conj().T) / 2) @ M
    alice.append([M[:, i] for i in range(3)])
geo = core.Geo(alice)
r = core.solve_W(geo, objective='lmin')
print('eps=%g seed=%d rotated=%s: W status %s, max lambda_min(G) %s' % (eps, seed, which, r['status'], r.get('t')), flush=True)
I3 = np.eye(3) / 3
bad = [wi for wi in range(geo.nw) if not core.word_test(geo, I3, wi)[0]]
print('  words that no Bob POVM excludes at G = I: %d of %d' % (len(bad), geo.nw), flush=True)
if not bad:
    t0 = time.time()
    C = Config(alice)
    res = slack.cg_farley(C, povm_check.Cone(C), max_iter=max_iter)
    print('  column generation: master LP %.4f after %d iterations, converged %s, Farley lower bound %.4f%s (%.0f s)'
          % (res['lp'], res['iters'], res['converged'], res['farley'], ', stopped: ' + res['error'] if 'error' in res else '', time.time() - t0))
