#!/usr/bin/env python3
"""A fixed projective party given by E57 basis indices, against arbitrary POVMs of the other party at G = I:
projective columns and their integer cover, then column generation over all POVMs with Farley bounds.
Usage: fixed_cg.py I,J,K,... [MAX_ITER]        e.g. eight of Cabello's nine:  fixed_cg.py 1,2,3,4,5,6,7,8
Only meaningful when every word is excludable at G = I (otherwise the true cover is infinite and the printed
values are lower bounds).   NUMERICAL."""
import common
import sys
import time

import core
import povm_check
import slack
from cover import cover_within, maximal_masks
from evaluator import Config

idx = [int(x) for x in sys.argv[1].split(',')]
max_iter = int(sys.argv[2]) if len(sys.argv) > 2 else 60
C = Config(core.alice_from('e57', idx))
nb = len(C.words)
pm = maximal_masks(list(C.candidate_masks(include_free=False)))
print('bases', idx, 'words', nb, 'target T = %d' % (44 // len(idx)))
print('projective maximal columns', len(pm), 'sizes', sorted({common.popcount(m) for m in pm}, reverse=True)[:8], flush=True)
for k in range(3, 13):
    if cover_within(pm, C.ALL, k) is not None:
        print('projective integer cover', k, flush=True)
        break
t0 = time.time()
res = slack.cg_farley(C, povm_check.Cone(C), max_iter=max_iter, node_limit=600000)
print('all POVMs: master LP %.4f after %d iterations, converged %s, Farley lower bound %.4f%s (%.0f s)'
      % (res['lp'], res['iters'], res['converged'], res['farley'], ', stopped: ' + res['error'] if 'error' in res else '', time.time() - t0))
