#!/usr/bin/env python3
"""C8 verification: recompute the conservative projective LP (all free triples,
as in e57_six.py / ext_six.py) and the realizable projective LP (free triples
kept only if evaluator.free_basis finds a basis numerically) for the
configurations cited in claim C8.  Imports track C2 / search code unmodified."""
import json
import os
import sys
import time
import warnings
warnings.filterwarnings('ignore')
SURV = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)
from common import *   # noqa

CFGS = [('e57', [1, 4, 11, 12, 16, 17]),
        ('real2', [0, 2, 8, 10, 15, 17]), ('real2', [0, 1, 8, 10, 15, 17]), ('real2', [0, 2, 8, 11, 18, 20]),
        ('real2', [0, 8, 10, 15, 17, 18]), ('real2', [0, 1, 8, 11, 18, 20]),
        ('real2', [1, 5, 14, 16, 20, 21]), ('real2', [1, 2, 5, 8, 10, 22]), ('real2', [0, 8, 22, 23, 24, 25])]

if __name__ == '__main__':
    out = []
    for lib, idx in CFGS:
        t = time.time()
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        ms, st = projective_masks(C, realizable=False)
        mm = maximal_masks(list(ms))
        lpc = lp_cover_bound(mm, nb)
        msr, str_ = projective_masks(C, realizable=True)
        mmr = maximal_masks(list(msr))
        lpr = lp_cover_bound(mmr, nb)
        nonfree = maximal_masks([m for m, (k, v) in ms.items() if k != 'v'])
        lpn = lp_cover_bound(nonfree, nb)
        rec = {'lib': lib, 'idx': idx, 'nwords': nb, 'lp_conservative': lpc, 'free_stats_cons': st,
               'lp_realizable': lpr, 'free_stats_real': str_, 'lp_nonfree_only': lpn, 'time': time.time() - t}
        out.append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'lp_check.json'), 'w'), indent=1)
