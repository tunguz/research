#!/usr/bin/env python3
"""C8 verification: is the converged column-generation LP value a TRUE
fractional POVM cover (upper bound as well as lower bound)?
The restricted master of cgx.column_generation_x is seeded with singleton
columns, which are fake if the word is 'dead' (no POVM excludes it).  For each
configuration: test every Alice word w for POVM-excludability (I in the cone of
generators eligible for w; povm_check.Cone, Clarabel, numerical) and re-solve
the LP over the saved final columns, reporting whether any column used with
positive weight is a singleton of a dead word.
Usage: attain_check.py lib idx(comma) cols.json [lib idx cols.json ...]"""
import json
import os
import sys
import time
import warnings
warnings.filterwarnings('ignore')
import numpy as np
SURV = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)
from common import *   # noqa
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

if __name__ == '__main__':
    args = sys.argv[1:]
    res_all = []
    for k in range(0, len(args), 3):
        lib, idxs, colf = args[k], args[k + 1], args[k + 2]
        idx = [int(t) for t in idxs.split(',')]
        t = time.time()
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        cone = PC.Cone(C, None)
        elig = []
        for w in range(nb):
            e = 0
            for g, m in enumerate(cone.masks):
                if (m >> w) & 1:
                    e |= 1 << g
            elig.append(e)
        dead = [w for w in range(nb) if not cone.feasible(elig[w])]
        d = json.load(open(colf))
        cols = [int(c, 16) for c in d['cols']]
        A = lil_matrix((nb, len(cols)))
        for j, m in enumerate(cols):
            for b in bits(m):
                A[b, j] = 1
        lp = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(nb), bounds=(0, None), method='highs')
        used = [j for j in range(len(cols)) if lp.x[j] > 1e-9]
        sing = [j for j in range(len(cols)) if bin(cols[j]).count('1') == 1]
        used_sing = [j for j in used if j in sing]
        used_dead_sing = [j for j in used_sing if bits(cols[j])[0] in dead]
        cols_with_dead = [j for j in range(len(cols)) if any((cols[j] >> w) & 1 for w in dead)]
        rec = {'lib': lib, 'idx': idx, 'cols_file': colf, 'nwords': nb, 'n_dead_words': len(dead), 'dead_words': dead[:50],
               'lp_value_final_cols': lp.fun, 'reported_lp_upper': d.get('lp_upper'), 'reported_lb': d.get('lb'),
               'reported_status': d.get('status'), 'ncols': len(cols), 'n_used': len(used),
               'n_singleton_cols': len(sing), 'n_used_singletons': len(used_sing),
               'n_used_dead_singletons': len(used_dead_sing), 'n_cols_containing_dead_words': len(cols_with_dead),
               'used_singleton_weight': float(sum(lp.x[j] for j in used_sing)), 'time': time.time() - t}
        res_all.append(rec)
        print(json.dumps(rec), flush=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'attain_check_%d.json' % int(time.time()))
    json.dump(res_all, open(out, 'w'), indent=1)
    print('wrote', out)
