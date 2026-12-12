#!/usr/bin/env python3
"""Full column generation (to convergence, no early stop) for one
configuration; saves the final columns, LP value and Farley bound history.
Usage: cg_full.py lib idx(comma) out.json [--conservative]"""
import json
import sys
import time
import warnings
warnings.filterwarnings('ignore')
from common import *   # noqa
from cgx import column_generation_x

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    out = sys.argv[3]
    cons = '--conservative' in sys.argv
    t = time.time()
    res, cols, cone, C = column_generation_x(alice_from(lib, idx), node_limit=2_000_000, time_limit=3000,
                                             max_iter=2000, verbose=True, init_conservative=cons)
    res.update({'lib': lib, 'idx': idx, 'init_conservative': cons, 'ncols': len(cols),
                'cols': [hex(c) for c in cols]})
    json.dump(res, open(out, 'w'))
    print('RESULT', lib, idx, 'LB %.6f' % res['lb'], 'LP %.6f' % res['lp_upper'], res['status'], '%.0fs' % (time.time() - t), flush=True)
