#!/usr/bin/env python3
"""C8 verification wrapper: rerun track C2's column_generation_x (cgx.py,
imported unmodified) for one configuration, with or without the conservative
seed, a configurable time limit, and full per-iteration history saved.
Usage: run_cg.py lib idx(comma) out.json [--conservative] [--tlim SECONDS]"""
import json
import os
import sys
import time
import warnings
warnings.filterwarnings('ignore')
SURV = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)
from common import *   # noqa
import cgx

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    out = sys.argv[3]
    cons = '--conservative' in sys.argv
    tlim = float(sys.argv[sys.argv.index('--tlim') + 1]) if '--tlim' in sys.argv else 3000
    t = time.time()
    res, cols, cone, C = cgx.column_generation_x(alice_from(lib, idx), node_limit=2_000_000, time_limit=tlim,
                                                 max_iter=2000, verbose=True, init_conservative=cons)
    res.update({'lib': lib, 'idx': idx, 'init_conservative': cons, 'ncols': len(cols), 'nwords': len(C.words),
                'cols': [hex(c) for c in cols]})
    json.dump(res, open(out, 'w'))
    print('RESULT', lib, idx, 'cons' if cons else 'plain', 'LB %.6f' % res['lb'], 'LP %.6f' % res['lp_upper'],
          res['status'], 'iters', res['iters'], '%.0fs' % (time.time() - t), flush=True)
