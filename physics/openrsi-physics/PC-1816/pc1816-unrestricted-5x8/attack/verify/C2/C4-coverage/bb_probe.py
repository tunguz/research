#!/usr/bin/env python3
"""Probe the 'at most X excludable' statistic where the track's branch and
bound was incomplete (node limit 200k).  Re-run the track's own B&B
(cgx.max_weight_feasible_partial, imported unmodified) with the lower bound
set to X + 0.5, i.e. search only for an excludable subset of size >= X + 1.
complete & not found  -> max excludable = X (modulo SDP numerics);
found                 -> the reported X was not the maximum.
Usage: bb_probe.py IDX(comma) PARTIAL_INDEX NODE_LIMIT"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from common import alice_from, Config, PC     # noqa: E402
from cgx import max_weight_feasible_partial   # noqa: E402


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    pi = int(sys.argv[2])
    nl = int(sys.argv[3])
    rec = None
    for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl')):
        r = json.loads(l)
        if r['idx'] == idx:
            rec = r
    p = rec['partial'][pi]
    S, X = p['S'], p['largest_excludable']
    C = Config(alice_from('e57', idx))
    cone = PC.Cone(C, None)
    mu = np.zeros(len(C.words))
    mu[S] = 1.0
    t = time.time()
    found, w, nodes, complete = max_weight_feasible_partial(C, mu, cone, X + 0.5, nl)
    out = {'idx': idx, 'partial_index': pi, 'survivors': len(S), 'reported_largest': X,
           'reported_bb_complete': p['bb_complete'], 'search_for_size_at_least': X + 1,
           'found': found is not None, 'best_weight': w, 'found_T': (found[0] if found else None),
           'nodes': nodes, 'complete': complete, 'sdps': len(cone.cache), 'time': time.time() - t}
    fn = os.path.join(HERE, 'bb_probe_%s_%d.json' % ('-'.join(map(str, idx)), pi))
    json.dump(out, open(fn, 'w'), indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
