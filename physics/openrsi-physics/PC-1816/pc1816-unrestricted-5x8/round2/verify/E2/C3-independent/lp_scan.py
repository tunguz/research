#!/usr/bin/env python3
"""Independent full rescan of the gauss2 orbit representatives with the exact
mask generator of lp_indep.py (own code) and HiGHS dual simplex; LP computed
for EVERY orbit (also the ones the repo's prefilter 8*big < #words skips).
Usage: python lp_scan.py SHARD NSHARDS   (one process per shard, no pool).
Order: priority orbits first (the six, the archived near list, every orbit
whose recorded LP is <= 13.5, None or inf), then all others in a fixed random
order.  Checkpointed JSONL (append; resumes)."""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import warnings
warnings.filterwarnings('ignore')
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lp_indep as L

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def order():
    reps = [tuple(r) for r in json.load(open(os.path.join(ROOT, 'search/results/reps_gauss2.json')))]
    rec = {}
    for fn in (os.path.join(ROOT, 'round2/e57/seven/results/gauss2_scan.jsonl'),
               os.path.join(ROOT, 'attack/verify/C2/C3-coverage/scan_gauss2.jsonl')):
        for l in open(fn):
            r = json.loads(l)
            rec[tuple(r['idx'])] = r['lp']
    near = {tuple(x[0]) for x in json.load(open(os.path.join(ROOT, 'search/results/orbits_gauss2.json')))['near']}
    pri = [r for r in reps if r in near or rec.get(r) is None or rec[r] == float('inf') or rec[r] <= 13.5]
    ps = set(pri)
    rest = [r for r in reps if r not in ps]
    random.Random(7).shuffle(rest)
    return pri + rest, len(pri)


def lp_val(ms, nw):
    n = len(ms)
    A = np.zeros((nw, n))
    for j, mk in enumerate(ms):
        b = np.frombuffer(mk.to_bytes((nw + 7) // 8, 'little'), dtype=np.uint8)
        A[:, j] = np.unpackbits(b, bitorder='little')[:nw]
    if (A.sum(axis=1) == 0).any():
        return float('inf')
    res = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs-ds')
    return float(res.fun) if res.status == 0 else ('status%d' % res.status)


def main():
    k, K = int(sys.argv[1]), int(sys.argv[2])
    allr, npri = order()
    mine = allr[k::K]
    out = os.path.join(HERE, 'lp_scan_%d.jsonl' % k)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(tuple(json.loads(l)['idx']))
    t = time.time()
    with open(out, 'a') as f:
        for n, idx in enumerate(mine):
            if idx in done:
                continue
            masks, nw, big, nS = L.masks_of(idx)
            ms = L.maximal(list(masks))
            f.write(json.dumps({'idx': list(idx), 'big': big, 'pre': 8 * big < nw, 'lp': lp_val(ms, nw)}) + '\n')
            if n % 500 == 0:
                f.flush()
                print(k, n, len(mine), '%.0fs' % (time.time() - t), flush=True)
    print('done', k, '%.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
