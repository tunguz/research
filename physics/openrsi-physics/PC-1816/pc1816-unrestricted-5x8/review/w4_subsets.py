#!/usr/bin/env python3
"""W of every k-basis sub-configuration of a ray library (default use: k = 4, the 4x10 and 4x11 shapes).

W = set of state marginals G at which every Alice word can be excluded by some Bob POVM.  W empty means no game at
any state with any number of Bob settings.  Uses track N's SOCP (maximize lambda_min(G) over W).
Usage: w4_subsets.py LIB K PROCS [LIMIT]      LIB in e57, real2, u12, gauss2
Output: results/w<K>_<LIB>.jsonl (one line per subset whose W is NOT reported empty) and a summary line on stdout.
NUMERICAL."""
import common
import itertools
import json
import multiprocessing as mp
import os
import sys
import time


def job(arg):
    lib, idx = arg
    import core
    geo = core.Geo(core.alice_from(lib, idx))
    r = core.solve_W(geo, objective='lmin')
    rec = {'lib': lib, 'idx': list(idx), 'status': r['status']}
    if r['status'] in core.SOLVED:
        rec['tmax'] = r['t']
    return rec


if __name__ == '__main__':
    lib, k, procs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else None
    import core
    rays, bases = core.library(lib)
    subs = list(itertools.combinations(range(len(bases)), k))
    if limit:
        subs = subs[:limit]
    t0 = time.time()
    cnt = {}
    with open(os.path.join(common.RES, 'w%d_%s.jsonl' % (k, lib)), 'w') as out, mp.Pool(procs) as pool:
        for rec in pool.imap_unordered(job, [(lib, s) for s in subs], chunksize=16):
            key = rec['status'] if 'tmax' not in rec else ('nonempty_I' if rec['tmax'] > 1 / 3 - 1e-6 else 'nonempty_noI')
            cnt[key] = cnt.get(key, 0) + 1
            if 'tmax' in rec or rec['status'] != 'PrimalInfeasible':
                out.write(json.dumps(rec) + '\n')
                out.flush()
    print(lib, 'bases', len(bases), 'subsets', len(subs), cnt, 'sec', round(time.time() - t0, 1))
