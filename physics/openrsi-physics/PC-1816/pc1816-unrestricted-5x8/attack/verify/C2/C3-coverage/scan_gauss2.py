#!/usr/bin/env python3
"""Time-capped random-order scan of gauss2 orbit reps: conservative projective
LP for every scanned orbit (prefiltered or not), to (a) check the archived
near-miss list against 'LP <= 12.5', (b) locate orbits with LP in
(12.5, 12.5005] that the strict float test left out of the list.
Numerical (HiGHS).  Checkpointed JSONL."""
import json
import os
import random
import sys
from multiprocessing import Pool

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def init(lib):
    import warnings
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    LS.init(lib)


def job(idx):
    import library_sweep as LS
    from evaluator import Config
    from cover import popcount, lp_cover_bound
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    nw = len(C.words)
    return {'idx': list(idx), 'big': big, 'prefiltered': 8 * big < nw, 'lp': lp_cover_bound(list(ms), nw)}


def main():
    lib = 'gauss2'
    reps = json.load(open(os.path.join(ROOT, 'search/results/reps_%s.json' % lib)))
    rng = random.Random(99)
    rng.shuffle(reps)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'scan_gauss2.jsonl')
    with open(out, 'w') as f, Pool(2, initializer=init, initargs=(lib,)) as P:
        for r in P.imap_unordered(job, [tuple(s) for s in reps], chunksize=16):
            f.write(json.dumps(r) + '\n')


if __name__ == '__main__':
    main()
