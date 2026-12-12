#!/usr/bin/env python3
"""Do the gauss2 / u12 near-miss lists capture every orbit with conservative
projective LP <= 12.5?  search/library_sweep.evaluate skips the LP when
8*big < #words (big = largest non-free projective mask), so such orbits can
never enter the near-miss list.  Random sample of orbit reps (seeded); for
each prefiltered orbit compute the conservative projective LP exactly as
evaluate() would have.  Numerical (HiGHS).  Output JSONL (checkpointed)."""
import json
import os
import random
import sys
import time
from multiprocessing import Pool

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))


def init(lib):
    import warnings
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    LS.init(lib)


def job(arg):
    lib, idx = arg
    import library_sweep as LS
    from evaluator import Config
    from cover import popcount, lp_cover_bound
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    nw = len(C.words)
    pre = 8 * big < nw
    lp = lp_cover_bound(list(ms), nw) if pre else None
    return {'lib': lib, 'idx': list(idx), 'big': big, 'prefiltered': pre, 'lp': lp}


def main():
    n = {'u12': int(sys.argv[1]) if len(sys.argv) > 1 else 150, 'gauss2': int(sys.argv[2]) if len(sys.argv) > 2 else 300}
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sample_prefiltered.jsonl')
    f = open(out, 'a')
    for lib in ('u12', 'gauss2'):
        reps = json.load(open(os.path.join(ROOT, 'search/results/reps_%s.json' % lib)))
        near = {tuple(x[0]) for x in json.load(open(os.path.join(ROOT, 'search/results/orbits_%s.json' % lib)))['near']}
        rng = random.Random(2026)
        S = rng.sample(reps, n[lib])
        t = time.time()
        with Pool(2, initializer=init, initargs=(lib,)) as P:
            for r in P.imap_unordered(job, [(lib, tuple(s)) for s in S], chunksize=2):
                r['in_near_list'] = tuple(r['idx']) in near
                f.write(json.dumps(r) + '\n'); f.flush()
        print(lib, 'done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
