#!/usr/bin/env python3
"""C5 stress test, step 4: probe the configurations the track did NOT test.
For real2 and gauss2 the track extended only the near-misses with the
smallest 5-basis POVM bounds (38 of 1542 real2, 6 of 475 gauss2).  Here a
seeded sample of canonical sixth-basis extensions of the OTHER near-misses
(not in the tested canonical lists) is run through the track's own
subset-first bound (survivors/fast_lb.job, threshold 7, original cone).
Output JSONL; a bound <= 7 would mark a configuration the claim's family
excludes but that is not ruled out."""
import itertools
import json
import os
import random
import sys
import time
import warnings
from multiprocessing import get_context

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, origin = arg
    import fast_lb
    r = fast_lb.job((lib, tuple(idx), (150, 250, 400), 7.0, 300))
    r['origin'] = origin
    return r


def build(lib, n_next, n_rand, seed=7):
    import common  # noqa
    import library_sweep as LS
    import orbit_sweep as OS
    LS.init(lib)
    perms = OS.group_perms(LS.RAYS, LS.BASES, OS.ROOTS[lib])

    def canon(c):
        img = np.sort(perms[:, list(c)], axis=1)
        return min(tuple(int(x) for x in row) for row in img)
    tested = set(tuple(c) for c in json.load(open(SURV + '/results/ext6_%s_list.json' % lib))['canonical'])
    parents = set(tuple(p) for p in json.load(open(SURV + '/results/parents_%s.json' % lib)))
    near = [tuple(i) for i, lp, k in json.load(open(os.path.dirname(OS.__file__) + '/results/orbits_%s.json' % lib))['near']]
    # 5-basis POVM bounds of the near-misses (search/results/povm_cg_part*.jsonl)
    val = {}
    for fn in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for l in open(os.path.dirname(OS.__file__) + '/results/' + fn):
            r = json.loads(l)
            if r[0] == lib and r[2] is not None:
                val[tuple(r[1])] = r[2]
    others = [p for p in near if p not in parents]
    others.sort(key=lambda p: val.get(p, 1e9))
    ext_of = {}
    for p in others:
        for b in range(len(LS.BASES)):
            if b not in p:
                c = canon(tuple(sorted(p + (b,))))
                if c not in tested and c not in ext_of:
                    ext_of[c] = p
    rng = random.Random(seed)
    nxt = []
    for p in others[:6]:                      # next-best parents by 5-basis POVM bound
        cs = [c for c, q in ext_of.items() if q == p]
        rng.shuffle(cs)
        nxt += [(lib, list(c), 'next-parent %s (5-basis POVM %.3g)' % (list(p), val.get(p, -1))) for c in cs[:max(1, n_next // 6)]]
    chosen = {tuple(b) for a, b, _ in nxt}
    pool = [c for c in ext_of if tuple(c) not in chosen]
    rnd = [(lib, list(c), 'random untested (parent %s)' % list(ext_of[c])) for c in rng.sample(sorted(pool), n_rand)]
    return nxt + rnd, len(ext_of)


if __name__ == '__main__':
    import numpy as np
    globals()['np'] = np
    jobs = []
    info = {}
    for lib, nn, nr in (('real2', 6, 6), ('gauss2', 3, 4)):
        J, nunt = build(lib, nn, nr)
        info[lib] = nunt
        jobs += J
    # interleave libraries / origins so that partial results cover every kind
    from itertools import zip_longest
    r2 = [j for j in jobs if j[0] == 'real2']
    g2 = [j for j in jobs if j[0] == 'gauss2']
    jobs = [j for pair in zip_longest(r2, g2) for j in pair if j is not None]
    print('untested canonical extensions of non-selected near-misses:', info, 'sample', len(jobs), flush=True)
    out = os.path.join(HERE, 'scope_sample.jsonl')
    t0 = time.time()
    ctx = get_context('spawn')
    with open(out, 'a') as f, ctx.Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 1, maxtasksperchild=2) as P:
        for r in P.imap_unordered(job, jobs):
            f.write(json.dumps(r) + '\n'); f.flush()
            print('%.0fs' % (time.time() - t0), r['lib'], r['idx'], 'LB', r.get('lb'), r.get('method'),
                  r.get('subset_tries'), r['origin'], (r.get('err') or '')[:200], flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)
