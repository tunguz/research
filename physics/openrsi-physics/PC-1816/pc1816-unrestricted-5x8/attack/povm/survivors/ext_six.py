#!/usr/bin/env python3
"""Step 1 (second part): extensions of the near-miss 5-basis configurations
of a ray library (search/results/orbits_<lib>.json, 'near' list = fractional
projective cover <= 12.5) by a sixth basis of the same library.  Extensions
are canonicalized under the library's symmetry group (lexicographically
smallest sorted image) and deduplicated; each canonical 6-configuration is
evaluated as in e57_six.py (conservative projective masks, LP, MILP minimum
cover, max coverage by 6 bases)."""
import argparse
import itertools
import json
import os
import time
import warnings
from multiprocessing import Pool

import numpy as np

warnings.filterwarnings('ignore')
from common import *   # noqa

LIB = None


def init(lib):
    global LIB
    LIB = lib
    LS.init(lib)


def canonical(c, perms):
    img = np.sort(perms[:, list(c)], axis=1)
    # lexicographic minimum row
    best = None
    for row in img:
        t = tuple(int(x) for x in row)
        if best is None or t < best:
            best = t
    return best


def canonical_many(combos, perms):
    C = np.array(combos, dtype=np.int16)
    img = np.sort(perms[:, C], axis=2)          # (G, n, k)
    out = []
    for j in range(C.shape[0]):
        rows = img[:, j, :]
        o = np.lexsort(rows.T[::-1])
        out.append(tuple(int(x) for x in rows[o[0]]))
    return out


def evaluate(idx):
    import warnings
    warnings.filterwarnings('ignore')
    t = time.time()
    C = Config(alice_from(LIB, idx))
    nb = len(C.words)
    try:
        ms, st = projective_masks(C, realizable=False)
        mm = maximal_masks(list(ms))
        lp = lp_cover_bound(mm, nb)
        rec = {'lib': LIB, 'idx': list(idx), 'nmax': len(mm), 'maxmask': max(popcount(m) for m in mm),
               'lp_cons': lp}
        if lp <= 9.5:
            k, sol = milp_min_cover(mm, nb, time_limit=60)
        else:
            k = None
        rec['min_cons'] = k
    except Exception as e:
        rec = {'lib': LIB, 'idx': list(idx), 'err': repr(e)}
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('--maxlp', type=float, default=12.5)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--out', default=None)
    ap.add_argument('--parents', default=None, help='JSON list of parent 5-subsets (overrides the near list)')
    args = ap.parse_args()
    out = args.out or os.path.join(HERE, 'results', 'ext6_%s.jsonl' % args.lib)
    init(args.lib)
    perms = OS.group_perms(LS.RAYS, LS.BASES, OS.ROOTS[args.lib])
    near = json.load(open(os.path.join(SEARCH, 'results', 'orbits_%s.json' % args.lib)))['near']
    near = [tuple(i) for i, lp, k in near if lp <= args.maxlp]
    if args.parents:
        near = [tuple(i) for i in json.load(open(args.parents))]
    t = time.time()
    exts = set()
    combos = []
    for A in near:
        for b in range(len(LS.BASES)):
            if b not in A:
                combos.append(tuple(sorted(A + (b,))))
    combos = sorted(set(combos))
    for i in range(0, len(combos), 2000):
        exts.update(canonical_many(combos[i:i + 2000], perms))
    exts = sorted(exts)
    print(args.lib, 'group', len(perms), 'near-misses', len(near), 'extensions', len(combos),
          'canonical', len(exts), '%.0fs' % (time.time() - t), flush=True)
    json.dump({'lib': args.lib, 'near': [list(a) for a in near], 'n_ext': len(combos),
               'canonical': [list(e) for e in exts]}, open(out.replace('.jsonl', '_list.json'), 'w'))
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [e for e in exts if e not in done]
    print('todo', len(todo), flush=True)
    with open(out, 'a') as f, Pool(args.procs, initializer=init, initargs=(args.lib,)) as P:
        for n, rec in enumerate(P.imap_unordered(evaluate, todo, chunksize=4)):
            f.write(json.dumps(rec) + '\n')
            if n % 500 == 0:
                f.flush()
                print(n, '%.0fs' % (time.time() - t), rec.get('idx'), rec.get('lp_cons'), rec.get('min_cons'), flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
