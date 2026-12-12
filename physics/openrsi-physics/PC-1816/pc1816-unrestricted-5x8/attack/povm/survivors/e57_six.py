#!/usr/bin/env python3
"""Step 1-2 for the E57 library: all 6-subsets of the 22 orthonormal bases,
reduced to orbits of the 432-element symmetry group of the library
(monomial unitaries with sixth-root phases, and complex conjugation; these
preserve orthogonality and G = I, so the minimum number of Bob settings --
projective or arbitrary POVMs -- is constant on orbits).

For each orbit representative:
  * exact exclusion masks of continuously oriented projective Bob bases
    (evaluator.Config.candidate_masks; free masks first conservative),
  * fractional projective cover (LP) and exact minimum projective cover (MILP),
    with free masks re-checked for realizability if they matter,
  * maximum coverage by 6 projective bases (MILP) and survivor count.
Writes one JSON line per representative.
"""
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


def reps6(nb, perms, k):
    return OS.representatives_fast(nb, perms, k=k)


def evaluate(idx):
    warnings.filterwarnings('ignore')
    t = time.time()
    C = Config(alice_from('e57', idx))
    nb = len(C.words)
    ms, st = projective_masks(C, realizable=False)
    mm = maximal_masks(list(ms))
    lp = lp_cover_bound(mm, nb)
    rec = {'idx': list(idx), 'nmasks': len(ms), 'nmax': len(mm), 'free': st,
           'maxmask': max(popcount(m) for m in mm), 'lp_cons': lp}
    k, sol = milp_min_cover(mm, nb, time_limit=120)
    rec['min_cons'] = k
    uses_free = sol is not None and any(ms[m][0] == 'v' for m in sol)
    rec['uses_free'] = uses_free
    if k is not None and k <= 9 and uses_free:
        msr, str_ = projective_masks(C, realizable=True)
        mmr = maximal_masks(list(msr))
        rec['lp_real'] = lp_cover_bound(mmr, nb)
        kr, solr = milp_min_cover(mmr, nb, time_limit=120)
        rec['min_real'] = kr
        rec['free_real'] = str_
    else:
        rec['lp_real'] = lp if not uses_free else None
        rec['min_real'] = k if not uses_free else None
    cov6, ch = max_coverage(mm, nb, 6, time_limit=60)
    rec['maxcov6_cons'] = cov6
    rec['surv6_cons'] = None if cov6 is None else nb - cov6
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=10)
    ap.add_argument('--k', type=int, default=6)
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'e57_six.jsonl'))
    args = ap.parse_args()
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6)
    t = time.time()
    reps = reps6(len(LS.BASES), perms, args.k)
    ncomb = sum(1 for _ in itertools.combinations(range(len(LS.BASES)), args.k))
    print('bases', len(LS.BASES), 'group', len(perms), '%d-subsets' % args.k, ncomb,
          'orbit reps', len(reps), '%.0fs' % (time.time() - t), flush=True)
    json.dump({'group': len(perms), 'k': args.k, 'subsets': ncomb, 'reps': [list(r) for r in reps]},
              open(args.out.replace('.jsonl', '_reps.json'), 'w'))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [r for r in reps if tuple(r) not in done]
    print('todo', len(todo), flush=True)
    with open(args.out, 'a') as f, Pool(args.procs) as P:
        for n, rec in enumerate(P.imap_unordered(evaluate, todo, chunksize=2)):
            f.write(json.dumps(rec) + '\n'); f.flush()
            if n % 25 == 0:
                print(n, '%.0fs' % (time.time() - t), rec['idx'], rec['lp_cons'], rec['min_cons'],
                      rec['surv6_cons'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
