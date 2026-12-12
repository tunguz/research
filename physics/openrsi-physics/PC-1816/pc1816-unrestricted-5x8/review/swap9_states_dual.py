#!/usr/bin/env python3
"""Nine-basis configuration at non-maximally entangled diagonal states: does the G = I argument carry over?
mu = the optimal dual at G = I (11 words, total weight 4; swap9_at_I.py).  At each state G (all coordinate orders of
the points below, since mu is not permutation-symmetric) report the largest mu-weight one POVM resolving G can
exclude, the number of tight sets, and the number of splits of the support into four tight sets.
  largest weight <= 1 and no split  =>  no 4-setting cover at that G;
  largest weight  > 1               =>  mu is not a valid dual there and says nothing: see swap9_states_cg.py.
Usage: swap9_states_dual.py [PROCS]        Output: results/swap9_states_dual.jsonl.   NUMERICAL, point samples."""
import common
import itertools
import json
import multiprocessing as mp
import os
import sys

PTS = [(1 / 3, 1 / 3, 1 / 3), (0.333, 0.333, 0.334), (0.33, 0.33, 0.34), (0.33, 0.335, 0.335), (0.325, 0.325, 0.35),
       (0.32, 0.34, 0.34), (0.32, 0.32, 0.36), (0.31, 0.345, 0.345), (0.30, 0.30, 0.40), (0.30, 0.32, 0.38),
       (0.30, 0.34, 0.36), (0.28, 0.36, 0.36), (0.28, 0.34, 0.38), (0.28, 0.32, 0.40), (0.28, 0.30, 0.42),
       (0.26, 0.36, 0.38), (0.26, 0.34, 0.40), (0.26, 0.32, 0.42), (0.24, 0.38, 0.38), (0.24, 0.36, 0.40),
       (0.24, 0.34, 0.42), (0.22, 0.38, 0.40), (0.22, 0.36, 0.42), (0.20, 0.40, 0.40), (0.18, 0.41, 0.41),
       (0.29, 0.29, 0.42)]


def job(g):
    import numpy as np
    import core
    import povm_check
    import slack
    from cover import maximal_masks
    from evaluator import Config
    C = Config(core.alice_from('e57', common.NINE))
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    _tstar, mu = povm_check.lp_dual(cols, nb)
    supp = slack.dual_support(mu)
    cone = povm_check.Cone(C, 3 * np.diag(g).astype(complex))
    tight, top = slack.tight_sets(cone, mu, supp)
    return {'g': [round(float(x), 4) for x in g], 'max_weight': round(top, 6), 'tight_sets': len(tight),
            'splits_into_4': len(slack.splits(supp, tight, 4))}


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    allp = sorted({p2 for p in PTS for p2 in itertools.permutations(p)})
    res = []
    with open(os.path.join(common.RES, 'swap9_states_dual.jsonl'), 'w') as out, mp.Pool(procs) as pool:
        for r in pool.imap(job, allp):
            res.append(r)
            out.write(json.dumps(r) + '\n')
    ok = [r for r in res if r['max_weight'] <= 1 + 1e-6]
    print('states tested (with coordinate orders): %d' % len(res))
    print('  dual still valid (largest weight <= 1): %d, of which with a split into four tight sets: %d'
          % (len(ok), sum(1 for r in ok if r['splits_into_4'])))
    print('  dual not valid there: %d' % (len(res) - len(ok)))
    for r in res:
        if r['max_weight'] > 1 + 1e-6:
            print('    ', r)
