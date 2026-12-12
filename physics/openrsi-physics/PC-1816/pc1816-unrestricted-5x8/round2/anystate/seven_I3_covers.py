#!/usr/bin/env python3
"""Bonus: fractional POVM cover at G = I for the E57 seven-basis orbits with
W = {I/3} (then the G = I verdict holds at every state; 7x6 needs cover <= 6).
Fast column generation (Clarabel cone tests, IPM duals, multi-column pricing).
NUMERICAL.  Usage: seven_I3_covers.py procs seconds  -> results/seven_I3_covers.jsonl"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def job(arg):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import numpy as np
    import core
    import fastcg as FG
    import povm_check as PC
    from cover import maximal_masks
    idx, secs = arg
    C = PC.Config(core.alice_from('e57', idx))
    nb = len(C.words)
    cone = FG.FastCone(C, G=np.eye(3))
    cols = maximal_masks([1 << i for i in range(nb)] + list(C.candidate_masks(include_free=False)))
    t0 = time.time()
    best_lb, complete, it = 0.0, False, 0
    val = None
    while time.time() - t0 < secs:
        val, mu = FG.lp_dual_ipm(cols, nb)
        coll = []
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, 10 ** 9, deadline=min(t0 + secs, time.time() + 60),
                                                         collect=coll)
        best_lb = max(best_lb, float(mu.sum() / max(1.0, U)))
        it += 1
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
            break
        if best_lb > 6 + 0.05 and it > 3:
            break
        if bestT is None or best <= 1 + 1e-7:
            continue
        new = [FG.closure(cone, nb, bestT[1])] + [FG.closure(cone, nb, E) for _, E in sorted(coll, key=lambda t: -t[0])[:30]]
        cols = maximal_masks(cols + new)
    return {'lib': 'e57', 'idx': idx, 'T': 6, 'farley_lb_at_I': best_lb, 'complete': complete, 'lp_restricted': val,
            'iters': it, 'time': round(time.time() - t0, 1)}


if __name__ == '__main__':
    procs, secs = int(sys.argv[1]), float(sys.argv[2])
    sup = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(HERE, 'results', 'classify_e57_seven_supports.jsonl'))}
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'classify_e57_seven.jsonl'))]
    recs = [sup.get(tuple(r['idx']), r) for r in recs]
    todo = [(r['idx'], secs) for r in recs if r['W'] == 'I3']
    print('I3 seven-basis orbits', len(todo), flush=True)
    import multiprocessing as mp
    with open(os.path.join(HERE, 'results', 'seven_I3_covers.jsonl'), 'w') as f, mp.get_context('spawn').Pool(procs) as P:
        for r in P.imap_unordered(job, todo):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print(json.dumps(r), flush=True)
