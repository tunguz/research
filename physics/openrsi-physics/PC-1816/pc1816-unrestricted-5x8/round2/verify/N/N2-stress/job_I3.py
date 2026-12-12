#!/usr/bin/env python3
"""Generous re-run of the G = I fractional covers for the W = {I/3}
configurations (track N claim N2, part 1), plus a sanity comparison of the
generous distance test against track N's FastCone status test.
Output: I3_generous.jsonl in this folder."""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress_lib as SL  # noqa: E402
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402

CONFIGS = [('e57', [0, 1, 10, 11, 12, 14]), ('e57', [0, 1, 10, 12, 14]), ('e57', [0, 10, 11, 12, 14]),
           ('e57', [0, 1, 2, 10, 12, 14]), ('e57', [0, 1, 4, 10, 12, 14]), ('e57', [0, 1, 10, 12, 14, 16]),
           ('e57', [0, 10, 11, 12, 14, 17]), ('e57', [1, 4, 7, 10, 12, 14]), ('e57', [1, 4, 8, 10, 12, 14]),
           ('e57', [0, 10, 11, 12, 13]), ('e57', [1, 10, 13, 16, 19]), ('e57', [0, 1, 10, 11, 12, 13]),
           ('e57', [1, 2, 10, 13, 16, 19]), ('e57', [1, 10, 11, 13, 17, 20]), ('gauss2', [1, 2, 9, 12, 23, 26])]


def sanity(lib, idx, n=400, seed=0):
    al = core.alice_from(lib, idx)
    C = PC.Config(al)
    fc = FG.FastCone(C, G=np.eye(3))
    gc = SL.GenCone(C, G=np.eye(3), eps=1e-6)
    rng = random.Random(seed)
    nb = len(C.words)
    agree = dis = 0
    ex = []
    for _ in range(n):
        k = rng.randint(1, 3)
        ws = rng.sample(range(nb), k)
        E = (1 << len(fc.masks)) - 1
        for w in ws:
            e = 0
            for g, mk in enumerate(fc.masks):
                if (mk >> w) & 1:
                    e |= 1 << g
            E &= e
        if E == 0:
            continue
        a, b = fc.feasible(E), gc.feasible(E)
        if a == b:
            agree += 1
        else:
            dis += 1
            if len(ex) < 5:
                ex.append([ws, bool(a), bool(b), gc.dist[E]])
    return {'agree': agree, 'disagree': dis, 'examples': ex}


def main():
    out = open(os.path.join(HERE, 'I3_generous.jsonl'), 'a')
    s = sanity('e57', [10, 11, 12, 14, 16, 19])
    print(json.dumps({'sanity_unresolved_orbit': s}), file=out, flush=True)
    for lib, idx in CONFIGS:
        t = time.time()
        C = PC.Config(core.alice_from(lib, idx))
        cone = SL.GenCone(C, G=np.eye(3), eps=1e-6)
        res = FG.run_cg(C, cone, seconds=150, seed_proj=True)
        res.pop('cols')
        rec = {'lib': lib, 'idx': idx, 'T': 44 // len(idx), 'generous_best_lb': res['best_lb'], 'complete': res['complete'],
               'lp': res['lp_restricted'], 'iters': res['iters'], 'status_count': cone.status_count,
               'n_borderline_accepted': sum(1 for v in cone.dist.values() if 0 < v <= cone.eps),
               'time': round(time.time() - t, 1)}
        print(json.dumps(rec), file=out, flush=True)


if __name__ == '__main__':
    main()
