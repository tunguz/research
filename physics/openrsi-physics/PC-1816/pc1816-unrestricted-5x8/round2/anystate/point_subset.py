#!/usr/bin/env python3
"""Lower bounds on the fractional POVM cover at fixed points of W using a
random WORD SUBSET S (any game at G must exclude every word of S, so the
fractional cover of S at G -- and the Farley bound of every round -- is a
lower bound on the number of Bob settings at G).  For configurations where
full-word column generation at non-I points stalls.  NUMERICAL.
Usage: point_subset.py lib i,j,... k seed seconds_per_point
Points: the max-lambda_min point and the 16 support maximizers of
results/classify.jsonl (distinct ones).  Output: results/ptsub_<lib>_<idx>.json
"""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import maximal_masks  # noqa: E402


def cmat(L):
    return np.array([[complex(*z) for z in row] for row in L])


def main():
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    k, seed, secs = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
    tag = '%s_%s' % (lib, '-'.join(map(str, idx)))
    rec_in = None
    for l in open(os.path.join(HERE, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    C = PC.Config(core.alice_from(lib, idx))
    nb = len(C.words)
    T = 44 // len(idx)
    S = sorted(random.Random(seed).sample(range(nb), min(k, nb)))
    pos = {w: j for j, w in enumerate(S)}

    def proj(mask):
        o = 0
        for w in S:
            if (mask >> w) & 1:
                o |= 1 << pos[w]
        return o
    pts = [('centre', cmat(rec_in['G_lmin']))]
    for q, P in enumerate(rec_in['extreme_points']):
        if P is None:
            continue
        P = cmat(P)
        if all(np.linalg.norm(P - Q) > 1e-5 for _, Q in pts):
            pts.append(('ext_dir%d' % q, P))
    out = {'lib': lib, 'idx': idx, 'T': T, 'subset_size': len(S), 'seed': seed, 'points': []}
    logf = open(os.path.join(HERE, 'logs', 'ptsub_%s.log' % tag), 'w')
    for name, P in pts:
        P = (P + P.conj().T) / 2
        P = P / np.trace(P).real
        cone = FG.FastCone(C, G=P)
        t0 = time.time()
        cols = [1 << j for j in range(len(S))]
        best_lb, complete, it = 0.0, False, 0
        while time.time() - t0 < secs:
            val, muS = PC.lp_dual(cols, len(S))
            mu = np.zeros(nb)
            for j, w in enumerate(S):
                mu[w] = muS[j]
            best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, 10 ** 7,
                                                             deadline=min(t0 + secs, time.time() + 20))
            best_lb = max(best_lb, float(muS.sum() / max(1.0, U)))
            it += 1
            if exact and best <= 1 + 1e-7:
                complete = True
                best_lb = max(best_lb, float(val))
                break
            if bestT is None or best <= 1 + 1e-7:
                continue
            cols = maximal_masks(cols + [proj(FG.closure(cone, nb, bestT[1]))])
        info = {'point': name, 'lb_subset': best_lb, 'complete': complete, 'iters': it,
                'lp_restricted': float(val), 'time': round(time.time() - t0, 1), 'schmidt': core.schmidt_info(P)}
        out['points'].append(info)
        print(json.dumps(info), file=logf, flush=True)
        json.dump(out, open(os.path.join(HERE, 'results', 'ptsub_%s.json' % tag), 'w'), indent=1)
    out['min_lb_subset'] = min(p['lb_subset'] for p in out['points'])
    json.dump(out, open(os.path.join(HERE, 'results', 'ptsub_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({q: v for q, v in out.items() if q != 'points'}))


if __name__ == '__main__':
    main()
