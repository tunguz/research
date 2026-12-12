#!/usr/bin/env python3
"""Randomised greedy construction of W-persistent cliques (numerical;
candidates for anystate_certs.py), for configurations where the previous
searches stopped below 7.  Each restart: candidate list = a random sample of
words; repeatedly pick the candidate (among a few random ones) that keeps the
most candidates W-incompatible with the clique so far, filter, continue until
7 words or no candidate is left.  Pair test over the 16-direction relaxation
W_S as in clique_extend.py.
Usage: clique_greedyW.py OUT.jsonl JOBS.json [procs] [restarts] [sample] [seconds]"""
import itertools
import json
import os
import random
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
D_TOL = 1e-6


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, restarts, sample, tcap = arg
    import wset7
    import clique_anystate as CA
    import clique_anystate3 as C3
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        rng = random.Random(71)
        words = list(itertools.product(range(3), repeat=m))
        S = set()
        for _ in range(12):
            S.add(tuple(rng.randrange(3) for _ in range(m)))
        for D0 in wset7.gellmann():
            for sgn in (1, -1):
                Wsv.extent(sgn * D0, S)
        wp = C3.WPart(Wsv, S)
        memo = {}

        def winc(a, b):
            key = (a, b) if a < b else (b, a)
            if key not in memo:
                lines, planes = CA.pair_gens(Wsv.T, Wsv.bases, a, b)
                d, G, st = C3.pair_dist(Wsv, wp, lines, planes)
                memo[key] = bool(d > D_TOL and st in ('Solved', 'AlmostSolved'))
            return memo[key]
        best = []
        for rs in range(restarts):
            if time.time() - t0 > tcap:
                break
            cands = rng.sample(words, sample)
            K = []
            while cands and len(K) < 7 and time.time() - t0 < tcap:
                trial = rng.sample(cands, min(4, len(cands)))
                scored = []
                for w in trial:
                    rest = [u for u in cands if u != w and winc(w, u)]
                    scored.append((len(rest), w, rest))
                scored.sort(key=lambda t: -t[0])
                n, w, rest = scored[0]
                K.append(w)
                cands = rest
            if len(K) > len(best):
                best = list(K)
            if len(best) >= 7:
                break
        rec.update({'clique_on_W': [list(w) for w in best], 'k_on_W': len(best), 'restarts_done': rs + 1,
                    'pair_tests': len(memo), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    restarts = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    sample = int(sys.argv[5]) if len(sys.argv) > 5 else 120
    tcap = float(sys.argv[6]) if len(sys.argv) > 6 else 240
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, restarts, sample, tcap) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'k_on_W', r.get('k_on_W'), 'restarts', r.get('restarts_done'),
                  'tests', r.get('pair_tests'), '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
