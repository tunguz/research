#!/usr/bin/env python3
"""Search for a 7-clique that stays pairwise incompatible over ALL admissible
states W (extra, numerical), for configurations whose G = I clique fails
somewhere in W (clique_anystate.py).

1. Build a good relaxation W_S of W: the cut-word set S of the 16
   directional extent computations of wset7.py (W is contained in W_S).
2. Pool of words: the G = I clique, the support of known dual vectors, random
   words (POOL in total).  For each pair, d = min ||G - X||_F over
   G in W_S (tr G = 1), X in C(pair) (clique_anystate.min_dist).  d > D_TOL
   => incompatible at every G in W.  If d ~ 0, the minimiser is tested
   against all words; violated words are added to S and the pair is
   re-solved (cutting planes), until d > D_TOL (incompatible on W) or the
   minimiser violates no word (compatible at an admissible state).
3. Clique search (7 words) in the graph of pairs incompatible on W.
Usage: clique_anystate2.py OUT.jsonl JOBS.json [procs] [pool] [time_per_config]"""
import itertools
import json
import os
import random
import sys
import time
from multiprocessing import Pool

import numpy as np

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, clique, mus, pool_n, tcap = arg
    import wset7
    import clique_anystate as CA
    import clique_lb as CL
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        words = list(itertools.product(range(3), repeat=m))
        rng = random.Random(41)
        S = set(tuple(w) for w in clique)
        for _ in range(10):
            S.add(tuple(rng.randrange(3) for _ in range(m)))
        for D0 in wset7.gellmann():
            for sgn in (1, -1):
                Wsv.extent(sgn * D0, S)
        rec['n_cut_words_initial'] = len(S)
        pool = [tuple(w) for w in clique]
        for lst in mus or []:
            for w, v in lst:
                if tuple(words[w]) not in pool:
                    pool.append(tuple(words[w]))
                if len(pool) >= pool_n:
                    break
        while len(pool) < pool_n:
            w = tuple(rng.randrange(3) for _ in range(m))
            if w not in pool:
                pool.append(w)
        pool = pool[:pool_n]
        inc = {}
        status = {'incompatible': 0, 'compatible': 0, 'undecided': 0}

        def test(w1, w2):
            lines, planes = CA.pair_gens(Wsv.T, Wsv.bases, w1, w2)
            for rnd in range(25):
                d, G, st = CA.min_dist(Wsv, sorted(S), lines, planes)
                if d > CA.D_TOL and st in ('Solved', 'AlmostSolved'):
                    return 'incompatible'
                viol, nviol, _ = Wsv.violated(G)
                if nviol == 0:
                    return 'compatible'
                for v, w in viol:
                    S.add(w)
            return 'undecided'
        adj = {w: set() for w in pool}
        timed_out = False
        # test pairs touching the G = I clique first, then the rest
        pairs = list(itertools.combinations(pool, 2))
        for (a, b) in pairs:
            if time.time() - t0 > tcap:
                timed_out = True
                break
            v = test(a, b)
            status[v] += 1
            if v == 'incompatible':
                adj[a].add(b); adj[b].add(a)
        cl = CL.max_clique(adj, list(pool), 7)
        rec.update({'pool': len(pool), 'pairs_tested': sum(status.values()), 'pairs_total': len(pairs),
                    'status_counts': status, 'timed_out': timed_out, 'n_cut_words_final': len(S),
                    'clique_on_W': [list(w) for w in cl], 'k_on_W': len(cl), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    pool_n = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    tcap = float(sys.argv[5]) if len(sys.argv) > 5 else 240
    import clique_lb as CL
    mus = CL.known_mu()
    cl = {}
    for fn in ('clique7.jsonl', 'clique7_retry.jsonl'):
        for l in open(os.path.join(HERE, 'results', fn)):
            r = json.loads(l)
            if r.get('all_pairs_certified') and (r.get('k_exact') or 0) >= 7:
                cl[(r['lib'], tuple(r['idx']))] = r['clique_numeric']
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, cl[(l, i)], mus.get((l, i)), pool_n, tcap) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'k_on_W', r.get('k_on_W'), r.get('status_counts'),
                  'timed_out', r.get('timed_out'), '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
