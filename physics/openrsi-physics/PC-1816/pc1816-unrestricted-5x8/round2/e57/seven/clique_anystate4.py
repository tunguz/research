#!/usr/bin/env python3
"""Persistent-clique search, variant 4 (numerical; candidates for
anystate_certs.py): find a LARGE clique of pairwise incompatible words at
G = I (pool = supports of known dual vectors + random words, target size
KBIG), then test every pair of that clique over the relaxation W_S of W
(16-direction cut words; a pair counts as incompatible on W only if the
distance between W_S and C(pair) exceeds D_TOL; no further cutting, which
is conservative), and search a 7-clique of W-incompatible pairs inside it.
Usage: clique_anystate4.py OUT.jsonl JOBS.json [procs] [kbig] [pool] [seed]"""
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
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors')
D_TOL = 1e-6


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, clique7, mus, kbig, pool_n, seed = arg
    import wset7
    import clique_anystate as CA
    import clique_anystate3 as C3
    import clique_lb as CL
    from common import alice_from, Config, PC
    import fastcone as FCn
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        cone = FCn.FastCone(PC.Cone(C, None))
        elig = [0] * nb
        for g, mk in enumerate(cone.masks):
            x = mk
            while x:
                low = x & -x
                elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        widx = {w: i for i, w in enumerate(C.words)}
        rng = random.Random(seed)
        pool = [widx[tuple(w)] for w in clique7]
        for lst in mus or []:
            for w, v in lst:
                if w not in pool:
                    pool.append(w)
        rest = [w for w in range(nb) if w not in set(pool)]
        rng.shuffle(rest)
        pool = (pool + rest)[:max(pool_n, len(pool))]
        adjI = {v: set() for v in pool}
        for a, b in itertools.combinations(pool, 2):
            E = elig[a] & elig[b]
            if E == 0 or not cone.feasible(E):
                adjI[a].add(b); adjI[b].add(a)
        big = CL.max_clique(adjI, pool, kbig, budget=300000)
        rec['k_at_I'] = len(big)
        # W relaxation
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        S = set(C.words[w] for w in big)
        for _ in range(10):
            S.add(tuple(rng.randrange(3) for _ in range(m)))
        for D0 in wset7.gellmann():
            for sgn in (1, -1):
                Wsv.extent(sgn * D0, S)
        wp = C3.WPart(Wsv, S)
        bw = [C.words[w] for w in big]
        adjW = {w: set() for w in bw}
        ninc = 0
        for a, b in itertools.combinations(bw, 2):
            lines, planes = CA.pair_gens(Wsv.T, Wsv.bases, a, b)
            d, G, st = C3.pair_dist(Wsv, wp, lines, planes)
            if d > D_TOL and st in ('Solved', 'AlmostSolved'):
                adjW[a].add(b); adjW[b].add(a); ninc += 1
        cl = CL.max_clique(adjW, bw, 7, budget=2000000)
        rec.update({'big_clique_at_I': [list(w) for w in bw], 'pairs_W_incompatible': ninc,
                    'pairs_tested_W': len(bw) * (len(bw) - 1) // 2, 'n_cut_words': len(S),
                    'clique_on_W': [list(w) for w in cl], 'k_on_W': len(cl), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    kbig = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    pool_n = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 53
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
    todo = [(l, i, cl[(l, i)], mus.get((l, i)), kbig, pool_n, seed) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'k_at_I', r.get('k_at_I'), 'k_on_W', r.get('k_on_W'),
                  'Winc', r.get('pairs_W_incompatible'), '/', r.get('pairs_tested_W'), '%.0fs' % r['time'],
                  (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
