#!/usr/bin/env python3
"""Extend the best W-persistent clique found so far (clique_anystate4.py
rounds) to 7 words (numerical; candidates for anystate_certs.py): scan all
words for W-incompatibility with every member of the current clique K
(test over the 16-direction relaxation W_S, early exit), then search a
clique of the missing size among the surviving candidates.
Usage: clique_extend.py OUT.jsonl JOBS.json [procs] [cand_cap]"""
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
    lib, idx, K, cand_cap = arg
    import wset7
    import clique_anystate as CA
    import clique_anystate3 as C3
    import clique_lb as CL
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'start_clique': K}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        rng = random.Random(61)
        K = [tuple(w) for w in K]
        S = set(K)
        for _ in range(10):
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
        words = list(itertools.product(range(3), repeat=m))
        rng.shuffle(words)
        need = 7 - len(K)
        cands = []
        for w in words:
            if w in K:
                continue
            if all(winc(w, k) for k in K):
                cands.append(w)
                if len(cands) >= cand_cap:
                    break
        rec['n_candidates'] = len(cands)
        found = []
        if len(cands) >= need:
            adj = {w: set() for w in cands}
            for a, b in itertools.combinations(cands, 2):
                if winc(a, b):
                    adj[a].add(b); adj[b].add(a)
            sub = CL.max_clique(adj, cands, need, budget=1000000)
            if len(sub) >= need:
                found = K + list(sub[:need])
        rec.update({'clique_on_W': [list(w) for w in found], 'k_on_W': len(found) if found else len(K),
                    'pair_tests': len(memo), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    cand_cap = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    best = {}
    for fn in ('clique_anystate4.jsonl', 'clique_anystate4b.jsonl'):
        for l in open(os.path.join(HERE, 'results', fn)):
            r = json.loads(l)
            if r.get('err'):
                continue
            k = (r['lib'], tuple(r['idx']))
            if k not in best or (r.get('k_on_W') or 0) > len(best[k]):
                best[k] = r['clique_on_W']
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, best[(l, i)], cand_cap) for l, i in jobs if (l, i) not in done and (l, i) in best]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'start', len(r.get('start_clique') or []),
                  'cands', r.get('n_candidates'), 'k_on_W', r.get('k_on_W'), 'tests', r.get('pair_tests'),
                  '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
