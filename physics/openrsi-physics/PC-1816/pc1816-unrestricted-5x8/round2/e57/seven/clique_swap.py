#!/usr/bin/env python3
"""One-swap local search for W-persistent 7-cliques (numerical; candidates
for anystate_certs.py) on the configurations still open after
clique_extend.py: start from the best clique K found so far; for a random
sample of words record which members of K they are W-compatible with (early
exit after two); for each member t, the words compatible at most with t can
replace t; search a clique of the missing size among them.
Usage: clique_swap.py OUT.jsonl JOBS.json [procs] [sample] [seconds]"""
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
    lib, idx, K, sample, tcap = arg
    import wset7
    import clique_anystate as CA
    import clique_anystate3 as C3
    import clique_lb as CL
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'start_clique': K}
    try:
        Wsv = wset7.Wsolver(lib, idx)
        m = Wsv.m
        rng = random.Random(83)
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
        words = [w for w in itertools.product(range(3), repeat=m) if w not in K]
        rng.shuffle(words)
        words = words[:sample]
        comp = {}
        for w in words:
            if time.time() - t0 > 0.7 * tcap:
                break
            bad = []
            for j, k in enumerate(K):
                if not winc(w, k):
                    bad.append(j)
                    if len(bad) > 1:
                        break
            if len(bad) <= 1:
                comp[w] = bad
        found = []
        k = len(K)
        # plain extension first (words compatible with nobody), then single swaps
        options = [(None, [w for w, b in comp.items() if not b])] + \
                  [(t, [w for w, b in comp.items() if b in ([], [t])]) for t in range(k)]
        for t, cands in options:
            if time.time() - t0 > tcap:
                break
            base = list(K) if t is None else [K[j] for j in range(k) if j != t]
            need = 7 - len(base)
            cands = cands[:45]
            if len(cands) < need:
                continue
            adj = {w: set() for w in cands}
            for a, b in itertools.combinations(cands, 2):
                if winc(a, b):
                    adj[a].add(b); adj[b].add(a)
            sub = CL.max_clique(adj, cands, need, budget=500000)
            if len(sub) >= need:
                found = base + list(sub[:need])
                break
        rec.update({'clique_on_W': [list(w) for w in found], 'k_on_W': 7 if found else k,
                    'scanned': len(comp), 'pair_tests': len(memo), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out, jobsf = sys.argv[1], sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    sample = int(sys.argv[4]) if len(sys.argv) > 4 else 700
    tcap = float(sys.argv[5]) if len(sys.argv) > 5 else 150
    best = {}
    for fn in ('clique_anystate4.jsonl', 'clique_anystate4b.jsonl', 'clique_extend.jsonl'):
        for l in open(os.path.join(HERE, 'results', fn)):
            r = json.loads(l)
            if r.get('err'):
                continue
            kk = (r['lib'], tuple(r['idx']))
            cl = r.get('clique_on_W') or r.get('start_clique') or []
            if kk not in best or len(cl) > len(best[kk]):
                best[kk] = cl
    jobs = [(l, tuple(i)) for l, i in json.load(open(jobsf))]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, best[(l, i)], sample, tcap) for l, i in jobs if (l, i) not in done and (l, i) in best]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=5) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'start', len(r.get('start_clique') or []),
                  'k_on_W', r.get('k_on_W'), 'scanned', r.get('scanned'), 'tests', r.get('pair_tests'),
                  '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
