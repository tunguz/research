#!/usr/bin/env python3
"""Own local search for pairwise-incompatible word sets (certified cliques) at a tested point
of track F3 (any orbit, any point label incl. I3), starting from the record's indep_set.
Pair test: pairnnls.dist_to_cone + HiGHS-LP fallback, margin > 1e-9 (post-hoc verified).
A certified clique of size k proves fractional cover >= k at that G.  Numerical.
Usage: clique_any.py NAME POINT SEED SECONDS
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairnnls as P  # noqa: E402

TOL = 1e-9


def main():
    name, point = sys.argv[1], sys.argv[2]
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    secs = float(sys.argv[4]) if len(sys.argv) > 4 else 120
    rng = np.random.default_rng(seed)
    specs = P.load_specs()
    rec = [r for r in P.load_records() if r['name'] == name and r['point'] == point][0]
    B = P.bases_of(specs[name])
    m = len(B)
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = (G + G.conj().T) / 2
    G = G / np.trace(G).real
    g = P.hvec(G)
    nb = 3 ** m
    W = [P.word_of(i, m) for i in range(nb)]
    cache = {}

    def incompat(i, j):
        k = (min(i, j), max(i, j))
        if k in cache:
            return cache[k][0]
        lines, planes = P.pair_generators(B, W[i], W[j])
        d = P.dist_to_cone(g, lines, planes)
        if not d['margin'] > TOL and not d.get('inK'):
            d2 = P.lp_separator(g, lines, planes)
            if d2['margin'] > d['margin']:
                d = d2
        cache[k] = (bool(d['margin'] > TOL), float(d['margin']))
        return cache[k][0]

    S0 = [int(x) for x in rec['indep_set']]
    # certified sub-clique of the record set
    adj = {v: {u for u in S0 if u != v and incompat(u, v)} for v in S0}
    best = P.max_clique(S0, {(u, v) for u in S0 for v in adj[u]})
    cur = list(best)
    print('record set %d, certified sub-clique %d' % (len(S0), len(best)), flush=True)
    t0 = time.time()
    order = list(range(nb))
    tests = 0
    while time.time() - t0 < secs:
        improved = False
        rng.shuffle(order)
        for w in order:
            if w in cur:
                continue
            bad = []
            for s in cur:
                tests += 1
                if not incompat(w, s):
                    bad.append(s)
                    if len(bad) > 1:
                        break
            if not bad:
                cur.append(w)
                improved = True
                if len(cur) > len(best):
                    best = list(cur)
                    print('%.0fs clique %d %s' % (time.time() - t0, len(best), best), flush=True)
            elif len(bad) == 1 and rng.random() < 0.3:
                cur.remove(bad[0])
                cur.append(w)
            if time.time() - t0 > secs:
                break
        if not improved and rng.random() < 0.2 and best:
            k = max(1, len(best) - 3)
            cur = [int(x) for x in rng.choice(best, size=k, replace=False)]
    pairs = list(itertools.combinations(best, 2))
    ok = all(incompat(i, j) for i, j in pairs)
    out = {'name': name, 'point': point, 'target': rec['target'], 'record_indep_lb': rec['indep_lb'],
           'eig': sorted(np.linalg.eigvalsh(G).tolist()), 'best_clique': best, 'best_size': len(best),
           'best_all_certified': ok,
           'best_min_margin': min(cache[(min(i, j), max(i, j))][1] for i, j in pairs) if pairs else None,
           'pair_tests': tests, 'cached_pairs': len(cache), 'seconds': round(time.time() - t0, 1), 'seed': seed}
    tag = name.replace(':', '_').replace('|', '-') + '_' + point
    json.dump(out, open(os.path.join(HERE, 'clique_any_%s_s%d.json' % (tag, seed)), 'w'), indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
