#!/usr/bin/env python3
"""Flagged near-I point of track F3 (mubF6_s6:000|001|002|004|010|011, D210_t0.10,
G = diag(0.3273, 0.3364, 0.3364)): independent check of the 9-word pairwise-incompatible
set, and an own local search for a larger certified clique (a clique of size k gives
fractional cover >= k; k >= 10 would independently support the claimed bound >= 9.8).
Pair test: pairnnls.dist_to_cone with HiGHS-LP fallback (post-hoc verified margins).
Numerical.  Usage: clique_flag.py SEED SECONDS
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

NAME = 'mubF6_s6:000|001|002|004|010|011'
POINT = 'D210_t0.10'
TOL = 1e-9


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = np.random.default_rng(seed)
    specs = P.load_specs()
    rec = [r for r in P.load_records() if r['name'] == NAME and r['point'] == POINT][0]
    B = P.bases_of(specs[NAME])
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
        cache[k] = (d['margin'] > TOL, d['margin'])
        return cache[k][0]

    flag = json.load(open(os.path.join(P.FAM, 'data', 'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json')))
    S9 = flag['indep_set']
    pairs9 = [(i, j, incompat(i, j), cache[(min(i, j), max(i, j))][1]) for i, j in itertools.combinations(S9, 2)]
    ok9 = all(p[2] for p in pairs9)
    out = {'name': NAME, 'point': POINT, 'eig': sorted(np.linalg.eigvalsh(G).tolist()), 'track_set': S9,
           'track_set_pairs_certified': sum(p[2] for p in pairs9), 'track_set_pairs': len(pairs9),
           'track_set_min_margin': min(p[3] for p in pairs9), 'seed': seed}
    print('track 9-set certified', out['track_set_pairs_certified'], '/', len(pairs9), 'min margin %.3e' % out['track_set_min_margin'], flush=True)
    # local search: extend / 1-swap from the current best clique
    t0 = time.time()
    best = list(S9) if ok9 else []
    cur = list(best)
    order = list(rng.permutation(nb))
    tests = 0
    while time.time() - t0 < secs:
        improved = False
        # candidates: words compatible with at most one member of cur
        rng.shuffle(order)
        for w in order:
            w = int(w)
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
        if not improved and rng.random() < 0.2:
            # restart from a random subset of best
            k = max(1, len(best) - 3)
            cur = list(rng.choice(best, size=k, replace=False)) if best else []
            cur = [int(x) for x in cur]
    # final re-verification of best
    pairs = [(i, j, incompat(i, j)) for i, j in itertools.combinations(best, 2)]
    out.update({'best_clique': best, 'best_size': len(best), 'best_all_certified': all(p[2] for p in pairs),
                'best_min_margin': min(cache[(min(i, j), max(i, j))][1] for i, j, _ in pairs) if pairs else None,
                'pair_tests': tests, 'cached_pairs': len(cache), 'seconds': round(time.time() - t0, 1)})
    json.dump(out, open(os.path.join(HERE, 'clique_flag_seed%d.json' % seed), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('track_set',)}), flush=True)


if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
