#!/usr/bin/env python3
"""Numerical cross-check (own oracle) that the C1 7-cliques of the two hard
orbits are pairwise non-co-excludable at G = I, so mu = indicator(clique)
has max_T mu(T) = 1 and Farley bound 7.  Numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep as I
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/clique7.jsonl'
HARD = ([10, 11, 12, 13, 14, 16, 19], [10, 11, 13, 14, 16, 18, 19])
R = I.library(); B = I.bases_of(R)
out = []
for l in open(SRC):
    r = json.loads(l)
    if r['idx'] not in HARD:
        continue
    o = I.Orbit(R, B, r['idx'])
    widx = {w: i for i, w in enumerate(o.words)}
    cl = [widx[tuple(w)] for w in r['clique_numeric']]
    single = [o.feasible(o.elig[w]) for w in cl]
    pairs = [(a, b, o.feasible(o.elig[a] & o.elig[b])) for a, b in itertools.combinations(cl, 2)]
    mu = {w: 1.0 for w in cl}
    p = I.price(o, mu)
    rec = {'idx': r['idx'], 'clique_words': cl, 'singletons_excludable': single,
           'pairs_co_excludable': sum(1 for _, _, f in pairs if f), 'U': p['U'], 'farley_lb': 7.0 / max(1.0, p['U']),
           'oracle': o.stats}
    print(rec)
    out.append(rec)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'clique_check_hard.json'), 'w'), indent=1)
