#!/usr/bin/env python3
"""For the two all-unimodular orbits: (a) check that every ray of the 7 bases has
all entries of modulus 1/sqrt(3); (b) independent Farley check of E2's 7-clique:
mu = indicator of the 7 words, M = max weight of a POVM-feasible word set at
G = I with indep_farley's oracle (separator-verified infeasibility).  M = 1
gives a Farley bound of 7 > 6.  Numerical.  Output hard_orbits_clique_farley.json"""
import itertools, json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_farley as IF
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results'
out = {}
for l in open(os.path.join(E2, 'clique7.jsonl')):
    r = json.loads(l)
    idx = tuple(r['idx'])
    if idx not in [(10, 11, 12, 13, 14, 16, 19), (10, 11, 13, 14, 16, 18, 19)]:
        continue
    al = IF.e57_alice(idx)
    mods = sorted(set(round(float(abs(x) / np.linalg.norm(a)), 9) for B in al for a in B for x in a))
    inst = IF.Instance(al)
    words = list(itertools.product(range(3), repeat=7))
    widx = {w: i for i, w in enumerate(words)}
    cl = [widx[tuple(w)] for w in r['clique_numeric']]
    mu = {w: 1.0 for w in cl}
    best, up, exact, nodes, bestT = IF.max_weight(inst, mu, 100000)
    # pairwise: no feasible set contains two clique words
    pairs_ok = all(not inst.feasible(inst.elig[a] & inst.elig[b]) for a, b in itertools.combinations(cl, 2))
    singles_ok = all(inst.feasible(inst.elig[a]) for a in cl)
    out['-'.join(map(str, idx))] = {'entry_moduli': mods, 'all_unimodular': mods == [round(1 / np.sqrt(3), 9)],
                                    'n_generators': inst.ng, 'clique_words': r['clique_numeric'],
                                    'M': best, 'M_upper': up, 'exact': exact, 'farley_lb': 7 / max(1.0, up),
                                    'pairs_incompatible': pairs_ok, 'each_word_excludable': singles_ok,
                                    'oracle': inst.stats}
    print(idx, out['-'.join(map(str, idx))], flush=True)
json.dump(out, open(os.path.join(HERE, 'hard_orbits_clique_farley.json'), 'w'), indent=1)
