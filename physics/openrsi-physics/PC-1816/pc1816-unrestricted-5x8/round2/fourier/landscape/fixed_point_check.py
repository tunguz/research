#!/usr/bin/env python3
"""Cross-check of the uniform bound by a different algorithm: at fixed marginals
G (special and random points of W), word-based best-first pricing (cg_point.price)
of the uniform weighting mu.  Each value must be < 7/6 (the B&B claims every
set meeting W_A has weight < 7/6).  Output fixed_point_check.json."""
import json, time
import numpy as np
from fl_common import *
from cg_point import price, greedy_dives
S = Setup()
mu = np.load('gf_mu_sym.npy')
pts = json.load(open('pts_landscape2.json'))
pts = [{'label': 'I3', 'G': [[[1/3, 0], [0, 0], [0, 0]], [[0, 0], [1/3, 0], [0, 0]], [[0, 0], [0, 0], [1/3, 0]]]}] + pts
out = {}
for p in pts:
    G = np.array([[complex(*z) for z in row] for row in p['G']]); G = G / np.trace(G).real
    fc = FastCone(S, 3 * G)
    t0 = time.time()
    if any(not fc.feasible(S.elig_word[w]) for w in range(NW)):
        out[p['label']] = {'inW': False}; continue
    hb, _ = greedy_dives(S, mu, fc, ndives=30, rng=np.random.default_rng(0))
    best, found, U, nodes, exact = price(S, mu, fc, 20000, want=10**9)
    out[p['label']] = {'inW': True, 'max_weight_found': max(best, hb), 'upper_bound_U': U, 'exact': exact, 'nodes': nodes, 't': round(time.time() - t0, 1)}
    print(p['label'], json.dumps(out[p['label']]), flush=True)
    json.dump(out, open('fixed_point_check.json', 'w'), indent=1)
