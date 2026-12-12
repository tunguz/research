#!/usr/bin/env python3
"""Oracle-free random falsification test (verifier F1-1): sample random
inclusion-minimal heavy closed sets T (weight > 1) by random descent from the
full weighted set, and decide cone(E(T)) vs W_A directly with my own SOCP
(ind_socp.Builder).  A feasible one would be a candidate counterexample.
Usage: ind_random.py nsamples seed out.jsonl"""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ind_setup import Config, REPS, DEN
from ind_socp import Builder

n, seed, outfile = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = np.random.default_rng(seed)
C = Config()
G = C.symmetry_group(36)
TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
Bd = Builder(C, [tuple(w) for w in cd['W_A_words']])
orbits = []
for w, val in REPS:
    orbits.append(sorted(set(int(s['word_perm'][C.widx[w]]) for s in G)))
Wt = [i for o in orbits for i in o]
wv = np.array([REPS[k][1] for k, o in enumerate(orbits) for _ in o])
Hb = C.hit[:, Wt]                      # ng x 216 bool
f = open(outfile, 'w')
seen = set()
t0 = time.time()
for it in range(n):
    T = np.ones(len(Wt), dtype=bool)
    while True:
        cand = [g for g in range(C.ng) if not Hb[g][T].all() and wv[T & Hb[g]].sum() > DEN]
        if not cand:
            break
        # bias: prefer generators that keep more weight (larger, harder sets)
        ws = np.array([wv[T & Hb[g]].sum() for g in cand], dtype=float)
        p = np.exp((ws - ws.max()) / 300.0); p /= p.sum()
        g = cand[rng.choice(len(cand), p=p)]
        T = T & Hb[g]
    key = T.tobytes()
    if key in seen:
        continue
    seen.add(key)
    E = [g for g in range(C.ng) if Hb[g][T].all()]
    r = Bd.solve(E)
    rec = {'it': it, 'weight_num': int(wv[T].sum()), 'size': int(T.sum()), 'nE': len(E), 'E': E,
           'status': r['status'], 's': r.get('s'), 'obj_dual': r['obj_dual']}
    f.write(json.dumps(rec) + '\n'); f.flush()
print('distinct sampled', len(seen), 'time %.1f' % (time.time() - t0))
