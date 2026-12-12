#!/usr/bin/env python3
"""Direct check of the heavy maximal generator sets that the DFS reported as
uncovered when the oracle was weakened (margin 1e-3, empty oracle): each must
be inside an image of a confirmed recorded set (full oracle) and must miss W_A
by my own SOCP.  Output gapsets_check.json"""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ind_setup import Config, REPS, DEN
from ind_socp import Builder, map_track
TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
C = Config(); G = C.symmetry_group(36)
cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
Bd = Builder(C, [tuple(w) for w in cd['W_A_words']])
mp, bad = map_track(C, cd)
rec = [[mp[g] for g in json.loads(l)['gens']] for l in open(os.path.join(TRACK, 'gf_bb5_tau1.json.nomeet.jsonl'))]
imgs = set()
for R in rec:
    for s in G:
        imgs.add(frozenset(int(s['gen_perm'][g]) for g in R))
orbits = [sorted(set(int(s['word_perm'][C.widx[w]]) for s in G)) for w, _ in REPS]
wt = np.zeros(C.NW, dtype=np.int64)
for (w, v), o in zip(REPS, orbits):
    wt[o] = v
gaps = []
for f in ('cover_tau1_margin1e-3.json', 'cover_negctrl_empty.json'):
    gaps += json.load(open(os.path.join(HERE, f)))['gaps']
out = []
seen = set()
for gp in gaps:
    F = frozenset(gp['F'])
    if F in seen:
        continue
    seen.add(F)
    T = np.ones(C.NW, dtype=bool)
    for g in F:
        T &= C.hit[g]
    wnum = int(wt[T].sum())
    covered = any(F <= I for I in imgs)
    r = Bd.solve(sorted(F))
    out.append({'F': sorted(F), 'weight_num_recomputed': wnum, 'weight_num_dfs': gp['weight_num'],
                'covered_by_full_oracle': covered, 'status': r['status'], 's': r.get('s')})
    print(out[-1], flush=True)
json.dump(out, open(os.path.join(HERE, 'gapsets_check.json'), 'w'), indent=1)
