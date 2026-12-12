#!/usr/bin/env python3
"""Pairwise compatibility of words at a fixed G: (w,w') compatible iff
G in cone(elig(w) & elig(w')).  Computed for orbit representatives under the
stabiliser of G and expanded by symmetry.  Saves adjacency (bool NW x NW)."""
import sys, json, time
import numpy as np
from fl_common import *

def main():
    lab, out = sys.argv[1], sys.argv[2]
    S = Setup()
    if lab == 'I3':
        G = np.eye(3) / 3
    else:
        pts = {p['label']: p for p in json.load(open('pts_landscape.json'))}
        G = np.array([[complex(*z) for z in row] for row in pts[lab]['G']])
    stab = S.stabilizer(G)
    fc = FastCone(S, 3 * G / np.trace(G).real)
    # orbit reps under stab
    rep_of = -np.ones(NW, dtype=int); g_of = -np.ones(NW, dtype=int)
    reps = []
    for w in range(NW):
        if rep_of[w] >= 0: continue
        reps.append(w)
        for k, s in enumerate(stab):
            w2 = int(s['word_perm'][w])
            if rep_of[w2] < 0:
                rep_of[w2] = w; g_of[w2] = k
    t0 = time.time()
    rows = {}
    for r in reps:
        row = np.zeros(NW, dtype=bool)
        er = S.elig_word[r]
        for w in range(NW):
            row[w] = fc.feasible(er & S.elig_word[w])
        rows[r] = row
    # expand: adj[w][w'] = rows[rep][ s(w') ] where s maps w -> rep
    adj = np.zeros((NW, NW), dtype=bool)
    for w in range(NW):
        s = stab[g_of[w]]
        # s maps rep_of[w] -> w ; need inverse: s^{-1}(w') relative to rep row
        inv = np.argsort(s['word_perm'])
        adj[w] = rows[rep_of[w]][inv]
    np.save(out, adj)
    print('reps', len(reps), 'time %.0fs' % (time.time() - t0), 'symmetric', bool((adj == adj.T).all()), 'density', adj.mean())

if __name__ == '__main__':
    main()
