#!/usr/bin/env python3
"""W-compatibility of word pairs that are incompatible at I/3:
(w,w') W-compatible iff cone(elig w & elig w') meets W_A (relaxation of W).
Orbit reps under the full 72-group; expand by symmetry.  Saves bool NW x NW
(True = W-compatible) and a JSON log with SDP statuses."""
import sys, json, time
import numpy as np
from fl_common import *

def test_pair(S, A, E, eps=None):
    P = GProblem(S); P.add_cone(E)
    for w in A: P.add_word(w)
    st, G, obj, sol = P.solve(D=np.diag([0, 0, 1.0]), max_iter=400)
    return st, G, obj

def main():
    out = sys.argv[1]
    S = Setup(); sym = S.symmetries()
    A = json.load(open('w_map.jsonl.active.json'))
    adjI = np.load('compat_I3.npy')
    rep_of = -np.ones(NW, dtype=int); g_of = -np.ones(NW, dtype=int); reps = []
    for w in range(NW):
        if rep_of[w] >= 0: continue
        reps.append(w)
        for k, s in enumerate(sym):
            w2 = int(s['word_perm'][w])
            if rep_of[w2] < 0: rep_of[w2] = w; g_of[w2] = k
    t0 = time.time()
    rows = {}
    log = []
    cnt = 0
    for r in reps:
        row = adjI[r].copy()
        for w in np.nonzero(~adjI[r])[0]:
            if w == r: continue
            E = S.elig_word[r] & S.elig_word[int(w)]
            gl = S.gen_list(E)
            span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
            if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
                row[w] = False; log.append([int(r), int(w), 'rank<3']); continue
            st, G, obj = test_pair(S, A, E)
            ok = ('Solved' in st) and ('Almost' not in st)
            amb = not ok and ('Infeasible' not in st)
            row[w] = ok
            log.append([int(r), int(w), st, None if G is None else float(np.real(G[2, 2]))])
            cnt += 1
        rows[r] = row
        print('rep', r, 'tested', cnt, '%.0fs' % (time.time() - t0), flush=True)
    adj = np.zeros((NW, NW), dtype=bool)
    for w in range(NW):
        s = sym[g_of[w]]
        inv = np.argsort(s['word_perm'])
        adj[w] = rows[rep_of[w]][inv]
    np.save(out, adj)
    json.dump(log, open(out + '.log.json', 'w'))
    print('done symmetric', bool((adj == adj.T).all()), 'W-incompat pairs', int((~adj).sum() - NW) // 2)

if __name__ == '__main__':
    main()
