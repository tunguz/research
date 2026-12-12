#!/usr/bin/env python3
"""W-compatibility graph on the support Q of a symmetric weighting mu:
(w,w') W-compatible iff cone(elig w & elig w') meets W_A.  Pairs compatible at
I/3 are compatible (I/3 in W).  Orbit reps of Q under the 72-group; expanded by
symmetry.  Then max-weight clique bound: any W-meeting set is a W-compatible
clique, so if the max clique weight is < tau the uniform bound sum(mu)/tau holds."""
import json, sys, time
import numpy as np
from fl_common import *

def main():
    mu = np.load(sys.argv[1]); out = sys.argv[2]
    S = Setup(); sym = S.symmetries()
    A = json.load(open('w_map.jsonl.active.json'))
    Q = [int(w) for w in np.nonzero(mu > 1e-12)[0]]
    Qs = set(Q)
    fcI = FastCone(S, np.eye(3))
    rep_of = {}; g_of = {}; reps = []
    for w in Q:
        if w in rep_of: continue
        reps.append(w)
        for k, s in enumerate(sym):
            w2 = int(s['word_perm'][w])
            if w2 not in rep_of: rep_of[w2] = w; g_of[w2] = k
    rows = {}
    t0 = time.time()
    statuses = {}
    for r in reps:
        row = {}
        for w in Q:
            if w == r: row[w] = True; continue
            E = S.elig_word[r] & S.elig_word[w]
            if fcI.feasible(E):
                row[w] = True; continue
            gl = S.gen_list(E)
            span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
            if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
                row[w] = False; continue
            P = GProblem(S); P.add_cone(E)
            for x in A: P.add_word(x)
            st, G, obj, sol = P.solve(D=None, max_iter=400)
            row[w] = ('Solved' in st)
            statuses[st] = statuses.get(st, 0) + 1
        rows[r] = row
        print('rep', r, 'done %.0fs' % (time.time() - t0), statuses, flush=True)
    n = len(Q); idx = {w: i for i, w in enumerate(Q)}
    adj = np.zeros((n, n), dtype=bool)
    for w in Q:
        s = sym[g_of[w]]
        inv = np.argsort(s['word_perm'])
        r = rep_of[w]
        for w2 in Q:
            adj[idx[w], idx[w2]] = rows[r][int(inv[w2])]
    np.savez(out, Q=np.array(Q), adj=adj)
    print('symmetric', bool((adj == adj.T).all()), 'density', adj.mean(), 'statuses', statuses)

if __name__ == '__main__':
    main()
