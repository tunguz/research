#!/usr/bin/env python3
"""Pass-2 dual of orbit 10-11-12-13-14-16-19: treat every pair whose
incompatibility margin (200-direction outer LP) is < 1e-6 as COMPATIBLE,
recompute the max-weight clique (HiGHS MILP) and the Farley bound.  Also
SCS distances of those small-margin pairs.  Numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys, json, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep as I
import margin_check as M
import hard_dual_check as H
R = I.library(); B = I.bases_of(R)
r = [json.loads(l) for l in open(M.SRC + 'lb7_pass2.jsonl') if json.loads(l)['idx'] == [10, 11, 12, 13, 14, 16, 19]][0]
o = I.Orbit(R, B, r['idx'])
mu = {int(w): float(x) for w, x in r['best_mu']['mu'] if x > 0}
S = sorted(mu)
n = len(S)
adj = [[True] * n for _ in range(n)]
small = []
for i, j in itertools.combinations(range(n), 2):
    E = o.elig[S[i]] & o.elig[S[j]]
    f = o.feasible(E)
    if not f:
        m = M.l1_margin(o, E)
        if m is None or m < 1e-6:
            f = True
            small.append([S[i], S[j], m, M.scs_dist(o, E)])
    adj[i][j] = adj[j][i] = f
val, ub, st, cl = H.max_clique(S, mu, adj)
summu = sum(mu.values())
rec = {'idx': r['idx'], 'sum_mu': summu, 'small_margin_pairs_made_compatible': small, 'U_clique_conservative': val,
       'U_clique_dual_bound': ub, 'milp_status': st, 'farley_lb_conservative': summu / max(1.0, ub if ub is not None else val)}
print(rec)
json.dump(rec, open(os.path.join(HERE, 'margin_fix.json'), 'w'), indent=1)
