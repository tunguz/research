#!/usr/bin/env python3
"""NUMERICAL cross-check of the per-setting cap with a different method (SDP,
no certificates).  For every inclusion-maximal eligible set E among the minimal
weight>=5 collections, solve

    maximize s  s.t.  G = sum_{S in E} X_S,  X_S PSD supported on S,
                      tr G = 1,  tr(H' G) >= s  for the 12 H-orbit matrices.

s* < 0 means no marginal in the H-polytope is decomposable over E, i.e. the
collection cannot be excluded by one Bob setting (numerical evidence only; the
exact proof is the certificate check in lb_indep.py).  For comparison the same
is done for the eligible sets of the 390 unseparated weight-4 collections.
"""
import json
import runpy
import sys
import time
from itertools import combinations

import cvxpy as cp
import numpy as np

HERE = sys.path[0]
sys.argv = ["lb_indep.py", HERE + "/logs/lb_indep_rerun_inside_sdp.json"]
ns = runpy.run_path(HERE + "/lb_indep.py", run_name="lb_indep_mod")
WORDS, WT, KILL, SUBS, H_orbit, s4 = ns["WORDS"], ns["WT"], ns["KILL"], ns["SUBS"], ns["H_orbit"], ns["s4"]
eligible = ns["eligible"]
W1 = [i for i in range(len(WORDS)) if WT[i] == 1]
W2 = [i for i in range(len(WORDS)) if WT[i] == 2]
T0 = time.time()

E5 = set()
for T in combinations(W1, 5):
    E5.add(eligible(T))
for a in W2:
    for t in combinations(W1, 3):
        E5.add(eligible((a,) + t))
for p in combinations(W2, 2):
    for b in W1:
        E5.add(eligible(p + (b,)))
E5.add(eligible(tuple(W2)))
E5 = sorted(E5, key=lambda e: -bin(e).count("1"))
maximal = []
for e in E5:
    if not any(e & ~m == 0 for m in maximal):
        maximal.append(e)
print("distinct eligible sets", len(E5), "maximal", len(maximal), flush=True)

# symmetry reduction: s* is invariant under the 48 signed permutations (they
# permute the subspaces and fix the H-orbit polytope), so one representative
# per orbit of maximal eligible sets suffices.
nr, mv, group = ns["nr"], ns["mv"], ns["group"]
sidx = {S: j for j, S in enumerate(SUBS)}
perms = [[sidx[(k, nr(mv(P, x)))] for (k, x) in SUBS] for P in group]


def act(e, pm):
    out = 0
    for j in range(len(SUBS)):
        if (e >> j) & 1:
            out |= 1 << pm[j]
    return out


reps = {}
for e in maximal:
    c = min(act(e, pm) for pm in perms)
    reps.setdefault(c, e)
maximal_all = maximal
maximal = sorted(reps)
print("orbit representatives of maximal sets", len(maximal), flush=True)

Hs = [np.array(H, dtype=float) for H in H_orbit]


def basis(S):
    kind, x = S
    v = np.array(x, dtype=float)
    if kind == "L":
        return (v / np.linalg.norm(v))[:, None]
    q, _ = np.linalg.qr(np.column_stack([v, np.eye(3)]))
    return q[:, 1:3]


BAS = [basis(S) for S in SUBS]


def smax(e):
    idx = [j for j in range(len(SUBS)) if (e >> j) & 1]
    G = 0
    cons = []
    for j in idx:
        U = BAS[j]
        k = U.shape[1]
        if k == 1:
            c = cp.Variable(nonneg=True)
            G = G + c * (U @ U.T)
        else:
            Y = cp.Variable((2, 2), PSD=True)
            G = G + U @ Y @ U.T
    s = cp.Variable()
    if not idx:
        return -np.inf
    cons += [cp.trace(G) == 1] + [cp.trace(H @ G) >= s for H in Hs]
    prob = cp.Problem(cp.Maximize(s), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-9)
    if prob.status in ("infeasible", "infeasible_inaccurate"):
        return -np.inf
    return float(s.value)


res5 = []
for n, e in enumerate(maximal):
    res5.append(smax(e))
    if n % 50 == 0:
        print("solved", n, "of", len(maximal), "max s* so far", max(res5), round(time.time() - T0, 1), "s", flush=True)
print("weight>=5 maximal sets solved in", round(time.time() - T0, 1), "s", flush=True)
E4 = sorted({eligible(T) for T in s4})
res4 = [smax(e) for e in E4]
out = {
    "kind": "numerical (Clarabel SDP), not a proof",
    "distinct_eligible_sets_minimal_weight>=5": len(E5),
    "maximal_eligible_sets": len(maximal_all),
    "orbit_representatives_solved": len(maximal),
    "max_s*_over_maximal_weight>=5_sets": max(res5),
    "min_s*_over_maximal_weight>=5_sets": min(res5),
    "count_s*>=-1e-6_weight>=5": sum(1 for r in res5 if r >= -1e-6),
    "weight4_unseparated_distinct_eligible_sets": len(E4),
    "weight4_s*_max": max(res4),
    "weight4_s*_min": min(res4),
    "weight4_count_s*>=0": sum(1 for r in res4 if r >= -1e-9),
    "reference_s*_at_G=I/3": 1.0 / 3.0,
    "elapsed_s": round(time.time() - T0, 1),
}
with open(HERE + "/logs/sdp_crosscheck.json", "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps(out, indent=1))
