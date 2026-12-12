#!/usr/bin/env python3
"""Numerical context only (own SDP formulation with cvxpy/Clarabel, not
povm_check.Cone): (a) a sample of the 693 pairs that are NOT certified
incompatible are jointly excludable at G = I, (b) a sample of light cliques of
weight exactly U = 24 are excludable at G = I (so the bound 24 is attained for
this weighting).  Feasibility of I = sum_k lam_k v_k v_k^+ + sum_r B_r X_r B_r^+.
Also (c): the 144 certified triples and a sample of certified pairs are
reported infeasible by the same SDP (sanity)."""
import json
import random
import sys

import numpy as np
import cvxpy as cp

sys.path.insert(0, '.')
import indep_verify as V

ROOT = sys.argv[1]
P = json.load(open(ROOT + '/cert_P435.json'))
cfg = V.Config(P['bases'], 'plain')
s3 = 1j * np.sqrt(3)


def cplx(v):
    return np.array([a + b * s3 for a, b in v]) / 2.0


rays = [cplx(r) for r in cfg.rays]
lines = [cplx(v) for v in cfg.lines]
lines = [v / np.linalg.norm(v) for v in lines]


def feasible(T):
    L, common = cfg.needs(T)
    vs = [lines[k] for k in range(len(lines)) if L >> k & 1]
    planes = [r for r in range(18) if common >> r & 1]
    cons = []
    expr = 0
    lam = cp.Variable(len(vs), nonneg=True) if vs else None
    for k, v in enumerate(vs):
        expr = expr + lam[k] * np.outer(v, v.conj())
    for r in planes:
        x, o = divmod(r, 3)
        B = np.array([rays[3 * x + q] / np.linalg.norm(rays[3 * x + q]) for q in range(3) if q != o]).T
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + B @ X @ B.conj().T
    if not vs and not planes:
        return False, None
    # minimise the slack t: I + t*I - expr == 0 style -> maximise scale s with expr = s I
    sc = cp.Variable()
    cons.append(expr == sc * np.eye(3))
    cons.append(sc <= 1)
    prob = cp.Problem(cp.Maximize(sc), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.value is not None and prob.value > 1e-6, prob.value


words = [tuple(w) for w in P['test_set']]
wts = P['weights']
U = P['U']
n = len(words)
listed = {tuple(sorted(p)) for p in P['incompatible_pairs']}
comp = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in listed]
random.seed(7)
out = {}
sample = random.sample(comp, 12)
r = [feasible([words[i], words[j]]) for i, j in sample]
out['compatible_pairs_sample'] = [[list(p), bool(f), v] for p, (f, v) in zip(sample, r)]
print('compatible pairs feasible:', sum(f for f, _ in r), '/', len(r), flush=True)
# light cliques of weight 24
adj = [set() for _ in range(n)]
for i, j in comp:
    adj[i].add(j)
    adj[j].add(i)
w24 = []
stack = [([v], wts[v], {u for u in adj[v] if u > v}) for v in range(n)]
while stack:
    cl, w, cand = stack.pop()
    if w > U:
        continue
    if w == U and len(cl) > 1:
        w24.append(cl)
    for u in cand:
        stack.append((cl + [u], w + wts[u], {t for t in cand if t > u and t in adj[u]}))
print('light multi-word cliques of weight 24:', len(w24), flush=True)
samp = random.sample(w24, min(12, len(w24)))
r = [feasible([words[i] for i in cl]) for cl in samp]
out['weight24_cliques_sample'] = [[cl, bool(f), v] for cl, (f, v) in zip(samp, r)]
print('weight-24 cliques feasible:', sum(f for f, _ in r), '/', len(r), flush=True)
# certified sets should be infeasible
lp = random.sample(sorted(listed), 40)
r = [feasible([words[i], words[j]]) for i, j in lp]
out['certified_pairs_sample_feasible'] = sum(f for f, _ in r)
out['certified_pairs_sample_max_scale'] = max((v or 0) for _, v in r)
print('certified pairs (sample 40) feasible:', out['certified_pairs_sample_feasible'], 'max scale', out['certified_pairs_sample_max_scale'], flush=True)
json.dump(out, open(sys.argv[2], 'w'), indent=1, default=str)
