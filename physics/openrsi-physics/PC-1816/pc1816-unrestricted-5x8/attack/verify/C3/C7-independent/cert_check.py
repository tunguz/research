"""Second, different check of the dual certificate found by cg_indep.py (no MILP):
integer weights (units of 1/56) on 29 words, total 392.  Claim: every Bob POVM excludes <= 56 units.
Method: enumerate ALL closed subsets T of the support (T = supp ∩ ∩_{e in A} K_e) with weight > 56 by BFS
(weights only decrease along intersections, so BFS restricted to weight > 56 reaches all of them), and for
each compute dist(I, cone(Elig(T))) by SOCP/SDP (cvxpy/Clarabel), Elig(T) = {elements whose kill set contains T}
(90 special lines, 21 planes with full PSD(a^perp) cones).  All distances must be > 0 (I not in cone)."""
import json, time
import numpy as np
import cvxpy as cp
import zw
from zw import *

check_config()
lines, S = special_lines()
NL = len(lines)
vl = [tonp(v) / np.linalg.norm(tonp(v)) for v in lines]
ra = [tonp(a) / np.linalg.norm(tonp(a)) for a in RAYS]
Bpl = []
for a in ra:
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    U, s, Vh = np.linalg.svd(M)
    Bpl.append(U[:, :2])
ES = list(S) + [frozenset([r]) for r in range(NRAY)]
NE = len(ES)
d = json.load(open('cg_indep.json'))
y = np.array(d['y'])
sup = np.where(y > 1e-10)[0]
wt = np.round(56 * y[sup]).astype(int)
assert wt.sum() == 392
KS = np.array([killed_mask(s)[sup] for s in ES])  # NE x 29
n = len(sup)
full = (1 << n) - 1
Kbits = [sum(1 << k for k in range(n) if KS[e, k]) for e in range(NE)]
def weight(T):
    return sum(int(wt[k]) for k in range(n) if (T >> k) & 1)
seen = {full}
frontier = [full]
closed_heavy = []
while frontier:
    new = []
    for T in frontier:
        closed_heavy.append(T)
        for e in range(NE):
            T2 = T & Kbits[e]
            if T2 != T and T2 not in seen and weight(T2) > 56:
                seen.add(T2); new.append(T2)
    frontier = new
print('sets with weight > 56 reachable by intersections:', len(closed_heavy), flush=True)
# superset of a non-excludable set is non-excludable, so it suffices to test the inclusion-minimal heavy sets
# (T has a heavy proper intersection-subset iff some one-step child T & K_e != T is heavy)
minimal = [T for T in closed_heavy if not any(((T & Kbits[e]) != T) and weight(T & Kbits[e]) > 56 for e in range(NE))]
print('inclusion-minimal heavy sets:', len(minimal), flush=True)
closed_all = closed_heavy
closed_heavy = minimal

def dist_to_cone(T):
    El = [e for e in range(NE) if (Kbits[e] & T) == T]
    L = [e for e in El if e < NL]
    P = [e - NL for e in El if e >= NL]
    terms = []
    if L:
        c = cp.Variable(len(L), nonneg=True)
        terms.append(sum(c[k] * np.outer(vl[l], vl[l].conj()) for k, l in enumerate(L)))
    cons = []
    for a in P:
        M = cp.Variable((2, 2), hermitian=True)
        cons.append(M >> 0)
        terms.append(Bpl[a] @ M @ Bpl[a].conj().T)
    if not terms:
        return np.sqrt(3.0), El
    X = sum(terms)
    prob = cp.Problem(cp.Minimize(cp.norm(X - np.eye(3), 'fro')), cons)
    for solver in (cp.CLARABEL, cp.SCS):
        try:
            prob.solve(solver=solver)
            if prob.value is not None:
                return prob.value, El
        except Exception:
            pass
    return -1.0, El

t0 = time.time()
res = []
mind = 9.0
for i, T in enumerate(closed_heavy):
    dv, El = dist_to_cone(T)
    res.append((T, weight(T), dv, len(El)))
    if dv >= 0: mind = min(mind, dv)
    if i % 200 == 0:
        print(i, 'min dist so far', mind, 't', time.time() - t0, flush=True)
bad = [r for r in res if r[2] < 1e-6]
failed = [r for r in res if r[2] < 0]
out = {'support_words': [WORDS[i].tolist() for i in sup], 'weights_units_1_56': wt.tolist(),
       'n_heavy_sets': len(closed_heavy), 'min_distance_I_to_cone': mind,
       'n_sets_with_distance_below_1e-6': len(bad), 'n_solver_failures': len(failed), 'n_heavy_all': len(closed_all),
       'worst5': sorted([(r[1], r[2], r[3]) for r in res], key=lambda t: t[1])[:5]}
print(out)
json.dump(out, open('cert_check.json', 'w'), indent=1, default=str)
