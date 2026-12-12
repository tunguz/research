"""Probe the 4 sets where the margin SDP in exact_cert.py failed: is I in the cone of eligible elements?"""
import json, numpy as np, cvxpy as cp
import zw
from zw import *
lines, S = special_lines(); NL = len(lines)
vl = [tonp(v)/np.linalg.norm(tonp(v)) for v in lines]
ra = [tonp(a)/np.linalg.norm(tonp(a)) for a in RAYS]
Bpl = []
for a in ra:
    U, s, Vh = np.linalg.svd(np.eye(3) - np.outer(a, a.conj())); Bpl.append(U[:, :2])
ES = list(S) + [frozenset([r]) for r in range(NRAY)]; NE = len(ES)
d = json.load(open('cg_indep.json')); y = np.array(d['y']); sup = np.where(y > 1e-10)[0]
wt = np.round(56*y[sup]).astype(int)
Kb = [sum(1 << k for k in range(len(sup)) if killed_mask(s)[sup][k]) for s in ES]
fails = json.load(open('exact_cert.json'))['fails']
for Tb, info in fails:
    T = int(Tb, 2)
    ks = [k for k in range(len(sup)) if (T >> k) & 1]
    El = [e for e in range(NE) if (Kb[e] & T) == T]
    L = [e for e in El if e < NL]; P = [e - NL for e in El if e >= NL]
    print('T words', [WORDS[sup[k]].tolist() for k in ks], 'weights', [int(wt[k]) for k in ks], 'sum', sum(int(wt[k]) for k in ks))
    print('  eligible lines', len(L), 'planes', [RAYLAB[a] for a in P])
    for solver in (cp.CLARABEL, cp.SCS):
        c = cp.Variable(len(L), nonneg=True); Ms = [cp.Variable((2,2), hermitian=True) for _ in P]
        X = sum(c[k]*np.outer(vl[l], vl[l].conj()) for k, l in enumerate(L)) + sum(Bpl[a] @ M @ Bpl[a].conj().T for M, a in zip(Ms, P))
        pr = cp.Problem(cp.Minimize(cp.norm(X - np.eye(3), 'fro')), [M >> 0 for M in Ms]); pr.solve(solver=solver)
        print('  dist', solver, pr.status, pr.value)
    # separator without box: Tr H = -1, maximize s, ||H||_F <= 1000
    H = cp.Variable((3,3), hermitian=True); s = cp.Variable()
    cons = [cp.real(cp.trace(H)) == -1, cp.norm(H, 'fro') <= 1000]
    cons += [cp.real(vl[l].conj() @ H @ vl[l]) >= s for l in L]
    cons += [Bpl[a].conj().T @ H @ Bpl[a] - s*np.eye(2) >> 0 for a in P]
    pr = cp.Problem(cp.Maximize(s), cons); pr.solve(solver=cp.CLARABEL)
    print('  separator margin (orthonormal plane bases, ||H||<=1000):', pr.status, s.value, 'normH', np.linalg.norm(H.value) if H.value is not None else None)
