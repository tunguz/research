#!/usr/bin/env python3
"""Select a symmetric subset of polytope cuts (whole orbits) whose polytope has
support within TOL of the full polytope in sampled directions (numerical)."""
import json, sys
import numpy as np
from scipy.optimize import linprog
from oracle import hmat, hvec, TW
from geom import Geometry

def support(A, L):
    c = -(hvec(L) * TW)
    res = linprog(c, A_ub=-A, b_ub=np.zeros(len(A)), A_eq=[[1, 1, 1, 0, 0, 0, 0, 0, 0]], b_eq=[1],
                  bounds=[(None, None)] * 9, method='highs')
    return (-res.fun, res.x) if res.status == 0 else (np.inf, None)

if __name__ == '__main__':
    tol = float(sys.argv[1]); out = sys.argv[2]
    g = Geometry(); syms = g.symmetries()
    d = json.load(open('data/wcuts_red.json'))
    H = [np.array(c['H']) for c in d['cuts']]
    words = [c['word'] for c in d['cuts']]
    A = np.array([h * TW for h in H])
    # orbits of cuts
    keyidx = {(words[i], tuple(np.round(H[i], 5))): i for i in range(len(H))}
    orbit = [-1] * len(H); orbs = []
    for i in range(len(H)):
        if orbit[i] >= 0: continue
        M = hmat(H[i]); members = set()
        for s in syms:
            U = s['U']; Mc = np.conj(M) if s['conj'] else M
            M2 = U @ Mc @ U.conj().T
            k = keyidx.get((s['word_perm'][words[i]], tuple(np.round(hvec(M2), 5))))
            if k is not None: members.add(k)
        members.add(i)
        for k in members: orbit[k] = len(orbs)
        orbs.append(sorted(members))
    print('orbits', len(orbs))
    rng = np.random.default_rng(3)
    chosen = set()
    # seed: orbits active at axis directions
    dirs = []
    for k in range(9):
        e = np.zeros(9); e[k] = 1; L = hmat(e); L = L - np.trace(L).real / 3 * np.eye(3)
        if np.linalg.norm(L) > 1e-9: dirs += [L, -L]
    for L in dirs:
        v, x = support(A, L)
        act = np.argmin(A @ x)  # most active
        chosen.add(orbit[int(np.argmin(np.abs(A @ x)))])
    for it in range(400):
        idx = sorted(i for o in chosen for i in orbs[o])
        As = A[idx]
        worst = 0; worst_o = None
        for _ in range(40):
            x = rng.normal(size=9); L = hmat(x); L -= np.trace(L).real / 3 * np.eye(3); L /= np.linalg.norm(L)
            v, xs = support(As, L)
            if xs is None: continue
            viol = A @ xs
            j = int(np.argmin(viol))
            if viol[j] < worst:
                worst = viol[j]; worst_o = orbit[j]
        if worst > -tol: break
        chosen.add(worst_o)
    idx = sorted(i for o in chosen for i in orbs[o])
    print('chosen orbits', len(chosen), 'cuts', len(idx), 'last violation', worst)
    json.dump({'cuts': [d['cuts'][i] for i in idx]}, open(out, 'w'))
