"""Explicit witness check for a word set T in a region: solve for G in C(E(T)) closest to I/3
(with cuts), then verify the decomposition directly in numpy (c >= 0, X_p PSD, sum equals G,
Tr G = 1, ||3G - I||_F, min cut value), with two solvers (Clarabel, SCS).
usage: iwitness.py OUTJSON RADIUS CUTS|none MUFILE w1,w2,... [more word lists separated by ;]
"""
import json
import sys

import numpy as np
import cvxpy as cp

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent')
from igeom import Geo, load_cuts  # noqa: E402


def solve(geo, E, cuts, solver):
    L = [l for l in range(geo.nl) if (E >> l) & 1]
    Pp = [p for p in range(21) if (E >> (geo.nl + p)) & 1]
    c = cp.Variable(len(L), nonneg=True) if L else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Pp]
    G = 0
    for q, l in enumerate(L):
        G = G + c[q] * np.outer(geo.lines[l], geo.lines[l].conj())
    for X, p in zip(Xs, Pp):
        U = geo.planes[p]
        G = G + U @ X @ U.conj().T
    cons = [X >> 0 for X in Xs] + [cp.real(cp.trace(G)) == 1]
    Hn = [H / np.linalg.norm(H) for H in cuts]
    cons += [cp.real(cp.trace(H @ G)) >= 0 for H in Hn]
    prob = cp.Problem(cp.Minimize(cp.norm(3 * G - np.eye(3), 'fro')), cons)
    kw = {'eps': 1e-9, 'max_iters': 200000} if solver == 'SCS' else {}
    prob.solve(solver=solver, **kw)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return {'status': prob.status}
    cv = np.maximum(c.value, 0) if L else np.zeros(0)
    Gn = np.zeros((3, 3), dtype=complex)
    mineig = 0.0
    for q, l in enumerate(L):
        Gn += cv[q] * np.outer(geo.lines[l], geo.lines[l].conj())
    for X, p in zip(Xs, Pp):
        Xv = (X.value + X.value.conj().T) / 2
        ev = np.linalg.eigvalsh(Xv)
        mineig = min(mineig, ev.min())
        Xv = Xv - min(0, ev.min()) * np.eye(2)       # project to PSD (tiny shift)
        U = geo.planes[p]
        Gn += U @ Xv @ U.conj().T
    Gn = Gn / np.trace(Gn).real                     # renormalise trace (keeps cone membership)
    dist = float(np.linalg.norm(3 * Gn - np.eye(3)))
    mincut = float(min([np.trace(H @ Gn).real for H in Hn])) if Hn else None
    return {'status': prob.status, 'solver_obj': float(prob.value), 'dist_reconstructed': dist,
            'min_cut_reconstructed': mincut, 'min_plane_eig_before_projection': float(mineig),
            'G_eigs': [float(x) for x in np.linalg.eigvalsh(Gn)]}


def main():
    outf, rad, cutsf, muf = sys.argv[1:5]
    lists = [[int(t) for t in s.split(',')] for s in sys.argv[5].split(';')]
    r = float(rad)
    geo = Geo()
    cuts = [] if cutsf == 'none' else load_cuts(cutsf)
    mu = {int(k): float(v) for k, v in json.load(open(muf))['mu'].items()}
    full = (1 << geo.ng) - 1
    out = []
    for T in lists:
        E = full
        for w in T:
            E &= geo.elig[w]
        rec = {'words': T, 'weight': sum(mu.get(w, 0.0) for w in T), 'radius': r, 'n_gens': bin(E).count('1')}
        for s in ('CLARABEL', 'SCS'):
            try:
                rec[s] = solve(geo, E, cuts, s)
            except Exception as e:
                rec[s] = {'error': str(e)[:200]}
        out.append(rec)
        print(json.dumps(rec))
    json.dump(out, open(outf, 'w'), indent=1)


if __name__ == '__main__':
    main()
