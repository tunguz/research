#!/usr/bin/env python3
"""Z5-symmetric configurations for a general two-qutrit state.

Ansatz: G = diag(1, g2, g3), D = diag(1, z^a, z^b) with z = e^{2 pi i/5}
(D commutes with G, so D preserves both the standard and the G-form).  Alice's
bases are X_m = D^m X_0 (m = 0..4).  A relation type (d, i, j), d in {1, 2},
imposes (X_0)_i^* G D^d (X_0)_j = 0 and gives five G-adjacencies at once.
The effective number of real parameters is 6, so three relation types give a
zero-dimensional system.  Every solution is scored by the steered-basis model
(T1/T2/T3 Bob bases) and the most promising ones by the any-POVM machinery.
"""
import itertools
import json
import sys
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

Z = np.exp(2j * np.pi / 5)
TYPES = [(d, i, j) for d in (1, 2) for i in range(3) for j in range(3)]


def herm(p):
    H = np.zeros((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = p[0], p[1], p[2]
    H[0, 1] = p[3] + 1j * p[4]
    H[0, 2] = p[5] + 1j * p[6]
    H[1, 2] = p[7] + 1j * p[8]
    H += np.triu(H, 1).conj().T
    return H


def unitary(p):
    w, V = np.linalg.eigh(herm(p))
    return (V * np.exp(1j * w)) @ V.conj().T


def config(p, ab, SMAX=4.0):
    X0 = unitary(p[:9])
    s = SMAX * np.tanh(p[9:11])
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    D = np.diag([1, Z ** ab[0], Z ** ab[1]])
    Xs = [np.linalg.matrix_power(D, m) @ X0 for m in range(5)]
    return Xs, g, D


def res(p, ab, types):
    X0 = unitary(p[:9])
    s = 4.0 * np.tanh(p[9:11])
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    D = np.array([1, Z ** ab[0], Z ** ab[1]])
    r = []
    for d, i, j in types:
        v = np.vdot(X0[:, i], g * (D ** d) * X0[:, j])
        r += [v.real, v.imag]
    return np.array(r + [0.0] * (11 - len(r)))


def adjacency(Xs, g, tol=1e-9):
    V = [(x, i) for x in range(5) for i in range(3)]
    E = []
    for (x, i), (y, j) in itertools.combinations(V, 2):
        if x == y:
            continue
        if abs(np.vdot(Xs[x][:, i], g * Xs[y][:, j])) < tol:
            E.append(((x, i), (y, j)))
    return E


def tmodel_cover(E, P=5, maxB=8):
    """Fewest steered-basis Bob settings (T1/T2/T3) covering all words; greedy+ILP."""
    import cegar as CG
    from scipy.optimize import milp, LinearConstraint, Bounds
    adj = CG.adjacency(E)
    V = [(x, i) for x in range(P) for i in range(3)]
    groups = [[u] for u in V]
    groups += [list(e) for e in E]
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3 and all(b in adj.get(a, set()) for a, b in itertools.combinations(T, 2)):
            groups.append(list(T))
    words = list(itertools.product(range(3), repeat=P))
    A = np.zeros((len(words), len(groups)))
    for wi, w in enumerate(words):
        t = [(x, w[x]) for x in range(P)]
        for gi, gr in enumerate(groups):
            if CG.excluded(t, gr, adj):
                A[wi, gi] = 1
    if (A.sum(1) == 0).any():
        return None, int((A.sum(1) > 0).sum())
    res_ = milp(c=np.ones(len(groups)), constraints=LinearConstraint(A, lb=1), integrality=np.ones(len(groups)),
                bounds=Bounds(0, 1), options={'time_limit': 30})
    return (int(round(res_.fun)) if res_.x is not None else None), 243


def job(arg):
    ab, types, seed = arg
    rng = np.random.default_rng(seed)
    out = []
    for k in range(12):
        p0 = np.concatenate([rng.normal(scale=2.0, size=9), rng.normal(scale=0.8, size=2)])
        r = least_squares(res, p0, args=(ab, types), method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if 2 * r.cost < 1e-22:
            Xs, g, D = config(r.x, ab)
            rays = [Xs[x][:, i] for x in range(5) for i in range(3)]
            distinct = all(abs(abs(np.vdot(u, v)) - 1) > 1e-6 for u, v in itertools.combinations(rays, 2))
            if not distinct or max(g) / min(g) > 1e3:
                continue
            E = adjacency(Xs, g)
            out.append((len(E), r.x.tolist()))
    return ab, types, out


def main():
    abs_ = [(1, 2), (1, 3), (1, 4), (0, 1), (1, 1)]
    jobs = [(ab, list(T), 1000 * n + 17) for n, (ab, T) in
            enumerate(itertools.product(abs_, itertools.combinations(TYPES, 3)))]
    best = []
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
        for n, (ab, types, out) in enumerate(pool.imap_unordered(job, jobs, chunksize=4)):
            for ne, x in out:
                best.append((ne, ab, types, x))
            if n % 500 == 0:
                best.sort(key=lambda t: -t[0])
                print(n, len(jobs), 'best edge counts', [b[0] for b in best[:8]], flush=True)
    best.sort(key=lambda t: -t[0])
    json.dump(best[:400], open('results/sym_z5_best.json', 'w'))
    print('done; top edge counts', [b[0] for b in best[:20]])


if __name__ == '__main__':
    main()
