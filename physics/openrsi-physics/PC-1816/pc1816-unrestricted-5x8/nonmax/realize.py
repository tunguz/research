#!/usr/bin/env python3
"""Numerically realize a G-adjacency graph and verify the resulting game.

Unknowns: Alice's orthonormal bases U_x (columns phi_{x,i}) and a diagonal
G = diag(1, e^{s1}, e^{s2}).  Required: phi_u^* G phi_v = 0 for every edge.
The state is sum_i sqrt(g_i) |ii> (normalised); Alice's steered vectors are
s_u = Lambda conj(phi_u).  Bob's settings are orthonormal bases made of
normalised steered vectors (groups of 1, 2 or 3 mutually orthogonal ones),
completed to bases.  The game is then checked directly from probabilities.
"""
import itertools
import json
import sys

import numpy as np
from scipy.optimize import least_squares

SMAX = 3.0  # |log eigenvalue ratio| bound: G condition number <= e^6


def unpack(z, P):
    M = (z[:9 * P] + 1j * z[9 * P:18 * P]).reshape(P, 3, 3)
    s = z[18 * P:18 * P + 2]
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    return M, g


def residuals(z, P, edges):
    M, g = unpack(z, P)
    r = []
    for x in range(P):
        Q = M[x].conj().T @ M[x] - np.eye(3)
        iu = np.triu_indices(3, 1)
        r.extend(np.real(np.diag(Q)))
        r.extend(Q[iu].real)
        r.extend(Q[iu].imag)
    for (x, i), (y, j) in edges:
        v = np.vdot(M[x][:, i], g * M[y][:, j])
        r.append(v.real)
        r.append(v.imag)
    n = 18 * P + 2
    if len(r) < n:  # pad so that MINPACK's LM accepts underdetermined systems
        r.extend([0.0] * (n - len(r)))
    return np.array(r)


def random_start(P, rng):
    z = []
    Ms = []
    for _ in range(P):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Q, _ = np.linalg.qr(A)
        Ms.append(Q)
    Ms = np.array(Ms)
    s = rng.normal(scale=1.0, size=2)
    return np.concatenate([Ms.real.ravel(), Ms.imag.ravel(), s])


def realize(edges, P=5, starts=200, seed=0, tol=1e-22, verbose=False):
    edges = [tuple(map(tuple, e)) for e in edges]
    rng = np.random.default_rng(seed)
    best = None
    for k in range(starts):
        z0 = random_start(P, rng)
        lo = np.full(z0.size, -np.inf); hi = np.full(z0.size, np.inf)
        lo[18 * P:] = -SMAX; hi[18 * P:] = SMAX
        z0[18 * P:] = np.clip(z0[18 * P:], -SMAX + 1e-3, SMAX - 1e-3)
        res = least_squares(residuals, z0, args=(P, edges), method='trf', bounds=(lo, hi), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        c = 2 * res.cost
        if best is None or c < best[0]:
            best = (c, res.x)
        if verbose:
            print(k, c)
        if c < tol:
            return True, res.x, c
    return False, best[1], best[0]


def steering(z, P):
    M, g = unpack(z, P)
    # orthonormalise exactly (polar) to remove residual error
    U = []
    for x in range(P):
        W, _, Vh = np.linalg.svd(M[x])
        U.append(W @ Vh)
    U = np.array(U)
    lam = np.sqrt(g / g.sum())
    S = {}
    for x in range(P):
        for i in range(3):
            S[(x, i)] = lam * np.conj(U[x][:, i])
    return U, lam, S


def complete(vecs):
    """Complete orthonormal vectors to an orthonormal basis of C^3."""
    vecs = [v / np.linalg.norm(v) for v in vecs]
    if len(vecs) == 3:
        return vecs
    if len(vecs) == 2:
        w = np.conj(np.cross(vecs[0], vecs[1]))
        return vecs + [w / np.linalg.norm(w)]
    v = vecs[0]
    a = np.array([1, 0, 0], complex) if abs(v[0]) < 0.9 else np.array([0, 1, 0], complex)
    w1 = a - v * np.vdot(v, a)
    w1 /= np.linalg.norm(w1)
    w2 = np.conj(np.cross(v, w1))
    return [v, w1, w2 / np.linalg.norm(w2)]


def check_game(U, lam, bob_bases, zero_tol=1e-9):
    """Brute-force: is there a classical strategy winning on the support?"""
    P = len(U)
    psi = np.zeros(9, complex)
    for i in range(3):
        psi[3 * i + i] = lam[i]
    # probabilities p[x][a][y][b]
    probs = {}
    minnz = np.inf
    maxz = 0.0
    for x in range(P):
        for a in range(3):
            phi = U[x][:, a]
            for y, Bb in enumerate(bob_bases):
                for b, beta in enumerate(Bb):
                    amp = np.vdot(np.kron(phi, beta), psi)
                    p = abs(amp) ** 2
                    probs[(x, a, y, b)] = p
                    if p < zero_tol:
                        maxz = max(maxz, p)
                    else:
                        minnz = min(minnz, p)
    # sanity: probabilities sum to 1 per (x,y)
    for x in range(P):
        for y in range(len(bob_bases)):
            s = sum(probs[(x, a, y, b)] for a in range(3) for b in range(len(bob_bases[y])))
            assert abs(s - 1) < 1e-9, s
    zero = {k: v < zero_tol for k, v in probs.items()}
    survivors = []
    for w in itertools.product(range(3), repeat=P):
        ok = True
        for y, Bb in enumerate(bob_bases):
            if not any(all(not zero[(x, w[x], y, b)] for x in range(P)) for b in range(len(Bb))):
                ok = False
                break
        if ok:
            survivors.append(w)
    return survivors, maxz, minnz


def main():
    sols = json.load(open(sys.argv[1]))
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    for k, sol in enumerate(sols):
        edges = sol['edges']
        ok, z, c = realize(edges, starts=starts, seed=k)
        M, g = unpack(z, 5)
        print(f'solution {k}: {len(edges)} edges, groups {len(sol["groups"])}: realizable={ok} best residual^2={c:.2e} g={np.round(g, 4)}', flush=True)
        if ok:
            U, lam, S = steering(z, 5)
            bob = [complete([S[tuple(u)] for u in grp]) for grp in sol['groups']]
            surv, maxz, minnz = check_game(U, lam, bob)
            print(f'   classical survivors: {len(surv)}  (max zero {maxz:.1e}, min nonzero {minnz:.1e})')


if __name__ == '__main__':
    main()
