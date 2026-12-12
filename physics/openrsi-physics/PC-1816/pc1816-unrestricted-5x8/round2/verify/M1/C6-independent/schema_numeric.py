#!/usr/bin/env python3
"""Numerical soundness test of the closure schemas and base rules (verification of claim C6).

Builds degenerate realizations of the steered-basis model (K Hermitian positive definite; each setting a
K-orthonormal basis) in which many relations hold by construction (eigenvectors of K, vectors K^k w of
earlier vectors, common perpendiculars of K^m-images), evaluates every semantic variable numerically
(relative tolerance), sets the one-way aux variables I, H to their semantic values, and counts violated
clauses of every closure schema (all must be 0).  Base rules (C4, degree, hexagon) are evaluated only on
realizations with pairwise distinct rays across settings (their premise); the degree rule always.
usage: schema_numeric.py TRIALS SEED OUTJSON
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen

P, L = 4, 3
TOL = 1e-8


def kpow(K, m):
    w, U = np.linalg.eigh(K)
    return (U * w ** m) @ U.conj().T


def perp(p, q):
    v = np.conj(np.cross(p, q))
    return v


def knorm(v, K):
    return v / np.sqrt(np.real(v.conj() @ K @ v))


MODE = {'distinct': False}


def realization(rng):
    d = np.exp(rng.uniform(0, 2.5, 3))
    if rng.random() < 0.3:
        d[1] = d[0]                                  # degenerate eigenvalue sometimes
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    K = (Q * d) @ Q.conj().T
    Kp = {m: kpow(K, m) for m in range(-L - 2, L + 3)}
    eig = [Q[:, i] for i in range(3)]
    verts = []

    def pool_vec():
        r = rng.random()
        if r < 0.2 or not verts:
            pe = 0.15 if MODE['distinct'] else 0.6
            return eig[rng.integers(3)] if rng.random() < pe else rng.normal(size=3) + 1j * rng.normal(size=3)
        if r < 0.5:
            w = verts[rng.integers(len(verts))]
            ks = [-2, -1, 1, 2] if MODE['distinct'] else [-2, -1, 0, 1, 2]
            return Kp[int(rng.choice(ks))] @ w
        a, b = verts[rng.integers(len(verts))], verts[rng.integers(len(verts))]
        p = perp(Kp[int(rng.integers(-2, 3))] @ a, Kp[int(rng.integers(-2, 3))] @ b)
        if np.linalg.norm(p) < 1e-6:
            return rng.normal(size=3) + 1j * rng.normal(size=3)
        return p

    for x in range(P):
        for _ in range(20):
            v = pool_vec()
            if np.linalg.norm(v) < 1e-9:
                continue
            v = knorm(v, K)
            q = pool_vec()
            w = perp(K @ v, q)
            if np.linalg.norm(w) < 1e-6:
                w = perp(K @ v, rng.normal(size=3) + 1j * rng.normal(size=3))
            w = knorm(w, K)
            z = knorm(perp(K @ v, K @ w), K)
            B = [v, w, z]
            if abs(np.linalg.det(np.array(B))) > 1e-6:
                break
        order = rng.permutation(3)
        for i in order:
            verts.append(B[i])
    X = {(x, i): verts[3 * x + i] for x in range(P) for i in range(3)}
    return K, Kp, X


def semantic(K, Kp, X):
    def rel0(u, v):
        return abs(u.conj() @ v) <= TOL * np.linalg.norm(u) * np.linalg.norm(v)

    def par(u, v):
        # sine of the angle (linear in the angle; 1-|cos| would be quadratic and too permissive)
        r = u - (v.conj() @ u) / (v.conj() @ v) * v
        return np.linalg.norm(r) <= TOL * np.linalg.norm(u)

    def val(name):
        k = name[0]
        if k == 'e':
            return rel0(X[name[1]], X[name[2]])
        if k == 'R':
            return rel0(X[name[1]], Kp[name[3]] @ X[name[2]])
        if k == 'P':
            return par(X[name[1]], Kp[name[3]] @ X[name[2]])
        if k == 'E':
            return par(X[name[1]], K @ X[name[1]])
        if k == 'I':
            return any(rel0(X[name[1]], Kp[r] @ X[name[2]]) for r in range(-L, L + 1))
        if k == 'H':
            a, m, b, c, j = name[1:]
            return rel0(X[a], Kp[m] @ X[b]) and rel0(X[a], Kp[m + j] @ X[c])
        return None
    return val


def main():
    trials, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    MODE['distinct'] = '--distinct' in sys.argv
    rng = np.random.default_rng(seed)
    pool, sec = gen.build(P, None)
    names = pool.names
    test_secs = [s for s in sec if not s.startswith('base:') or s in ('base:C4', 'base:deg', 'base:hex')]
    viol = {s: 0 for s in test_secs}
    checked = {s: 0 for s in test_secs}
    nontriv = {s: 0 for s in test_secs}          # clauses whose premises all hold (conclusion tested)
    stats = {'realizations': 0, 'distinct_ray_realizations': 0, 'true_R_or_e_avg': 0.0, 'true_P_avg': 0.0, 'true_E_avg': 0.0}
    for t in range(trials):
        K, Kp, X = realization(rng)
        val = semantic(K, Kp, X)
        V = {}
        for i, n in enumerate(names):
            V[i + 1] = val(n)
        distinct = not any(V[pool.m[n]] for n in names if n[0] == 'P' and n[3] == 0 and n[1][0] != n[2][0])
        stats['realizations'] += 1
        stats['distinct_ray_realizations'] += int(distinct)
        stats['true_R_or_e_avg'] += sum(1 for n in names if n[0] in ('R', 'e') and V[pool.m[n]]) / trials
        stats['true_P_avg'] += sum(1 for n in names if n[0] == 'P' and V[pool.m[n]]) / trials
        stats['true_E_avg'] += sum(1 for n in names if n[0] == 'E' and V[pool.m[n]]) / trials
        for s in test_secs:
            if s in ('base:C4', 'base:hex') and not distinct:
                continue
            for c in sec[s]:
                lv = [(V[abs(l)] if l > 0 else not V[abs(l)]) for l in c]
                checked[s] += 1
                if not any(lv):
                    viol[s] += 1
                if sum(1 for l, b in zip(c, lv) if l < 0 and not b) == sum(1 for l in c if l < 0) and any(l > 0 for l in c):
                    nontriv[s] += 1
    res = {'trials': trials, 'seed': seed, 'distinct_mode': MODE['distinct'], 'tolerance': TOL, 'violations': viol, 'clauses_checked': checked,
           'clauses_with_all_premises_true': nontriv, 'stats': stats,
           'all_zero': all(v == 0 for v in viol.values())}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
