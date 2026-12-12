#!/usr/bin/env python3
"""Numerical stress test of the rule clauses R1', R2, R3', Q1-Q5 of cmodel.build (track M2).

Builds many structured configurations (K positive definite, often with degenerate spectrum;
settings X_x = K^{-1/2} U_x with U_x drawn from finite families aligned with K's eigenvectors, so
that coincident rays, same-setting orthogonality and many cross-setting orthogonalities occur),
reads off the TRUE relations e(u,v) = [u^* v = 0], c(u,v) = [u ~ v] with a tolerance, and
evaluates every rule clause of the CNF.  A single violated clause would refute that rule.
This is a consistency check of the proofs, not a proof.

usage: rules_test.py [--trials 20000] [--seed 1] [--P 4]
"""
import argparse
import itertools
import json
import os
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M  # noqa: E402


def plane_unitary(a, theta, phi, perm, phases):
    b, c = [k for k in range(3) if k != a]
    U = np.zeros((3, 3), complex)
    U[a, 0] = 1
    U[b, 1], U[c, 1] = np.cos(theta), np.sin(theta) * np.exp(1j * phi)
    U[b, 2], U[c, 2] = -np.sin(theta) * np.exp(-1j * phi), np.cos(theta)
    U = U[:, perm] * phases
    return U


def random_unitary(rng):
    Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    return Q * (np.diag(R) / abs(np.diag(R)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--trials', type=int, default=20000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--out', default=os.path.join(HERE, 'logs', 'rules_test.json'))
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    P = a.P
    clauses, pool, info = M.build(P, 3, coinc=True, card=False, q6=True)
    fam = [(cl, t) for cl, t in zip(clauses, info['tags']) if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6')]
    name = {}
    for key, vid in pool.obj2id.items():
        name[vid] = key
    cross = info['cross']
    angles = [0.0, np.pi / 4, np.pi / 3, np.pi / 6, np.arctan(np.sqrt(2)), np.pi / 2]
    phis = [0.0, np.pi / 2, 2 * np.pi / 3]
    viol = Counter()
    exercised = Counter()
    stats = Counter()
    for tr in range(a.trials):
        kind = rng.integers(4)
        if kind == 0:
            k = np.exp(rng.normal(size=3))
        elif kind == 1:
            k = np.array([1.0, 1.0, np.exp(rng.normal())])
        elif kind == 2:
            k = np.array([1.0, 2.0, 4.0])
        else:
            k = np.ones(3)
        Kmh = np.diag(1 / np.sqrt(k))
        Us = []
        for x in range(P):
            r = rng.random()
            if r < 0.75:
                U = plane_unitary(int(rng.integers(3)), angles[rng.integers(len(angles))],
                                  phis[rng.integers(len(phis))], list(rng.permutation(3)),
                                  np.exp(1j * rng.uniform(0, 2 * np.pi, 3)))
            elif r < 0.9 and x > 0:
                U = Us[int(rng.integers(x))][:, list(rng.permutation(3))].copy()     # duplicate setting
            else:
                U = random_unitary(rng)
            Us.append(U)
        X = {(x, i): Kmh @ Us[x][:, i] for x in range(P) for i in range(3)}
        for v in X:
            X[v] = X[v] / np.linalg.norm(X[v])
        val = {}
        tol = 1e-9
        for u, v in cross:
            ip = abs(np.vdot(X[u], X[v]))
            val[pool.id(('e', u, v))] = ip < tol
            val[pool.id(('c', u, v))] = abs(ip - 1) < tol
            stats['e'] += ip < tol
            stats['c'] += abs(ip - 1) < tol
            assert ip < tol or ip > 1e-6, 'ambiguous relation'
        for cl, t in fam:
            neg_true = all(val[-l] for l in cl if l < 0)        # all premises hold
            if neg_true:
                exercised[t] += 1
            sat = any((val[l] if l > 0 else not val[-l]) for l in cl)
            if not sat:
                viol[t] += 1
        # sanity: same-setting vectors are K-orthogonal
    res = {"trials": a.trials, "P": P, "violations": {k: int(v) for k, v in viol.items()}, "premises_exercised": {k: int(v) for k, v in exercised.items()},
           "true_relations_seen": {k: int(v) for k, v in stats.items()}, "seed": a.seed, "families": dict(Counter(t for _, t in fam))}
    print(json.dumps(res))
    json.dump(res, open(a.out, 'w'), indent=1)
    return 1 if viol else 0


if __name__ == '__main__':
    sys.exit(main())
