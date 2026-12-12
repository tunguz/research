#!/usr/bin/env python3
"""Calibration of the verifier's closure (indep_closure.py).

1. Soundness: random numerically REALIZED configurations (random PD K, K-orthonormal settings built
   with many forced orthogonalities, K-power proportionalities and eigenvectors).  The closure must
   report no contradiction, and every fact it derives (cross orthogonality u^*v = 0, proportionality
   u ~ K^k v, eigenvector) must hold numerically in the realization.
2. Strength: B1's 55 combinatorial certificates (attack/exact/certify/certificates) must all be
   refuted by this closure (with the certificate's own distinct-ray flag).  On B1's 76 algebraic
   certificates the closure's verdict is recorded (informational).
Writes test_closure.json.
"""
import glob
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_closure import ClassClosure  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
CERTS = os.path.join(ROOT, 'attack', 'exact', 'certify', 'certificates')


def rand_unitary(rng):
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(A)
    return Q * (np.diag(R) / abs(np.diag(R)))


def rand_pd(rng, spread):
    Q = rand_unitary(rng)
    ev = np.exp(rng.uniform(-spread, spread, size=3))
    return Q @ np.diag(ev) @ Q.conj().T, Q, ev


def perp2(a, b):
    return np.conj(np.cross(a, b))


def knorm(u, K):
    return u / np.sqrt((u.conj() @ K @ u).real)


def mpow(K, k):
    w, Q = np.linalg.eigh(K)
    return Q @ np.diag(w ** k) @ Q.conj().T


def random_config(rng, P):
    K, Q, ev = rand_pd(rng, rng.choice([0.5, 1.5, 3.0]))
    Kh = mpow(K, -0.5)
    vecs = {}
    U = rand_unitary(rng)
    for i in range(3):
        vecs[(0, i)] = knorm(Kh @ U[:, i], K)
    for x in range(1, P):
        old = list(vecs.values())
        r = rng.random()
        if r < 0.45 and len(old) >= 2:
            a, b = rng.choice(len(old), 2, replace=False)
            u0 = perp2(old[a], old[b])
        elif r < 0.6:
            u0 = Q[:, rng.integers(3)].copy()                      # eigenvector of K
        elif r < 0.8:
            k = int(rng.choice([-2, -1, 1, 2]))
            u0 = mpow(K, k) @ old[rng.integers(len(old))]          # K-power of an old vector
        else:
            a = old[rng.integers(len(old))]
            z = rng.normal(size=3) + 1j * rng.normal(size=3)
            u0 = perp2(a, z)                                       # orthogonal to one old vector
        if np.linalg.norm(u0) < 1e-6:
            u0 = rng.normal(size=3) + 1j * rng.normal(size=3)
        u0 = knorm(u0, K)
        if rng.random() < 0.8:
            c = old[rng.integers(len(old))]
            u1 = perp2(K @ u0, c)
            if np.linalg.norm(u1) < 1e-6:
                u1 = perp2(K @ u0, rng.normal(size=3) + 1j * rng.normal(size=3))
        else:
            u1 = perp2(K @ u0, rng.normal(size=3) + 1j * rng.normal(size=3))
        u1 = knorm(u1, K)
        u2 = knorm(perp2(K @ u0, K @ u1), K)
        for i, u in enumerate([u0, u1, u2]):
            vecs[(x, i)] = u
    return K, vecs


def graph_of(vecs, tol=1e-9):
    V = sorted(vecs)
    edges, coinc = [], []
    for u, v in itertools.combinations(V, 2):
        if u[0] == v[0]:
            continue
        a, b = vecs[u], vecs[v]
        c = abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
        if c < tol:
            edges.append((u, v))
        if c > 1 - tol:
            coinc.append((u, v))
    return edges, coinc


def check_facts(cl, K, vecs, tol=1e-7):
    """Every derived fact must hold numerically."""
    bad = []
    for u, v in cl.derived_cross_orthogonal():
        a, b = vecs[u], vecs[v]
        if abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b)) > tol:
            bad.append(('orth', u, v))
    for u, w, k in cl.proportional_pairs():
        a = vecs[u]
        if k == 'any':
            b = vecs[w]
        else:
            b = mpow(K, k) @ vecs[w]
        c = abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
        if c < 1 - tol:
            bad.append(('prop', u, w, k))
    mem = cl.members()
    for r, lst in mem.items():
        if cl.eig[r]:
            for v, _ in lst:
                a = vecs[v]
                b = K @ a
                c = abs(a.conj() @ b) / (np.linalg.norm(a) * np.linalg.norm(b))
                if c < 1 - tol:
                    bad.append(('eig', v))
    return bad


def main():
    rng = np.random.default_rng(20261207)
    out = {'soundness': {}, 'b1_certificates': {}}
    n_tests, n_contra, n_badfact, n_dist, n_nodist = 0, 0, 0, 0, 0
    stats = {'merges': 0, 'eigen': 0, 'edges': 0}
    examples_bad = []
    for t in range(4000):
        P = int(rng.choice([3, 4, 5, 6]))
        K, vecs = random_config(rng, P)
        edges, coinc = graph_of(vecs)
        modes = [False] if coinc else [True, False]
        for distinct in modes:
            for extended in (False, True):
                cl = ClassClosure(P, edges, distinct, extended)
                c = cl.run()
                n_tests += 1
                if distinct:
                    n_dist += 1
                else:
                    n_nodist += 1
                stats['merges'] += cl.n_merges
                stats['eigen'] += cl.n_eigen
                stats['edges'] += len(edges)
                if c is not None:
                    n_contra += 1
                    if len(examples_bad) < 5:
                        examples_bad.append({'P': P, 'edges': [[list(u), list(v)] for u, v in edges],
                                             'distinct': distinct, 'contra': c})
                    continue
                bad = check_facts(cl, K, vecs)
                if bad:
                    n_badfact += 1
                    if len(examples_bad) < 5:
                        examples_bad.append({'P': P, 'bad': [list(map(str, b)) for b in bad[:5]]})
    out['soundness'] = {'closure_runs': n_tests, 'runs_distinct': n_dist, 'runs_no_distinct': n_nodist,
                        'false_contradictions': n_contra, 'runs_with_false_derived_fact': n_badfact,
                        'total_merges': stats['merges'], 'total_eigen_flags': stats['eigen'],
                        'total_edges': stats['edges'], 'examples_bad': examples_bad}
    print('soundness', out['soundness'], flush=True)

    res = {'combinatorial_refuted': 0, 'combinatorial_total': 0, 'combinatorial_missed': [],
           'algebraic_total': 0, 'algebraic_refuted_by_unbounded_closure': [],
           'algebraic_refuted_extended': []}
    for fn in sorted(glob.glob(os.path.join(CERTS, '*.json'))):
        d = json.load(open(fn))
        P = d['P']
        edges = [(tuple(u), tuple(v)) for u, v in d['edges']]
        name = os.path.basename(fn)
        if d['method'] == 'combinatorial':
            res['combinatorial_total'] += 1
            c = ClassClosure(P, edges, bool(d['assumptions']['distinct_rays'])).run()
            if c is not None:
                res['combinatorial_refuted'] += 1
            else:
                res['combinatorial_missed'].append(name)
        else:
            res['algebraic_total'] += 1
            c = ClassClosure(P, edges, False).run()
            if c is not None:
                res['algebraic_refuted_by_unbounded_closure'].append(name)
            c2 = ClassClosure(P, edges, False, True).run()
            if c2 is not None:
                res['algebraic_refuted_extended'].append(name)
    out['b1_certificates'] = res
    print('b1', {k: (v if not isinstance(v, list) else (len(v), v[:10])) for k, v in res.items()}, flush=True)
    json.dump(out, open(os.path.join(HERE, 'test_closure.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
