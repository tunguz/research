#!/usr/bin/env python3
"""C3: numerical soundness control (consistency check only, not a proof) for the rule system used by
the certificates, as implemented independently in c3_closure.saturate.

Random REALIZABLE configurations are built with planted structure (vectors orthogonal to two earlier
vectors, vectors in a setting's K-complement orthogonal to a third earlier vector, eigenbases of K, and
vectors K^n u for earlier u).  The actual orthogonality graph is read off numerically, the closure is
saturated, and then
   (1) no contradiction may be derived (the configuration exists), and
   (2) every derived REL{a,b}^m and PROP(a,b,k) must hold numerically in the configuration.
Any failure would show an unsound rule (or a numerical artefact, which would be reported).

usage: c3_numeric_soundness.py [--trials 2000] [--seed 7] [--L 3] [--json OUT]
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c3_closure import saturate  # noqa: E402


def rand_unitary(rng, n=3):
    z = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def herm_power(evals, U, n):
    return (U * evals ** n) @ U.conj().T


def null_vec(rows):
    """unit vector orthogonal (standard inner product) to the given rows (each a vector w, condition w^* x = 0)."""
    A = np.array([np.conj(w) for w in rows])
    _, s, vh = np.linalg.svd(A)
    return vh[-1].conj()


def build(rng, P):
    evals = np.exp(rng.uniform(-1.0, 1.0, size=3))
    if rng.random() < 0.25:                         # degenerate eigenvalue sometimes
        evals[1] = evals[0]
    U = rand_unitary(rng)
    K = herm_power(evals, U, 1)
    X = {}
    verts = []
    for x in range(P):
        mode = rng.random()
        if mode < 0.15:
            # eigenbasis of K (K-orthogonal and orthogonal)
            perm = rng.permutation(3)
            for i in range(3):
                X[(x, i)] = U[:, perm[i]] * np.exp(1j * rng.uniform(0, 2 * np.pi))
        else:
            # first vector
            r = rng.random()
            if verts and r < 0.5 and len(verts) >= 2:
                i1, i2 = rng.choice(len(verts), size=2, replace=False)
                v0 = null_vec([X[verts[i1]], X[verts[i2]]])
            elif verts and r < 0.7:
                u = X[verts[rng.integers(len(verts))]]
                n = int(rng.integers(-2, 3))
                v0 = herm_power(evals, U, n) @ u
            elif r < 0.8:
                v0 = U[:, rng.integers(3)].copy()
            else:
                v0 = rng.normal(size=3) + 1j * rng.normal(size=3)
            v0 = v0 / np.linalg.norm(v0)
            # second vector in K-complement of v0, optionally orthogonal to an earlier vector
            if verts and rng.random() < 0.6:
                u = X[verts[rng.integers(len(verts))]]
                v1 = null_vec([K @ v0, u])
            else:
                B = null_vec([K @ v0, rng.normal(size=3) + 1j * rng.normal(size=3)])
                v1 = B
            v1 = v1 / np.linalg.norm(v1)
            v2 = null_vec([K @ v0, K @ v1])
            vs = [v0, v1, v2]
            perm = rng.permutation(3)
            for i in range(3):
                X[(x, i)] = vs[perm[i]]
        for i in range(3):
            verts.append((x, i))
    return evals, U, K, X


def main(argv):
    trials = int(argv[argv.index('--trials') + 1]) if '--trials' in argv else 2000
    seed = int(argv[argv.index('--seed') + 1]) if '--seed' in argv else 7
    L = int(argv[argv.index('--L') + 1]) if '--L' in argv else 3
    outp = argv[argv.index('--json') + 1] if '--json' in argv else None
    rng = np.random.default_rng(seed)
    t0 = time.time()
    stats = {'trials': 0, 'contradictions': 0, 'rel_checked': 0, 'prop_checked': 0, 'rel_fail': 0,
             'prop_fail': 0, 'edges_total': 0, 'nontrivial_prop': 0, 'prop_cross_exponent_nonzero': 0,
             'self_prop': 0, 'skipped_ill_conditioned': 0, 'worst_rel_resid': 0.0, 'worst_prop_resid': 0.0}
    fails = []
    for t in range(trials):
        P = int(rng.integers(3, 6))
        evals, U, K, X = build(rng, P)
        # sanity: settings K-orthogonal, vectors nonzero, well conditioned
        okc = True
        for x in range(P):
            for i in range(3):
                for j in range(i + 1, 3):
                    a, b = X[(x, i)], X[(x, j)]
                    if abs(np.vdot(a, K @ b)) > 1e-10:
                        okc = False
            for i in range(3):
                if np.linalg.norm(X[(x, i)]) < 1e-8:
                    okc = False
        if not okc:
            stats['skipped_ill_conditioned'] += 1
            continue
        V = sorted(X)
        edges = []
        for a in range(len(V)):
            for b in range(a + 1, len(V)):
                u, v = V[a], V[b]
                if u[0] == v[0]:
                    continue
                c = abs(np.vdot(X[u], X[v])) / (np.linalg.norm(X[u]) * np.linalg.norm(X[v]))
                if c < 1e-9:
                    edges.append((u, v))
                elif c < 1e-5:
                    okc = False          # ambiguous near-orthogonality: skip trial
        if not okc:
            stats['skipped_ill_conditioned'] += 1
            continue
        stats['trials'] += 1
        stats['edges_total'] += len(edges)
        r = saturate(P, edges, L=L)
        if r['contradiction']:
            stats['contradictions'] += 1
            fails.append({'trial': t, 'what': 'contradiction', 'c': str(r['contradiction']), 'P': P,
                          'edges': [[list(u), list(v)] for u, v in edges]})
            continue
        for pr, ms in r['rel'].items():
            lst = sorted(pr)
            a, b = (lst[0], lst[0]) if len(lst) == 1 else (lst[0], lst[1])
            for m in ms:
                Km = herm_power(evals, U, m)
                w = Km @ X[b]
                res = abs(np.vdot(X[a], w)) / (np.linalg.norm(X[a]) * np.linalg.norm(w))
                stats['rel_checked'] += 1
                stats['worst_rel_resid'] = max(stats['worst_rel_resid'], res)
                if res > 1e-6:
                    stats['rel_fail'] += 1
                    fails.append({'trial': t, 'what': 'rel', 'a': a, 'b': b, 'm': m, 'res': res})
        for (a, b, k) in r['prop']:
            Kk = herm_power(evals, U, k)
            w = Kk @ X[b]
            # a parallel to w: |<a,w>| = |a||w|
            res = 1 - abs(np.vdot(X[a], w)) / (np.linalg.norm(X[a]) * np.linalg.norm(w))
            stats['prop_checked'] += 1
            if a != b:
                stats['nontrivial_prop'] += 1
                if k != 0:
                    stats['prop_cross_exponent_nonzero'] += 1
            else:
                stats['self_prop'] += 1
            stats['worst_prop_resid'] = max(stats['worst_prop_resid'], res)
            if res > 1e-6:
                stats['prop_fail'] += 1
                fails.append({'trial': t, 'what': 'prop', 'a': a, 'b': b, 'k': k, 'res': res})
    stats['seconds'] = round(time.time() - t0, 1)
    stats['L'] = L
    stats['seed'] = seed
    print(json.dumps(stats, indent=1))
    print(json.dumps({'failures': fails[:20]}, default=str))
    if outp:
        json.dump({'stats': stats, 'failures': fails[:200]}, open(outp, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main(sys.argv[1:])
