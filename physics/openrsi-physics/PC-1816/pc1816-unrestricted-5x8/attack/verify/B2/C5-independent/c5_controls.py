#!/usr/bin/env python3
"""C5 controls for the verifier's own tools (c5_check_runs.py).

1. Soundness control of the independent closure: random REALIZABLE configurations (K random
   Hermitian PD, sometimes with repeated eigenvalues; four K-orthonormal settings built with planted
   Hermitian orthogonalities, eigenvectors of K and coincident rays) must never be refuted.  Edges are
   the cross-setting pairs with |u^* v| <= 1e-10 |u||v| (computed in floating point; planted zeros are
   exact up to rounding, generic pairs are far from zero).
2. Mutation control of the independent certificate checker: random single mutations of the 151
   archived certificates (power/shift changed, vertex changed, premise changed, contradiction
   pointer changed, one core edge removed) must be rejected (a mutation may occasionally still be a
   valid derivation; those are counted separately by re-validating them semantically is not
   attempted - we report the raw rejection rate).
"""
import copy
import json
import os
import random

import numpy as np

import c5_check_runs as A

HERE = os.path.dirname(os.path.abspath(__file__))


def rand_pd(rng, kind):
    if kind == 'identity':
        return np.eye(3, dtype=complex)
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    if kind == 'degenerate':
        d = np.array([1.0, 1.0, rng.uniform(1.5, 6.0)])
    else:
        d = rng.uniform(0.2, 6.0, size=3)
    return Q @ np.diag(d) @ Q.conj().T


def perp2(p, q):
    """y with p^* y = 0 and q^* y = 0."""
    return np.cross(np.conj(p), np.conj(q))


def build_config(rng, K):
    w, U = np.linalg.eigh(K)
    Kh = U @ np.diag(w ** -0.5) @ U.conj().T
    vecs = {}
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    if rng.random() < 0.3:
        X = U.copy()                      # eigenbasis of K (K-orthogonal and orthogonal)
    else:
        X = Kh @ Q
    for i in range(3):
        vecs[(0, i)] = X[:, i]
    for x in range(1, 4):
        prev = list(vecs.values())
        r = rng.random()
        if r < 0.15:
            y0 = U[:, rng.integers(3)].copy()                        # eigenvector of K
        elif r < 0.25:
            y0 = prev[rng.integers(len(prev))].copy()                # coincident ray
        elif r < 0.65:
            i, j = rng.choice(len(prev), 2, replace=False)
            y0 = perp2(prev[i], prev[j])                             # perpendicular to two vertices
            if np.linalg.norm(y0) < 1e-6:
                y0 = rng.normal(size=3) + 1j * rng.normal(size=3)
        elif r < 0.9:
            p = prev[rng.integers(len(prev))]
            z = rng.normal(size=3) + 1j * rng.normal(size=3)
            y0 = perp2(p, z)                                         # perpendicular to one vertex
        else:
            y0 = rng.normal(size=3) + 1j * rng.normal(size=3)
        Ky0 = K @ y0
        if rng.random() < 0.7:
            p = prev[rng.integers(len(prev))]
            y1 = perp2(Ky0, p)                                       # K-perp to y0, perp to a vertex
            if np.linalg.norm(y1) < 1e-6:
                y1 = perp2(Ky0, rng.normal(size=3) + 1j * rng.normal(size=3))
        else:
            y1 = perp2(Ky0, rng.normal(size=3) + 1j * rng.normal(size=3))
        y2 = perp2(Ky0, K @ y1)
        for i, y in enumerate((y0, y1, y2)):
            vecs[(x, i)] = y / np.linalg.norm(y)
    # sanity: K-orthogonality within settings
    for x in range(4):
        for i in range(3):
            for j in range(i + 1, 3):
                a, b = vecs[(x, i)], vecs[(x, j)]
                assert abs(a.conj() @ K @ b) < 1e-9 * np.linalg.norm(K), (x, i, j)
    edges = set()
    keys = sorted(vecs)
    for a in keys:
        for b in keys:
            if a < b and a[0] != b[0]:
                if abs(vecs[a].conj() @ vecs[b]) <= 1e-10:
                    edges.add((a, b))
    return edges


def soundness(n=3000, seed=7):
    rng = np.random.default_rng(seed)
    refuted = []
    nedges = []
    nprop = []
    for t in range(n):
        kind = ['generic', 'degenerate', 'identity'][t % 3]
        K = rand_pd(rng, kind)
        E = build_config(rng, K)
        st = {}
        c = A.contradictory(E, stats=st)
        nedges.append(len(E))
        nprop.append(st.get('prop', -1))
        if c is not None:
            refuted.append({'trial': t, 'kind': kind, 'edges': sorted(E), 'contra': str(c)})
    return {'trials': n, 'refuted_realizable': len(refuted), 'examples': refuted[:3],
            'mean_edges': float(np.mean(nedges)), 'max_edges': int(max(nedges)),
            'trials_with_derived_PROP': int(sum(1 for p in nprop if p > 0)),
            'mean_derived_PROP': float(np.mean(nprop))}


def mutations(per_cert=4, seed=11):
    rng = random.Random(seed)
    certs = []
    for name, sp, cdir, _ in A.RUNS:
        st = json.load(open(sp))
        for k, info in enumerate(st['core_info']):
            certs.append((json.load(open(os.path.join(cdir, info['cert_file']))), A.norm_edges(st['cores'][k])))
    rejected = accepted = 0
    acc_examples = []
    kinds = {}
    for cert, core in certs:
        for _ in range(per_cert):
            c2 = copy.deepcopy(cert)
            core2 = set(core)
            kind = rng.choice(['power', 'vertex', 'premise', 'contra', 'edge'])
            nonbase = [f for f in c2['facts'] if f['rule'] not in ('setting', 'edge')]
            if kind == 'power':
                f = rng.choice(c2['facts'])
                key = 'm' if f['type'] == 'REL' else 'k'
                f[key] += rng.choice([-1, 1])
            elif kind == 'vertex':
                f = rng.choice(c2['facts'])
                key = rng.choice(['a', 'b'])
                old = tuple(f[key])
                new = old
                while new == old:
                    new = (rng.randrange(4), rng.randrange(3))
                f[key] = list(new)
            elif kind == 'premise':
                if not nonbase:
                    continue
                f = rng.choice(nonbase)
                i = rng.randrange(len(f['premises']))
                ids = [g['id'] for g in c2['facts'] if g['id'] < f['id'] and g['id'] != f['premises'][i]]
                if not ids:
                    continue
                f['premises'][i] = rng.choice(ids)
            elif kind == 'contra':
                ctr = c2['contradiction']
                keys = [k for k in ('prop', 'rel', 'fact') if k in ctr]
                key = rng.choice(keys)
                ids = [g['id'] for g in c2['facts'] if g['id'] != ctr[key]]
                ctr[key] = rng.choice(ids)
            else:
                e = rng.choice(sorted(core2))
                core2.discard(e)
            kinds[kind] = kinds.get(kind, 0) + 1
            try:
                A.check_cert(c2, core2)
                accepted += 1
                if len(acc_examples) < 5:
                    acc_examples.append(kind)
            except (AssertionError, KeyError, StopIteration, TypeError):
                rejected += 1
    return {'certificates': len(certs), 'mutations': rejected + accepted, 'rejected': rejected,
            'accepted': accepted, 'accepted_kinds': acc_examples, 'kinds': kinds}


def main():
    res = {'closure_soundness_control': soundness(), 'checker_mutation_control': mutations()}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(HERE, 'c5_controls.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
