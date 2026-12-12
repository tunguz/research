#!/usr/bin/env python3
"""Soundness control for my_closure.py: on REALIZABLE configurations the closure must never derive a
contradiction, and every derived REL/PROP fact must hold numerically.

Families:
  (a) random G (Schmidt rank 3) with settings built to carry forced G-orthogonalities
      (phi_{x,0} G-orthogonal to two earlier vectors, phi_{x,1} to one more);
  (b) G = I with the real 'Cabello analogue' bases (standard basis + sign copies of
      (1/3)[[1,2,2],[2,1,-2],[2,-2,1]]), which carry many orthogonalities and shared rays.
"""
import itertools
import json
import sys

import numpy as np

import my_closure as MC


def edges_of(U, G, P, tol=1e-9):
    E = []
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                if abs(np.conj(U[x][:, i]) @ G @ U[y][:, j]) < tol:
                    E.append(((x, i), (y, j)))
    return E


def check_facts(U, G, P, REL, PROP, tol=1e-6):
    K = np.linalg.inv(G)
    lam = np.sqrt(np.diag(G))
    s = {(x, i): lam * np.conj(U[x][:, i]) for x in range(P) for i in range(3)}
    bad = 0
    for (a, b), ms in REL.items():
        for m in ms:
            Km = np.linalg.matrix_power(K, m) if m >= 0 else np.linalg.matrix_power(G, -m)
            v = np.conj(s[a]) @ Km @ s[b]
            scale = np.linalg.norm(s[a]) * np.linalg.norm(s[b]) * np.linalg.norm(Km, 2)
            if abs(v) > tol * scale:
                bad += 1
    for (a, b), ks in PROP.items():
        for k in ks:
            Kk = np.linalg.matrix_power(K, k) if k >= 0 else np.linalg.matrix_power(G, -k)
            w = Kk @ s[b]
            M = np.stack([s[a], w])
            sv = np.linalg.svd(M, compute_uv=False)
            if sv[1] > tol * sv[0]:
                bad += 1
    return bad


def unit(v):
    return v / np.linalg.norm(v)


def random_config(P, rng):
    g = np.exp(rng.uniform(-2, 2, size=3))
    G = np.diag(g)
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    U = [Q]
    for x in range(1, P):
        prev = [U[y][:, i] for y in range(x) for i in range(3)]
        idx = rng.choice(len(prev), size=3, replace=False)
        p, q, r = prev[idx[0]], prev[idx[1]], prev[idx[2]]
        f0 = unit(np.linalg.inv(G) @ np.conj(np.cross(p, q)))
        f1 = unit(np.conj(np.cross(f0, G @ r)))
        f2 = unit(np.conj(np.cross(f0, f1)))
        U.append(np.stack([f0, f1, f2], axis=1))
    return U, G


def main():
    rng = np.random.default_rng(2026)
    n_inst = 0
    n_edges = []
    contradictions = 0
    bad_facts = 0
    skipped = 0
    for trial in range(300):
        P = 4
        U, G = random_config(P, rng)
        # sanity: unitary (skip numerically degenerate draws, logged)
        if not all(np.allclose(Ux.conj().T @ Ux, np.eye(3), atol=1e-8) for Ux in U):
            skipped += 1
            continue
        E = edges_of(U, G, P)
        c, rounds, REL, PROP = MC.closure(E, P, 4, use_eigroot=True, use_basis=True)
        n_inst += 1
        n_edges.append(len(E))
        if c:
            contradictions += 1
        bad_facts += check_facts(U, G, P, REL, PROP)
    # family (b): real Peres-type bases (shared rays allowed), G = I and random diagonal G
    r2 = np.sqrt(2.0)
    raw = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[1, 1, 0], [1, -1, 0], [0, 0, 1]],
        [[1, 0, 1], [1, 0, -1], [0, 1, 0]],
        [[0, 1, 1], [0, 1, -1], [1, 0, 0]],
        [[1, 1, r2], [1, 1, -r2], [1, -1, 0]],
        [[1, r2, 1], [1, -r2, 1], [1, 0, -1]],
    ]
    bases = []
    for b in raw:
        cols = [np.array(v, dtype=float) / np.linalg.norm(v) for v in b]
        Bm = np.stack(cols, axis=1)
        assert np.allclose(Bm.T @ Bm, np.eye(3))
        bases.append(Bm.astype(complex))
    fam_b = []
    for choice in itertools.permutations(range(len(bases)), 4):
        for gi in range(3):
            if gi == 0:
                G = np.eye(3)
            else:
                G = np.diag(np.exp(rng.uniform(-2, 2, size=3)))
            U = [bases[k] for k in choice]
            E = edges_of(U, G, 4)
            c, rounds, REL, PROP = MC.closure(E, 4, 4, use_eigroot=True, use_basis=True)
            bf = check_facts(U, G, 4, REL, PROP)
            fam_b.append({'choice': choice, 'G': gi, 'edges': len(E), 'contradiction': bool(c), 'bad_facts': bf})
            contradictions += bool(c)
            bad_facts += bf
    out = {'random_instances': n_inst, 'skipped_degenerate_draws': skipped, 'edges_min_max': [min(n_edges), max(n_edges)],
           'family_b_instances': len(fam_b), 'family_b_edges': sorted({r['edges'] for r in fam_b}),
           'contradictions_on_realizable': contradictions, 'false_facts': bad_facts}
    print(out)
    json.dump(out, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
