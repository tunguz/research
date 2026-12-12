#!/usr/bin/env python3
"""Positive control for the coincident-ray exact oracle (find_obstruction, distinct_rays=False).

Builds explicit realizable 5-setting configurations (Alice orthonormal bases phi, state metric
G = diag(1, s2^2, s3^2) inside the admissible region for m = 13, or G = I), deliberately rich in
G-orthogonalities AND in coincident rays across settings, reads off the realized G-adjacency
graph numerically (|phi_a^* G phi_b| < 1e-9, cross-setting pairs), and checks that the oracle
returns no obstruction (it must not, if it is sound when rays may coincide).  Also records how
often the distinct-ray mode reports a contradiction on the same (realizable, coincident) graphs.

Construction of setting y >= 1 (setting 0 is a random unitary or the eigenbasis of G):
  first vector : (coincide) a previous ray, or (perp2) G-orthogonal to two previous rays,
                 or (eig) a standard basis vector;
  second vector: orthogonal to the first and G-orthogonal to one previous ray (or coincide with
                 a previous ray orthogonal to the first vector if one exists);
  third vector : orthonormal completion.
Usage: python -B pc_oracle.py N SEED
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa: E402
import indep_mp  # noqa: E402


def perp(u, v):
    """Unit vector Hermitian-orthogonal to u and v (assumed independent)."""
    w = np.conj(np.cross(u, v))
    nrm = np.linalg.norm(w)
    if nrm < 1e-6:
        return None
    return w / nrm


def rand_state(rng, m=13):
    while True:
        s2 = rng.uniform(0.5, 1.0)
        s3 = rng.uniform(1.0 / (2 * m), s2)
        if s2 + s3 > 1.0 + 1e-3:
            return np.array([1.0, s2 * s2, s3 * s3])


def build(rng, P=5):
    mode = rng.integers(4)
    if mode == 0:
        g = np.ones(3)                                   # maximally entangled
    else:
        g = rand_state(rng)
    G = np.diag(g)
    rays = []                                            # list of (x, i, vec)
    if rng.random() < 0.4:
        B0 = np.eye(3, dtype=complex)
    else:
        B0, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    for i in range(3):
        rays.append((0, i, B0[:, i]))
    for y in range(1, P):
        prev = [r[2] for r in rays]
        v0 = None
        for _ in range(20):
            c = rng.random()
            if c < 0.35:
                v0 = prev[rng.integers(len(prev))].copy() * np.exp(1j * rng.uniform(0, 6.3))
            elif c < 0.85:
                a, b = rng.choice(len(prev), 2, replace=False)
                v0 = perp(G @ prev[a], G @ prev[b])
            else:
                v0 = np.eye(3, dtype=complex)[rng.integers(3)]
            if v0 is not None:
                break
        v1 = None
        for _ in range(20):
            c = rng.random()
            if c < 0.3:
                cand = [p for p in prev if abs(np.vdot(p, v0)) < 1e-12]
                if cand:
                    v1 = cand[rng.integers(len(cand))].copy()
                    break
            a = rng.integers(len(prev))
            v1 = perp(v0, G @ prev[a])
            if v1 is not None:
                break
        if v1 is None:
            w = rng.normal(size=3) + 1j * rng.normal(size=3)
            v1 = perp(v0, w)
        v2 = perp(v0, v1)
        Bm = np.stack([v0, v1, v2], axis=1)
        Bm = Bm[:, rng.permutation(3)]
        for i in range(3):
            rays.append((y, i, Bm[:, i]))
    return g, rays


def analyse(g, rays, P=5, tol=1e-9):
    G = np.diag(g)
    edges = []
    coinc = 0
    for p in range(len(rays)):
        for q in range(p + 1, len(rays)):
            x, i, u = rays[p]
            y, j, v = rays[q]
            if x == y:
                assert abs(np.vdot(u, v)) < 1e-9
                continue
            if abs(np.vdot(u, G @ v)) < tol:
                edges.append([[x, i], [y, j]])
            if 1 - abs(np.vdot(u, v)) ** 2 < 1e-9:
                coinc += 1
    # sanity: orthonormal bases
    for x in range(P):
        B = np.stack([r[2] for r in rays if r[0] == x], axis=1)
        assert np.allclose(B.conj().T @ B, np.eye(3), atol=1e-9)
    return edges, coinc


def main():
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(seed)
    stats = {'trials': 0, 'with_coincident_rays': 0, 'edges_hist': {}, 'astra_coincident_obstruction': 0,
             'indep_coincident_obstruction': 0, 'astra_distinct_obstruction': 0,
             'astra_distinct_obstruction_without_coincidence': 0, 'failures': []}
    for t in range(N):
        g, rays = build(rng)
        edges, coinc = analyse(g, rays)
        stats['trials'] += 1
        stats['with_coincident_rays'] += coinc > 0
        k = str(len(edges) // 5 * 5)
        stats['edges_hist'][k] = stats['edges_hist'].get(k, 0) + 1
        oc = find_obstruction(5, edges, 6, False)
        ic = indep_mp.contradiction(5, edges, 6, distinct=False)
        od = find_obstruction(5, edges, 6, True)
        stats['astra_coincident_obstruction'] += oc is not None
        stats['indep_coincident_obstruction'] += ic
        stats['astra_distinct_obstruction'] += od is not None
        if od is not None and coinc == 0:
            stats['astra_distinct_obstruction_without_coincidence'] += 1
        if oc is not None or ic or (od is not None and coinc == 0):
            stats['failures'].append({'t': t, 'g': g.tolist(), 'edges': edges, 'coinc': coinc,
                                      'astra_c': None if oc is None else str(oc), 'indep_c': ic,
                                      'astra_d': None if od is None else str(od)})
    print(json.dumps(stats, indent=1))
    json.dump(stats, open(os.path.join(HERE, f'pc_oracle_{seed}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
