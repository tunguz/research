#!/usr/bin/env python3
"""Soundness probe of the metric-power rule set (numerical, my own code).
Build structured REALIZABLE configurations of the coincident-ray model: random Hermitian PD K
(sometimes diagonal, sometimes with a degenerate eigenvalue), five K-orthogonal bases whose
vectors are chosen to be eigenvectors of K, copies of earlier rays (coincidences, also whole
duplicated settings), or Hermitian perpendiculars of earlier rays (to create many orthogonalities).
Read off E (|u^*v| <= 1e-9 |u||v|) and N (pairs not proportional), and run my closure with these
premises.  A contradiction would mean an unsound rule (or a bug).  Also counts how many configs
make the closure derive proportionalities (coverage of the perp / eigen / transfer rules).
usage: soundness_test.py OUT.json N_CONFIGS SEED"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import my_closure as MC  # noqa: E402


def hperp(u, v):
    return np.conj(np.cross(u, v))


def unit(v):
    return v / np.linalg.norm(v)


def rand_unitary(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    return Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))


def make(rng):
    U = np.eye(3, dtype=complex) if rng.random() < 0.3 else rand_unitary(rng)
    lam = rng.uniform(0.2, 3.0, size=3)
    if rng.random() < 0.15:
        lam[1] = lam[0]
    K = U @ np.diag(lam) @ U.conj().T
    vec = {}
    p_copy = [0.0, 0.1, 0.25][rng.integers(3)]
    p_dup = [0.0, 0.08][rng.integers(2)]
    for x in range(5):
        keys = list(vec)
        r = rng.random()
        if x > 0 and r < p_dup:                         # duplicate a whole setting
            y = rng.integers(0, x)
            perm = rng.permutation(3)
            for i in range(3):
                vec[(x, i)] = vec[(y, perm[i])] * np.exp(2j * np.pi * rng.random())
            continue
        for attempt in range(20):
            r = rng.random()
            if x > 0 and r < p_copy:
                X0 = vec[keys[rng.integers(len(keys))]] * (0.5 + rng.random())
            elif x > 0 and r < p_copy + 0.45 and len(keys) >= 2:
                a, b = rng.choice(len(keys), 2, replace=False)
                X0 = hperp(vec[keys[a]], vec[keys[b]])
            elif r < 0.85:
                X0 = U[:, rng.integers(3)].copy()
            else:
                X0 = rng.normal(size=3) + 1j * rng.normal(size=3)
            if np.linalg.norm(X0) < 1e-6:
                continue
            X0 = unit(X0)
            r = rng.random()
            if keys and r < 0.6:
                w = vec[keys[rng.integers(len(keys))]]
            elif r < 0.8:
                w = U[:, rng.integers(3)]               # tends to make X1 / X2 eigen-related
            else:
                w = rng.normal(size=3) + 1j * rng.normal(size=3)
            X1 = hperp(K @ X0, w)
            if np.linalg.norm(X1) < 1e-6:
                continue
            X1 = unit(X1)
            X2 = hperp(K @ X0, K @ X1)
            if np.linalg.norm(X2) < 1e-6:
                continue
            X2 = unit(X2)
            break
        else:
            return None
        trip = [X0, X1, X2]
        perm = rng.permutation(3)
        for i in range(3):
            vec[(x, i)] = trip[perm[i]]
    # sanity: K-orthogonality inside settings
    for x in range(5):
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = vec[(x, i)], vec[(x, j)]
                assert abs(u.conj() @ K @ v) < 1e-8 * np.linalg.norm(u) * np.linalg.norm(v)
    E, N, C = [], [], []
    V = sorted(vec)
    for ia, a in enumerate(V):
        for b in V[ia + 1:]:
            if a[0] == b[0]:
                continue
            u, v = vec[a], vec[b]
            ov = abs(u.conj() @ v) / (np.linalg.norm(u) * np.linalg.norm(v))
            if ov <= 1e-9:
                E.append((a, b))
            if ov >= 1 - 1e-9:
                C.append((a, b))
            elif ov < 1 - 1e-6:
                N.append((a, b))
            else:
                return None                            # ambiguous, skip
    return E, N, C


def main():
    out, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    t0 = time.time()
    stats = {'configs': 0, 'skipped': 0, 'contradictions': 0, 'with_props': 0, 'edges_hist': {},
             'coinc_configs': 0, 'max_edges': 0, 'max_props': 0, 'total_props': 0}
    bad = []
    while stats['configs'] < n:
        cfg = make(rng)
        if cfg is None:
            stats['skipped'] += 1
            continue
        E, N, C = cfg
        stats['configs'] += 1
        stats['coinc_configs'] += bool(C)
        ne = len(E)
        stats['edges_hist'][str(min(ne, 30))] = stats['edges_hist'].get(str(min(ne, 30)), 0) + 1
        stats['max_edges'] = max(stats['max_edges'], ne)
        r = MC.closure(5, E, N, 4)
        if r['contra']:
            stats['contradictions'] += 1
            if len(bad) < 20:
                bad.append({'E': E, 'N': N, 'C': C, 'contra': r['contra']})
        else:
            stats['with_props'] += r['n_prop'] > 0
            stats['max_props'] = max(stats['max_props'], r['n_prop'])
            stats['total_props'] += r['n_prop']
    stats['seconds'] = round(time.time() - t0, 1)
    json.dump({'stats': stats, 'bad': bad}, open(out, 'w'), indent=1, default=str)
    print(json.dumps(stats, indent=1), flush=True)


if __name__ == '__main__':
    main()
