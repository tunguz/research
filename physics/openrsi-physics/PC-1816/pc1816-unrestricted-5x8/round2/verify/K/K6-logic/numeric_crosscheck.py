#!/usr/bin/env python3
"""K6 verification, numerical companion (independent implementation, not track code).

Frames come from actual rank-one POVMs (random isometries V: C^3 -> C^K) through the Born-rule
map u_a = D^1/2 conj(alpha_a); overlaps r_a(n) = |e(n)^+ u_a|^2/|u_a|^2 are computed directly
(no use of the Bloch identity P1), so sign/conjugation conventions of the symbolic identities
are tested against real frames.  Checks:
  (a) averaging: max_a r_a(n) >= a(n) = (S + Delta n_z)/(2T) at every grid point
  (b) bad-set measure of every rule <= its bound (grid estimate; grid error ~ 1/N)
  (c) the frames E (rule symH) and E' (rule asymF at s1 = s2) attain their bounds
Writes results/numeric_crosscheck.json.  Single process.
"""
import json
import os
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'numeric_crosscheck.json')
rng = np.random.default_rng(20261207)


def grid(N, hemi):
    k = np.arange(N)
    z = (k + 0.5) / N if hemi else -1 + (2 * k + 1) / N
    ph = np.pi * (3 - np.sqrt(5)) * k
    psi = np.arccos(z)
    return psi, ph, z


def rays(psi, ph):
    return np.stack([np.cos(psi / 2), np.exp(1j * ph) * np.sin(psi / 2), 0 * psi], axis=1)


def bound(rule, s):
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    Q = S + 2 * Dl - Dl * (s3 - Dl) / T
    return {'symH': s3 / s1, 'symF': (s3 + Dl) / (2 * s1), 'asymH': 2 * s3 / s1,
            'asymF': (s1 - s2 + s3) / s1, 'pdF': 2 * (s3 + Dl) / Q, 'pdH': 4 * s3 / Q}[rule]


def theta(rule, s, z):
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    return {'symH': 0.5 + 0 * z, 'symF': 0.5 + 0 * z, 'asymH': 1 - S / (2 * T) + 0 * z,
            'asymF': 1 - s2 / T + 0 * z, 'pdF': 1 - (S + Dl * z) / (2 * T),
            'pdH': 1 - (S + Dl * z) / (2 * T)}[rule]


def frame_from_povm(V, s):
    # alpha_a = V[a,:]^dagger (column); u_a = D^1/2 conj(alpha_a) = D^1/2 V[a,:]^T
    return (np.sqrt(s)[None, :] * V)  # rows u_a


def overlaps(U, E):
    nrm = np.sum(np.abs(U) ** 2, axis=1)
    keep = nrm > 1e-14
    U = U[keep]; nrm = nrm[keep]
    ov = np.abs(np.conj(E) @ U.T) ** 2  # |e^+ u|^2
    return ov / nrm[None, :]


def random_isometry(K):
    Z = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
    Qm, _ = np.linalg.qr(Z)
    return Qm[:, :3]


N = 120000
G = {}
for hemi in (True, False):
    psi, ph, z = grid(N, hemi)
    G[hemi] = (rays(psi, ph), z)

spectra = [(1, 0.9, 0.1), (1, 17 / 19, 2 / 19), (1, 1, 0.2), (1, 0.6, 0.45), (1, 0.97, 0.05), (1, 0.8, 0.3)]
rules = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')
t0 = time.time()
out = {'N_grid': N, 'random': [], 'extremal': {}, 'averaging_min_margin': None}
worst_ratio = {r: 0.0 for r in rules}
min_avg_margin = np.inf
for s in spectra:
    s = np.array(s, dtype=float)
    s1, s2, s3 = s
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    D = np.diag(s)
    for trial in range(60):
        K = int(rng.integers(3, 9))
        V = random_isometry(K)
        U = frame_from_povm(V, s)
        assert np.allclose(U.T @ np.conj(U), D, atol=1e-12)
        for hemi in (True, False):
            E, z = G[hemi]
            R = overlaps(U, E)
            a_n = (S + Dl * z) / (2 * T)
            min_avg_margin = min(min_avg_margin, float(np.min(R.max(axis=1) - a_n)))
            for r in rules:
                if (r.endswith('H')) != hemi:
                    continue
                th = theta(r, s, z)
                bad = np.all(R <= th[:, None], axis=1)
                mu = bad.mean()
                ratio = mu / bound(r, s)
                worst_ratio[r] = max(worst_ratio[r], ratio)
out['random'] = {'spectra': [list(map(float, s)) for s in spectra], 'frames_per_spectrum': 60,
                 'K_range': [3, 8], 'worst_measure_over_bound': worst_ratio}
out['averaging_min_margin'] = min_avg_margin

# extremal frames
for s in [(1, 0.9, 0.1), (1, 0.7, 0.05), (1, 17 / 19, 2 / 19)]:
    s = np.array(s); s1, s2, s3 = s
    U = np.array([[np.sqrt(s1 / 2), 0, np.sqrt(s3 / 2)], [np.sqrt(s1 / 2), 0, -np.sqrt(s3 / 2)], [0, np.sqrt(s2), 0]], dtype=complex)
    E, z = G[True]
    R = overlaps(U, E)
    mu = np.all(R <= 0.5, axis=1).mean()
    out['extremal']['E_symH_%s' % list(map(float, s))] = dict(measure=float(mu), bound=float(bound('symH', s)))
for s in [(1, 1, 0.2), (1, 1, 0.1), (1, 1, 0.5)]:
    s = np.array(s); s1, s2, s3 = s
    U = np.array([[np.sqrt(s1), 0, 0], [0, np.sqrt(s2 / 2), np.sqrt(s3 / 2)], [0, np.sqrt(s2 / 2), -np.sqrt(s3 / 2)]], dtype=complex)
    E, z = G[False]
    R = overlaps(U, E)
    for r in ('asymF', 'pdF'):
        mu = np.all(R <= theta(r, s, z)[:, None], axis=1).mean()
        out['extremal']["Ep_%s_%s" % (r, list(map(float, s)))] = dict(measure=float(mu), bound=float(bound(r, s)))
out['seconds'] = time.time() - t0
print(json.dumps(out, indent=1))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(out, open(OUT, 'w'), indent=1)
