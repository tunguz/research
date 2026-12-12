#!/usr/bin/env python3
"""K6: numeric sanity of the two non-symbolic ingredients the algebra rests on (label: numerical).
 (a) A1 setting: for |psi> = sum_i s_i |ii>, rank-one effects alpha alpha^dag (Alice), beta beta^dag (Bob):
     p(a,b) = |v_b^dag u_a|^2 with u_a = D^(1/2) conj(alpha_a), v_b = D^(1/2) beta_b, and sum u u^dag = sum v v^dag = D.
 (b) two-vector lemma: unit x, y, e with |e^dag x|^2 >= c, |e^dag y|^2 > 1-c  =>  |x^dag y| >= |x.e||e.y| - |x_perp||y_perp| > 0.
 (c) bathtub lemma on random sets B (unions of random caps) with f = alpha - kappa n.k >= 0 on B.
"""
import json
import os

os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(99)
out = {}

# (a)
worst = 0.0
for _ in range(500):
    s = np.sort(rng.random(3) + 0.01)[::-1]
    s = s / np.linalg.norm(s)                       # Schmidt amplitudes, sum s^2 = 1
    psi = np.zeros(9, complex)
    for i in range(3):
        psi[3 * i + i] = s[i]
    NA, NB = int(rng.integers(3, 7)), int(rng.integers(3, 7))
    QA, _ = np.linalg.qr(rng.normal(size=(NA, NA)) + 1j * rng.normal(size=(NA, NA)))
    QB, _ = np.linalg.qr(rng.normal(size=(NB, NB)) + 1j * rng.normal(size=(NB, NB)))
    alph = QA[:3, :]                                # columns alpha_a, sum alpha alpha^dag = I
    beta = QB[:3, :]
    U = np.diag(np.sqrt(s)) @ np.conj(alph)
    V = np.diag(np.sqrt(s)) @ beta
    worst = max(worst, np.abs(U @ U.conj().T - np.diag(s)).max(), np.abs(V @ V.conj().T - np.diag(s)).max())
    for a in range(NA):
        for b in range(NB):
            vec = np.kron(alph[:, a], beta[:, b])
            p_born = abs(np.vdot(vec, psi)) ** 2        # <psi|(aa^dag (x) bb^dag)|psi>
            p_frame = abs(np.vdot(V[:, b], U[:, a])) ** 2
            worst = max(worst, abs(p_born - p_frame))
out['A1_setting_max_err'] = worst
print('A1 setting: max |p_born - |v^dag u|^2| and frame errors:', worst)

# (b)
viol = 0
mins = []
for _ in range(200000 // 10):
    e = rng.normal(size=3) + 1j * rng.normal(size=3)
    e /= np.linalg.norm(e)
    c = rng.random()
    x = rng.normal(size=3) + 1j * rng.normal(size=3)
    x /= np.linalg.norm(x)
    y = rng.normal(size=3) + 1j * rng.normal(size=3)
    y /= np.linalg.norm(y)
    ax, ay = abs(np.vdot(e, x)) ** 2, abs(np.vdot(e, y)) ** 2
    if not (ax >= c and ay > 1 - c):
        continue
    lb = np.sqrt(ax * ay) - np.sqrt((1 - ax) * (1 - ay))
    if abs(np.vdot(x, y)) < lb - 1e-12 or lb <= 0:
        viol += 1
    mins.append(lb)
out['two_vector_lemma'] = dict(samples=len(mins), violations=viol, min_lower_bound=float(min(mins)))
print('two-vector lemma: samples', len(mins), 'violations', viol)

# (c) bathtub on random unions of caps, equal-area grid
Nz, Nph = 800, 400
z = -1 + 2 * (np.arange(Nz) + 0.5) / Nz
ph = 2 * np.pi * (np.arange(Nph) + 0.5) / Nph
Zg, Pg = np.meshgrid(z, ph, indexing='ij')
R = np.sqrt(1 - Zg ** 2)
P = np.stack([R * np.cos(Pg), R * np.sin(Pg), Zg], -1).reshape(-1, 3)
cell = 4 * np.pi / (Nz * Nph)
worst_ratio = 0.0
for _ in range(300):
    B = np.zeros(len(P), bool)
    for _c in range(int(rng.integers(1, 4))):
        u = rng.normal(size=3)
        u /= np.linalg.norm(u)
        B |= P @ u >= rng.uniform(-0.2, 0.95)
    k = rng.normal(size=3)
    k /= np.linalg.norm(k)
    kap = rng.uniform(0.1, 2)
    alpha = kap * (P[B] @ k).max()               # smallest alpha with f >= 0 on B
    f = alpha - kap * (P[B] @ k)
    A = B.sum() * cell
    lhs = f.sum() * cell
    rhs = kap * A ** 2 / (4 * np.pi)
    worst_ratio = max(worst_ratio, rhs / lhs if lhs > 0 else 0)
out['bathtub_random_sets'] = dict(trials=300, max_rhs_over_lhs=worst_ratio)
print('bathtub: max (kappa A^2/4pi) / int_B f =', worst_ratio)
json.dump(out, open(os.path.join(HERE, 'setting_check.json'), 'w'), indent=1)
