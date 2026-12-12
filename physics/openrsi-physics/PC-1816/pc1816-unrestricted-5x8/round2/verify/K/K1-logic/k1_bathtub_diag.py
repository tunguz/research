#!/usr/bin/env python3
"""Diagnostic (NUMERICAL): the N1 bathtub check had a worst relative slack of about -3.7e-3 on a 400k grid.
Re-generate the same N1 frames (same seed and draw order as k1_numeric.py part_N1), find the worst cases,
and recompute the bathtub inequality int_B d_i dA >= kappa_i A^2/(4pi) on much finer grids to show that the
deficit is grid error (it must shrink with resolution).  Also cross-check the exact latitude integrator
against fine grids on frames with nonempty bad sets (E' at Delta>0, rotated two-outcome frames at s1=s2).
Writes results/k1_bathtub_diag.json."""
import json
import os

import numpy as np

import k1_numeric as K

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'k1_bathtub_diag.json')


def bathtub_slacks(V, s, G):
    s1, s2, s3, S, Dl, T = K.spec(s)
    nz = G[:, 2]
    dA = 4 * np.pi / len(G)
    r = K.direct_r(V, G)
    theta = 1 - (S + Dl * nz) / (2 * T)
    bad = r.max(axis=1) <= theta
    p, ph, q = K.frame_data(V)
    kp = p > 1e-14
    pp, hh, qq = p[kp], ph[kp] / p[kp][:, None], q[kp]
    t = qq / pp
    alpha = (1 + t) * (2 - S / T) - 1
    beta = Dl * (1 + t) / T
    vec = hh + beta[:, None] * np.array([0, 0, 1.0])[None, :]
    kappa = np.linalg.norm(vec, axis=1)
    d = alpha[None, :] - G @ vec.T
    A = bad.sum() * dA
    out = []
    for i in range(len(pp)):
        lhs = float(np.sum(d[bad, i]) * dA)
        rhs = kappa[i] * A * A / (4 * np.pi)
        out.append(((lhs - rhs) / rhs if rhs > 1e-10 else 1.0, lhs, rhs))
    return out, A / (4 * np.pi), int(bad.sum())


def main():
    rng = np.random.default_rng(424242)
    G = K.fib_sphere(400000, rot=0.123)
    frames = []
    # replicate part_N1 draws exactly
    for it in range(160):
        u = rng.random()
        s3 = 10 ** rng.uniform(-2, -0.4)
        if u < 0.3:
            s2 = 1.0
        elif u < 0.6:
            s2 = 1.0 - rng.uniform(0, 1) * s3
        else:
            s2 = rng.uniform(s3, 1.0)
        s = np.array([1.0, s2, s3])
        party = 'A' if rng.random() < 0.5 else 'B'
        eff = K.basis_povm_with_e3(rng) if rng.random() < 0.15 else K.random_povm(rng)
        V = np.array([u_ for _, u_ in K.refine(eff, s, party)])
        sl, meas, npts = bathtub_slacks(V, s, G)
        frames.append((min(x[0] for x in sl), it, V, s, meas, npts))
    frames.sort(key=lambda z: z[0])
    res = {'worst_cases': []}
    for worst, it, V, s, meas, npts in frames[:4]:
        row = dict(frame_index=it, s=list(s), slack_400k=worst, bad_measure_400k=meas, bad_points_400k=npts)
        for N in (1600000, 3200000):
            Gf = K.fib_sphere(N, rot=0.5)
            sl, meas_f, npts_f = bathtub_slacks(V, s, Gf)
            row['slack_%d' % N] = min(x[0] for x in sl)
            row['bad_points_%d' % N] = npts_f
        row['exact_measure'] = K.exact_bad_measure_pdF(V, s, 200000)
        print(row, flush=True)
        res['worst_cases'].append(row)
    # integrator cross-check on frames with nonempty bad sets
    chk = []
    rng2 = np.random.default_rng(99)
    Gm = K.fib_sphere(2000000, rot=0.31)
    for sr in ([1.0, 0.9, 0.2], [1.0, 17 / 19, 2 / 19], [1.0, 0.7, 0.05]):
        s = np.array(sr)
        Ep = np.array([[np.sqrt(s[0]), 0, 0], [0, np.sqrt(s[1] / 2), np.sqrt(s[2] / 2)], [0, np.sqrt(s[1] / 2), -np.sqrt(s[2] / 2)]], dtype=complex)
        Ep = Ep * np.exp(1j * rng2.uniform(0, 2 * np.pi, 3))[None, :]
        S_, Dl_, T_ = s[0] + s[1], s[0] - s[1], s.sum()
        g = float(np.mean(K.direct_r(Ep, Gm).max(axis=1) <= 1 - (S_ + Dl_ * Gm[:, 2]) / (2 * T_)))
        chk.append(dict(s=sr, frame="E' (phased)", exact=K.exact_bad_measure_pdF(Ep, s, 200000), grid2M=g))
    s = np.array([1.0, 1.0, 0.15])
    for j in range(3):
        eff = K.adversarial_povm(s, rng2, 2)
        V = np.array([u_ for _, u_ in K.refine(eff, s, 'B')])
        S_, Dl_, T_ = s[0] + s[1], s[0] - s[1], s.sum()
        g = float(np.mean(K.direct_r(V, Gm).max(axis=1) <= 1 - (S_ + Dl_ * Gm[:, 2]) / (2 * T_)))
        chk.append(dict(s=list(s), frame='rotated two-direction frame', exact=K.exact_bad_measure_pdF(V, s, 200000),
                        grid2M=g, bound=K.bound_pdF(s)))
    for c in chk:
        print(c, flush=True)
    res['integrator_crosscheck'] = chk
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(res, open(OUT, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
