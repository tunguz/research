#!/usr/bin/env python3
"""Stress tests for condition (ii):  s1 <= 2 m s3  (README 'finite-input bound').

Notation: S = s1+s2, r = s3; for one input's filtered frame, outcome i has
p_i = |(v_i1,v_i2)|^2, unit Bloch vector h_i, q_i = |v_i3|^2.  For a qubit ray with
Bloch vector n in the northern hemisphere N, outcome i is 'good' iff p_i n.h_i > q_i
(normalized squared overlap with (c(n),0) > 1/2).  Bad set B = {n : no good outcome}.
README claims mu_N(B) <= 2r/s1 for every frame.

A. distribution facts on the equal-area hemisphere grid: n_z and |n.h| ~ U[0,1].
B. random frames (rank-one refinements of random POVMs) at many spectra: grid
   estimate of b versus the bound 2r/s1 (and versus r/s1).
C. adversarial maximisation of b over the complete structured family
   (qubit block from a K x 2 isometry, q_i = r softmax), smoothed objective,
   re-evaluated exactly on a fine grid.  Includes the explicit family with b = r/s1.
D. multi-input construction at spectra with s1 > 2 m s3 (incl. 1e-3 above the
   boundary): random + adversarially optimised frames (+ diagonal-phase rotations);
   a common grid ray must exist; verify pairwise inner products and Born-rule
   positivity of the resulting classical strategy.
Writes results/hemisphere.json (checkpointed after each part).
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import minimize
import frames as F

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'hemisphere.json')


def save(d):
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(d, open(OUT, 'w'), indent=1, default=float)


def part_A(grid):
    res = {}
    z = grid[:, 2]
    qs = np.linspace(0, 1, 101)
    res['nz_max_cdf_dev'] = float(np.max(np.abs(np.quantile(z, qs) - qs)))
    rng = np.random.default_rng(1)
    dev = 0.0
    for _ in range(50):
        h = rng.normal(size=3)
        h /= np.linalg.norm(h)
        a = np.abs(grid @ h)
        dev = max(dev, float(np.max(np.abs(np.quantile(a, qs) - qs))))
    res['abs_nh_max_cdf_dev_50_random_h'] = dev
    return res


def structured_frame(x, K, s):
    """Complete family for the bad-set problem: rows (w_i/sqrt2, +-sqrt(q_i/2))."""
    Z = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    Q, R = np.linalg.qr(Z)                       # K x 2 isometry: sum_i conj(Q_i)^T Q_i = I_2
    W = np.array([np.sqrt(s[0]), np.sqrt(s[1])])[None, :] * Q.conj()
    t = x[4 * K:5 * K]
    q = s[2] * np.exp(t - t.max()) / np.exp(t - t.max()).sum()
    rows = []
    for w, qi in zip(W, q):
        rows.append(np.concatenate([w, [np.sqrt(qi)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(qi)]]) / np.sqrt(2))
    V = np.array(rows)
    return V


def smooth_bad(V, grid, tau):
    p, ph, q = F.bloch_data(V)
    M = (grid @ ph.T - q[None, :]) / (2 * (p + q)[None, :])   # overlap - 1/2
    m = M.max(axis=1)
    return float(np.mean(1 / (1 + np.exp(np.clip(m / tau, -50, 50)))))


def extremal_frame(s):
    """h = +-z frame with all of q on the +z outcomes: bad set {n_z <= s3/s1}, b = s3/s1."""
    a, c = np.sqrt(s[0] / 2), np.sqrt(s[2] / 2)
    V = np.array([[a, 0, c], [a, 0, -c], [0, np.sqrt(s[1]), 0]], dtype=complex)
    assert np.allclose(V.T @ V.conj(), np.diag(s))
    return V


def part_B(rng, grid):
    worst = 0.0
    worst_rel = 0.0
    rows = []
    for it in range(400):
        r = 10 ** rng.uniform(-3, -0.5)
        s2 = rng.uniform(r, 1.0)
        s = np.array([1.0, s2, r])
        P = F.random_povm(int(rng.integers(2, 9)), rng, 2, 0.05)
        V = F.filtered_frame(P, s, 'B')[1]
        b = F.bad_measure(V, grid)
        worst = max(worst, b / (2 * r / s[0]))
        worst_rel = max(worst_rel, b / (r / s[0]))
    rows.append(dict(n=400, max_b_over_bound=worst, max_b_over_r_over_s1=worst_rel))
    return rows


def part_C(rng, grid_coarse, grid_fine, restarts=6, Ks=(2, 3, 4, 6)):
    out = []
    for s_raw in ([1.0, 1.0, 0.05], [1.0, 0.6, 0.05], [1.0, 0.2, 0.05], [1.0, 1.0, 0.15], [1.0, 0.9, 0.01]):
        s = np.array(s_raw)
        r = s[2]
        ext = F.bad_measure(extremal_frame(s), grid_fine)
        best_b, best_desc = ext, 'extremal h=+-z frame'
        best_opt, best_opt_desc = 0.0, None
        for K in Ks:
            for rs in range(restarts):
                if rs % 2 == 0:
                    x0 = rng.normal(size=5 * K)
                    tag = 'random'
                else:                      # seeded near the extremal frame
                    Z = np.zeros((K, 2)); Z[0, 0] = Z[1, 1] = 1.0
                    t = np.full(K, -5.0); t[0] = 5.0
                    x0 = np.concatenate([Z.ravel(), np.zeros(2 * K), t]) + 0.3 * rng.normal(size=5 * K)
                    tag = 'seeded'
                for tau in (2e-2, 5e-3, 1e-3):
                    o = minimize(lambda x: -smooth_bad(structured_frame(x, K, s), grid_coarse, tau),
                                 x0, method='Powell', options=dict(maxiter=4000, xtol=1e-6, ftol=1e-9))
                    x0 = o.x
                b = F.bad_measure(structured_frame(x0, K, s), grid_fine)
                if b > best_opt:
                    best_opt, best_opt_desc = b, 'K=%d restart %d (%s)' % (K, rs, tag)
                if b > best_b:
                    best_b, best_desc = b, 'optimised K=%d restart %d (%s)' % (K, rs, tag)
        rec = dict(s=list(s), r_over_s1=r / s[0], bound_2r_over_s1=2 * r / s[0], extremal_b=ext,
                   best_b=best_b, best_from=best_desc, best_b_over_r_over_s1=best_b / (r / s[0]),
                   best_b_over_bound=best_b / (2 * r / s[0]),
                   best_optimised_b=best_opt, best_optimised_from=best_opt_desc,
                   n_optimised_runs=len(Ks) * restarts)
        print('C', rec, flush=True)
        out.append(rec)
    return out


def povm_from_frame(V, s, party):
    Dmh = 1 / np.sqrt(s)
    eff = []
    for u in V:
        a = Dmh * u
        alpha = a.conj() if party == 'A' else a
        eff.append(np.outer(alpha, alpha.conj()))
    return eff


def part_D(rng, grid, adv_frames):
    recs = []
    for case in range(120):
        nX = int(rng.integers(2, 8))
        nY = int(rng.integers(2, 12))
        m = nX + nY
        s2 = rng.uniform(0.05, 1.0) if case % 3 else 1.0
        slack = [1e-3, 1e-2, 0.5, 3.0][case % 4]
        r = 1.0 / (2 * m * (1 + slack))          # s1 = 1 > 2 m r
        s = np.array([1.0, max(s2, r), r])
        frames_all = []
        for x in range(m):
            kind = rng.integers(3)
            if kind == 0:
                V = F.filtered_frame(F.random_povm(int(rng.integers(2, 9)), rng, 1), s, 'A' if x < nX else 'B')[1]
            elif kind == 1:
                V = extremal_frame(s)
            else:
                xbest, K = adv_frames[int(rng.integers(len(adv_frames)))]
                V = structured_frame(xbest, K, s)
            ph = np.exp(1j * rng.uniform(0, 2 * np.pi, size=3))   # D-preserving diagonal unitary
            V = V * ph[None, :]
            if s[0] == s[1]:                                      # extra U(2) freedom on the degenerate block
                U2 = F.random_isometry(2, 2, rng)
                V = np.concatenate([V[:, :2] @ U2.T, V[:, 2:]], axis=1)
            assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-10)
            frames_all.append(V)
        bads = [F.bad_measure(V, grid) for V in frames_all]
        sel, n, marg = F.select_hemisphere(frames_all, grid)
        assert sel is not None, ("construction failed", s, m, bads)
        inner = F.all_inner_min(frames_all, sel)
        assert inner > 0
        A = [povm_from_frame(V, s, 'A') for V in frames_all[:nX]]
        B = [povm_from_frame(V, s, 'B') for V in frames_all[nX:]]
        pmin = min(F.quantum_prob(s, A[x][sel[x]], B[y][sel[nX + y]]) for x in range(nX) for y in range(nY))
        assert pmin > 0
        recs.append(dict(m=m, s=list(s), slack=slack, sum_bad=sum(bads), max_bad=max(bads),
                         bound=2 * r, min_inner=inner, min_born=pmin, margin=marg))
    summary = dict(cases=len(recs), all_succeeded=True,
                   max_sum_bad=max(d['sum_bad'] for d in recs),
                   min_inner=min(d['min_inner'] for d in recs),
                   min_born=min(d['min_born'] for d in recs),
                   min_margin=min(d['margin'] for d in recs))
    return summary


def main():
    t0 = time.time()
    rng = np.random.default_rng(11)
    out = {}
    grid_fine = F.hemisphere_grid(400000)
    grid_mid = F.hemisphere_grid(60000)
    grid_coarse = F.hemisphere_grid(6000, rotate=0.3)
    out['A_distribution'] = part_A(grid_fine)
    print('A', out['A_distribution'], flush=True)
    save(out)
    out['B_random_frames'] = part_B(rng, grid_mid)
    print('B', out['B_random_frames'], flush=True)
    save(out)
    quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'
    out['C_adversarial_single_frame'] = part_C(rng, grid_coarse, grid_fine,
                                               restarts=2 if quick else 6,
                                               Ks=(2, 3) if quick else (2, 3, 4, 6))
    save(out)
    # adversarial frames for part D: re-optimise a few at a generic small-r spectrum
    adv = []
    s_ref = np.array([1.0, 0.7, 0.04])
    for K in (2, 3, 4):
        x0 = rng.normal(size=5 * K)
        for tau in (2e-2, 5e-3):
            o = minimize(lambda x: -smooth_bad(structured_frame(x, K, s_ref), grid_coarse, tau),
                         x0, method='Powell', options=dict(maxiter=3000))
            x0 = o.x
        adv.append((x0, K))
    out['D_multi_input'] = part_D(rng, grid_mid, adv)
    print('D', out['D_multi_input'], flush=True)
    out['seconds'] = time.time() - t0
    save(out)


if __name__ == '__main__':
    main()
