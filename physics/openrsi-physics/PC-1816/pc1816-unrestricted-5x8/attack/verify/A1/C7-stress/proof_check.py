#!/usr/bin/env python3
"""C7 stress test, part 1: a short exact proof that the single-input bad set has
mu_H(B) <= s3/s1, checked step by step on many frames.

Setting (track A1 notation).  Filtered frame rows v_i in C^3 with sum v_i v_i^dag = D = diag(s1,s2,s3),
s1 >= s2 >= s3 >= 0.  w_i = (v_i1, v_i2), p_i = |w_i|^2, h_i = Bloch vector of w_i, q_i = |v_i3|^2.
Bad set B = {n in H : p_i n.h_i <= q_i for all i},  H = closed northern hemisphere {n_z >= 0}.
mu_H = normalised measure on H; sigma = normalised measure on S^2, so mu_H(B) = 2 sigma(B).

Proof.  Let m = (1/sigma(B)) int_B n dsigma and M_i = max_{n in B} n.h_i.
 (1) q_i >= p_i M_i                      [every n in B satisfies p_i n.h_i <= q_i]
 (2) M_i >= m.h_i + sigma(B)             [Archimedes: the push-forward of sigma|_B under n -> n.h_i has
                                          density <= 1/2 on [-1, M_i]; its mean is largest when the mass
                                          sigma(B) is packed on [M_i - 2 sigma(B), M_i]  (bathtub)]
 (3) m_z >= sigma(B)                     [same argument for n -> n_z, which lives on [0,1] since B is in H]
 Sum (1)+(2) over i with sum p_i = s1+s2, sum p_i h_i = (s1-s2) z, sum q_i = s3:
     s3 >= (s1+s2) sigma(B) + (s1-s2) m_z >= (s1+s2) sigma(B) + (s1-s2) sigma(B) = s1 mu_H(B).
 Equality throughout for the explicit frame {(sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0)}.

This script evaluates every quantity on an equal-area hemisphere grid (grid sup <= true sup, so step (2)
can only fail by O(grid spacing)); it reports the minimum slack of each step and the maximum of
b/(s3/s1).  Frames: random rank-1 refinements of random POVMs (both parties), the extremal frame,
small perturbations of it, U(2)-rotated extremal frames at s1 = s2, and random frames concentrated
near the extremal one.  Writes results/proof_check.json.
"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F  # noqa: E402  (unmodified copy of the track's frames.py)

OUT = os.path.join(HERE, 'results', 'proof_check.json')


def extremal_frame(s):
    a, c = np.sqrt(s[0] / 2), np.sqrt(s[2] / 2)
    return np.array([[a, 0, c], [a, 0, -c], [0, np.sqrt(s[1]), 0]], dtype=complex)


def perturb_frame(V, s, eps, rng, extra_rows=0):
    """Perturb a frame resolving D keeping sum v v^dag = D exactly (needs s3 > 0)."""
    Dh = np.sqrt(s)
    Y = V / Dh[None, :]                       # Y^T conj(Y) = I
    if extra_rows:
        Y = np.concatenate([Y, np.zeros((extra_rows, 3), dtype=complex)], axis=0)
    Y = Y + eps * (rng.normal(size=Y.shape) + 1j * rng.normal(size=Y.shape))
    Yc = Y.conj()                              # want Yc^dag Yc = I  <=> Y^T conj(Y) = I
    U, _, Wh = np.linalg.svd(Yc, full_matrices=False)
    Yc = U @ Wh
    Y = Yc.conj()
    V2 = Y * Dh[None, :]
    assert np.allclose(V2.T @ V2.conj(), np.diag(s), atol=1e-10)
    return V2


def rotate_block(V, U2):
    return np.concatenate([V[:, :2] @ U2.T, V[:, 2:]], axis=1)


def chain(V, s, grid):
    """All proof quantities on the grid. Returns dict of slacks (>= 0 expected, step 2 up to grid error)."""
    p, ph, q = F.bloch_data(V)
    keep = p > 1e-14
    M = grid @ ph.T - q[None, :]
    bad = (M.max(axis=1) <= 0)
    b = float(bad.mean())
    sig = b / 2
    res = dict(b=b, b_over_r=b / (s[2] / s[0]) if s[2] > 0 else (0.0 if b == 0 else np.inf))
    if b == 0:
        res.update(step1=0.0, step2=0.0, step3=0.0, sum_ineq=float(s[2]), final=float(s[2] - s[0] * b))
        return res
    G = grid[bad]
    m = G.mean(axis=0)
    h = ph[keep] / p[keep][:, None]
    proj = G @ h.T                             # |B| x K
    Mi = proj.max(axis=0)
    step1 = float(np.min(q[keep] - p[keep] * Mi))                    # exact on the grid
    step2 = float(np.min(Mi - (h @ m + sig)))                        # bathtub (grid error O(spacing))
    step3 = float(m[2] - sig)
    rhs = (s[0] + s[1]) * sig + (s[0] - s[1]) * m[2]
    res.update(step1=step1, step2=step2, step3=step3,
               sum_ineq=float(s[2] - rhs), final=float(s[2] - s[0] * b),
               moment_err=float(np.abs(ph.sum(axis=0) - np.array([0, 0, s[0] - s[1]])).max()
                                + abs(p.sum() - s[0] - s[1]) + abs(q.sum() - s[2])))
    return res


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261206)
    N = 400000
    grid = F.hemisphere_grid(N)
    spacing = np.sqrt(2 * np.pi / N)
    spectra = []
    for a in (1.0, 0.999, 0.99, 0.95, 0.9, 0.7, 0.4, 0.15):
        for c in (0.002, 0.01, 0.03, 1 / 13, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0):
            if c <= a + 1e-12:
                spectra.append(np.array([1.0, a, c]))
    agg = dict(n_frames=0, max_b_over_r=0.0, argmax=None, min_step1=np.inf, min_step2=np.inf,
               min_step3=np.inf, min_sum_ineq=np.inf, min_final=np.inf, max_moment_err=0.0)
    per_family = {}

    def record(fam, V, s):
        r = chain(V, s, grid)
        agg['n_frames'] += 1
        st = per_family.setdefault(fam, dict(n=0, max_b_over_r=0.0, min_step2=np.inf, min_final=np.inf))
        st['n'] += 1
        st['max_b_over_r'] = max(st['max_b_over_r'], r['b_over_r'])
        st['min_step2'] = min(st['min_step2'], r['step2'])
        st['min_final'] = min(st['min_final'], r['final'])
        if r['b_over_r'] > agg['max_b_over_r']:
            agg['max_b_over_r'] = r['b_over_r']
            agg['argmax'] = dict(family=fam, s=list(map(float, s)), b=r['b'])
        for k in ('step1', 'step2', 'step3', 'sum_ineq', 'final'):
            agg['min_' + k] = min(agg['min_' + k], r[k])
        agg['max_moment_err'] = max(agg['max_moment_err'], r.get('moment_err', 0.0))

    for s in spectra:
        Vext = extremal_frame(s)
        record('extremal', Vext, s)
        for _ in range(12):                   # random POVM frames, both parties
            P = F.random_povm(int(rng.integers(2, 10)), rng, int(rng.integers(1, 3)), 0.05)
            V = F.filtered_frame(P, s, 'A' if rng.random() < 0.5 else 'B')[1]
            record('random_povm', V, s)
        for eps in (1e-3, 1e-2, 5e-2, 0.2):  # perturbations of the extremal frame (+ extra outcomes)
            for _ in range(3):
                V = perturb_frame(Vext, s, eps, rng, extra_rows=int(rng.integers(0, 4)))
                record('perturbed_extremal', V, s)
        if s[0] == s[1]:                      # degenerate block: arbitrary U(2) rotations
            for _ in range(6):
                U2 = F.random_isometry(2, 2, rng)
                record('rotated_extremal_U2', rotate_block(Vext, U2), s)
        print('s=%s done, n=%d, max b/r so far %.6f, min step2 %.2e, min final %.2e (%.0fs)' % (
            s, agg['n_frames'], agg['max_b_over_r'], agg['min_step2'], agg['min_final'], time.time() - t0),
            flush=True)
    out = dict(description=__doc__, grid_points=N, grid_spacing=spacing, spectra=[list(map(float, s)) for s in spectra],
               aggregate=agg, per_family=per_family, seconds=time.time() - t0)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1, default=float)
    print(json.dumps(dict(aggregate=agg, per_family=per_family), indent=1, default=float))


if __name__ == '__main__':
    main()
