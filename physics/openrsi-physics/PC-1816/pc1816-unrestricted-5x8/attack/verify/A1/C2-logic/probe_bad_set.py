#!/usr/bin/env python3
"""Independent numerical probe of the single-input step of condition (ii):
   mu_H(B) <= 2 r / s1,   B = {n in northern hemisphere : p_i n.h_i <= q_i for all i}.

Independent of the A1 code (no import of frames.py):
  * relaxed family used by the proof: any finite (p_i >= 0, unit h_i, q_i >= 0) with
    sum p_i (1,h_i) = (s1+s2, 0, 0, s1-s2) and sum q_i = r; it is parametrised by an arbitrary
    complex K x 2 matrix W0 normalised as W = W0 (Delta^1/2 M^-1/2)^T, M = W0^T conj(W0),
    so that sum_i w_i w_i^dag = diag(s1,s2) exactly; q = r softmax(t) (q_i -> 0 allowed).
    (The proof never uses the off-diagonal frame constraint, so this family contains all frames.)
  * hard evaluator: 1-D adaptive quadrature in z = n_z (Archimedes) of the exact azimuthal
    measure of the bad set (union of arcs computed in closed form) -- no grid.
  * optimiser: scipy differential evolution on a Monte-Carlo smoothed surrogate (random points,
    not the Fibonacci grid), seeded partly near the extremal frame; best member re-evaluated hard.
  * pointwise check of the displayed inequality  sum p_i|n.h_i| + (s1-s2) n_z <= 2 r  on B.
Label: numerical / negative search.  Writes results/probe_bad_set.json (checkpointed).
"""
import json
import os
import sys
import time
import numpy as np
from scipy.integrate import quad
from scipy.optimize import differential_evolution

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'probe_bad_set.json')


def frame_from_params(x, K, s):
    W0 = (x[:2 * K] + 1j * x[2 * K:4 * K]).reshape(K, 2)
    M = W0.T @ W0.conj()                                    # sum_i w0_i w0_i^dag
    ev, U = np.linalg.eigh(M)
    if ev.min() < 1e-10 * max(ev.max(), 1e-300):
        return None
    Mmh = U @ np.diag(ev ** -0.5) @ U.conj().T
    XT = np.diag(np.sqrt(s[:2])) @ Mmh
    W = W0 @ XT.T
    t = x[4 * K:5 * K]
    e = np.exp(t - t.max())
    q = s[2] * e / e.sum()
    p = np.sum(np.abs(W) ** 2, axis=1)
    w1, w2 = W[:, 0], W[:, 1]
    ph = np.stack([2 * np.real(w1 * np.conj(w2)), 2 * np.imag(np.conj(w1) * w2),
                   np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    return p, ph, q, W


def check_constraints(p, ph, q, s):
    return max(abs(p.sum() - (s[0] + s[1])), np.abs(ph.sum(0) - np.array([0, 0, s[0] - s[1]])).max(),
               abs(q.sum() - s[2]))


def bad_measure_quad(p, ph, q):
    """mu_H(B) by quadrature in z of the exact azimuthal measure; outcome i good iff ph_i.n > q_i."""
    def badfrac(z):
        rho = np.sqrt(max(0.0, 1 - z * z))
        arcs = []
        for pi_, v, qi in zip(p, ph, q):
            if pi_ <= 0:
                continue
            A = rho * np.hypot(v[0], v[1])
            Bc = qi - z * v[2]                    # good iff A cos(phi - phi_i) > Bc
            if A < 1e-300:
                if 0 > Bc:
                    return 0.0
                continue
            ratio = Bc / A
            if ratio >= 1:
                continue
            if ratio < -1:
                return 0.0
            c0 = np.arctan2(v[1], v[0])
            hw = np.arccos(ratio)
            arcs.append((c0 - hw, c0 + hw))
        if not arcs:
            return 1.0
        # union length on the circle: unroll each arc to [0, 2pi), splitting at 2pi
        segs = []
        for lo, hi in arcs:
            L = hi - lo
            a = lo % (2 * np.pi)
            if a + L <= 2 * np.pi:
                segs.append((a, a + L))
            else:
                segs.append((a, 2 * np.pi)); segs.append((0.0, a + L - 2 * np.pi))
        segs.sort()
        tot, cs, ce = 0.0, segs[0][0], segs[0][1]
        for a, bnd in segs[1:]:
            if a > ce:
                tot += ce - cs; cs, ce = a, bnd
            else:
                ce = max(ce, bnd)
        tot += ce - cs
        return max(0.0, 1.0 - tot / (2 * np.pi))
    val, err = quad(badfrac, 0.0, 1.0, limit=500, epsabs=1e-10, epsrel=1e-9)
    return val, err


def hemi_points(N, rng):
    z = rng.random(N)
    ph = 2 * np.pi * rng.random(N)
    r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def smooth_bad(x, K, s, P, tau):
    fr = frame_from_params(x, K, s)
    if fr is None:
        return 0.0
    p, ph, q, _ = fr
    marg = (P @ ph.T - q[None, :]) / (2 * (p + q)[None, :] + 1e-300)   # normalized overlap - 1/2
    m = marg.max(axis=1)
    return float(np.mean(1.0 / (1.0 + np.exp(np.clip(m / tau, -60, 60)))))


def extremal_seed(K, rng, jitter):
    Z = np.zeros((K, 2)); Z[0, 0] = 1.0; Z[1, 1] = 1.0
    Zi = np.zeros((K, 2))
    t = np.full(K, -7.0); t[0] = 7.0
    x = np.concatenate([Z.ravel(), Zi.ravel(), t])
    return np.clip(x + jitter * rng.normal(size=x.size), -8, 8)


def pointwise_check(rng, n_frames=1500, N=4000):
    worst = -np.inf
    nbad = 0
    for _ in range(n_frames):
        K = int(rng.integers(2, 8))
        r = 10 ** rng.uniform(-2.5, -0.3)
        s2 = rng.uniform(r, 1.0)
        s = np.array([1.0, s2, r])
        x = rng.normal(size=5 * K) * rng.uniform(0.3, 3)
        fr = frame_from_params(x, K, s)
        if fr is None:
            continue
        p, ph, q, _ = fr
        P = hemi_points(N, rng)
        good = ((P @ ph.T) > q[None, :]).any(axis=1)
        B = P[~good]
        if len(B) == 0:
            continue
        nbad += len(B)
        lhs = np.abs(B @ ph.T).sum(axis=1) + (s[0] - s[1]) * B[:, 2]
        worst = max(worst, float((lhs - 2 * r).max()))
    return dict(frames=n_frames, bad_points_tested=nbad, max_lhs_minus_2r=worst)


def main():
    quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'
    t0 = time.time()
    rng = np.random.default_rng(424242)
    out = {'label': 'numerical / negative search (relaxed family contains all frames)'}
    out['pointwise_inequality_on_B'] = pointwise_check(rng, n_frames=300 if quick else 1500)
    print('pointwise', out['pointwise_inequality_on_B'], flush=True)
    json.dump(out, open(OUT, 'w'), indent=1, default=float)
    # sanity: extremal frame b = r/s1 exactly (hard evaluator)
    s = np.array([1.0, 0.6, 0.05])
    p = np.array([s[0], s[1]]); ph = np.array([[0, 0, s[0]], [0, 0, -s[1]]]); q = np.array([s[2], 0.0])
    out['extremal_frame_check'] = dict(s=list(s), b=bad_measure_quad(p, ph, q)[0], r_over_s1=s[2] / s[0])
    print('extremal', out['extremal_frame_check'], flush=True)
    spectra = [[1.0, 1.0, 0.05], [1.0, 0.5, 0.05], [1.0, 0.9, 0.02], [1.0, 0.3, 0.1], [1.0, 1.0, 0.2],
               [1.0, 0.05, 0.04]]
    Ks = (2, 3, 4) if quick else (2, 3, 4, 5, 6)
    runs = []
    P = hemi_points(3000 if quick else 5000, np.random.default_rng(99))
    for s_raw in spectra:
        s = np.array(s_raw)
        r = s[2]
        for K in Ks:
            D = 5 * K
            bounds = [(-3, 3)] * (4 * K) + [(-8, 8)] * K
            pop = 15 * D
            init = rng.uniform(-3, 3, size=(pop, D))
            init[:, 4 * K:] = rng.uniform(-8, 8, size=(pop, K))
            for j in range(pop // 3):                       # one third seeded near the extremal frame
                init[j] = extremal_seed(K, rng, 0.05 + 0.5 * rng.random())
            best = None
            for tau in (2e-2, 4e-3):
                o = differential_evolution(lambda xx: -smooth_bad(xx, K, s, P, tau), bounds, init=init,
                                           maxiter=25 if quick else 70, tol=1e-10, seed=int(rng.integers(1e9)),
                                           polish=False, updating='immediate', workers=1)
                init = o.population if hasattr(o, 'population') else init
                best = o.x
            fr = frame_from_params(best, K, s)
            p, ph, q, _ = fr
            bq, berr = bad_measure_quad(p, ph, q)
            rec = dict(s=list(s), K=K, b_hard=bq, quad_err=berr, constraint_err=check_constraints(p, ph, q, s),
                       b_over_r_over_s1=bq / (r / s[0]), b_over_2r_over_s1=bq / (2 * r / s[0]))
            runs.append(rec)
            print('run', rec, round(time.time() - t0, 1), flush=True)
            out['adversarial_runs'] = runs
            out['max_b_over_2r_over_s1'] = max(d['b_over_2r_over_s1'] for d in runs)
            out['max_b_over_r_over_s1'] = max(d['b_over_r_over_s1'] for d in runs)
            json.dump(out, open(OUT, 'w'), indent=1, default=float)
    out['seconds'] = time.time() - t0
    json.dump(out, open(OUT, 'w'), indent=1, default=float)
    print('done', out['max_b_over_2r_over_s1'], out['max_b_over_r_over_s1'], out['seconds'], flush=True)


if __name__ == '__main__':
    main()
