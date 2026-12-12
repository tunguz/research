#!/usr/bin/env python3
"""C7 stress test, part 3: the two ingredients of the proof of mu_H(B) <= s3/s1.

(a) exact (sympy): for w in C^2 with p = |w|^2 and Bloch vector h,
      w w^dag = (p/2)(I + h.sigma)   and   |c(n)^dag w|^2 = (p/2)(1 + n.h)  for the qubit ray c(n);
    hence for a frame resolving diag(s1,s2): sum p_i = s1+s2, sum p_i h_i = (s1-s2) z.
    Explicit frame: resolves diag(s1,s2,s3) and its bad set is {0 <= n_z <= s3/s1} (measure s3/s1, Archimedes).
(b) numerical sanity check of the bathtub lemma on non-frame sets: for any measurable B on S^2 and unit u,
      max_B n.u - mean_B n.u >= sigma(B)      (sigma = normalised sphere measure),
    on random unions/intersections of caps, bands and wedges, on a 10^6-point equal-area sphere grid.
Writes results/lemma_check.json.
"""
import json
import os
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'lemma_check.json')


def part_a():
    res = {}
    x1, y1, x2, y2 = sp.symbols('x1 y1 x2 y2', real=True)
    w1, w2 = x1 + sp.I * y1, x2 + sp.I * y2
    p = sp.expand(w1 * sp.conjugate(w1) + w2 * sp.conjugate(w2))
    ph = [sp.expand(2 * sp.re(sp.conjugate(w1) * w2)), sp.expand(2 * sp.im(sp.conjugate(w1) * w2)),
          sp.expand(w1 * sp.conjugate(w1) - w2 * sp.conjugate(w2))]
    sx = sp.Matrix([[0, 1], [1, 0]]); sy = sp.Matrix([[0, -sp.I], [sp.I, 0]]); sz = sp.Matrix([[1, 0], [0, -1]])
    W = sp.Matrix([w1, w2])
    lhs = W * W.H
    rhs = (p * sp.eye(2) + ph[0] * sx + ph[1] * sy + ph[2] * sz) / 2
    res['w_wdag_identity'] = bool(sp.simplify(sp.expand(lhs - rhs)) == sp.zeros(2, 2))
    th, phi = sp.symbols('theta phi', real=True)
    c = sp.Matrix([sp.cos(th / 2), sp.exp(sp.I * phi) * sp.sin(th / 2)])
    n = [sp.sin(th) * sp.cos(phi), sp.sin(th) * sp.sin(phi), sp.cos(th)]
    ov = sp.expand((c.H * W)[0] * sp.conjugate((c.H * W)[0]))
    target = (p + sum(ni * phi_ for ni, phi_ in zip(n, ph))) / 2
    res['overlap_identity'] = bool(sp.simplify(sp.expand(sp.expand_complex(ov - target))) == 0)
    s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
    V = sp.Matrix([[sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)], [sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)], [0, sp.sqrt(s2), 0]])
    res['explicit_frame_resolves_D'] = bool(sp.simplify(V.T * V - sp.diag(s1, s2, s3)) == sp.zeros(3, 3))
    # bad-set conditions of the explicit frame: rows 1,2: p = s1/2, h = +z, q = s3/2 -> good iff n_z > s3/s1;
    # row 3: p = s2, h = -z, q = 0 -> good iff n_z < 0 (never on the closed northern hemisphere except null set).
    nz = sp.symbols('n_z', nonnegative=True)
    res['explicit_rows_good_condition'] = [str(sp.simplify(s1 / 2 * nz - s3 / 2)) + ' > 0',
                                           str(sp.simplify(s2 * (-nz) - 0)) + ' > 0']
    # Archimedes: mu_H({0 <= n_z <= t}) = t for the normalised hemisphere measure (area 2 pi t / 2 pi)
    t = sp.symbols('t', positive=True)
    zz = sp.symbols('z')
    res['archimedes_band_measure'] = str(sp.integrate(2 * sp.pi, (zz, 0, t)) / (2 * sp.pi))
    return res


def sphere_grid(N):
    k = np.arange(N)
    z = -1 + (2 * k + 1) / N
    ph = np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(1 - z ** 2)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def part_b(rng, n_sets=300, n_dirs=200):
    G = sphere_grid(1000000)
    worst = np.inf
    worst_rel = np.inf
    for it in range(n_sets):
        kind = it % 3
        J = int(rng.integers(1, 6))
        H = rng.normal(size=(J, 3)); H /= np.linalg.norm(H, axis=1, keepdims=True)
        T = rng.uniform(-0.9, 0.9, size=J)
        if kind == 0:      # intersection of half-space caps
            mask = (G @ H.T <= T[None, :]).all(axis=1)
        elif kind == 1:    # union of caps
            mask = (G @ H.T >= np.abs(T)[None, :] ** 0.5).any(axis=1)
        else:              # union of bands
            mask = (np.abs(G @ H.T - T[None, :]) <= 0.05 + 0.2 * rng.random()).any(axis=1)
        if mask.sum() < 100:
            continue
        B = G[mask]
        sig = mask.mean()
        U = rng.normal(size=(n_dirs, 3)); U /= np.linalg.norm(U, axis=1, keepdims=True)
        P = B @ U.T
        slack = P.max(axis=0) - P.mean(axis=0) - sig
        worst = min(worst, float(slack.min()))
        worst_rel = min(worst_rel, float((slack / sig).min()))
    return dict(n_sets=n_sets, n_dirs=n_dirs, grid=1000000, min_slack=worst, min_slack_over_sigma=worst_rel,
                note='grid sup underestimates the true sup, so tiny negative slack (O(grid spacing ~ 3.5e-3)) is discretisation')


def main():
    rng = np.random.default_rng(99)
    out = dict(description=__doc__)
    out['a_exact_identities'] = part_a()
    print(out['a_exact_identities'], flush=True)
    out['b_bathtub_numeric'] = part_b(rng)
    print(out['b_bathtub_numeric'], flush=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
