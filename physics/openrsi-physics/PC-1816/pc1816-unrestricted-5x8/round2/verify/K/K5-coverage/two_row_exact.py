#!/usr/bin/env python3
"""K5 audit: EXHAUSTIVE scan of the complete 2-row family with a closed-form bad-set area.

2-row frames (up to rotation about z): h1 = (sin a, 0, cos a), weight w1 = (1-mu^2)/(2(1-mu cos a)),
h2 = (mu z - w1 h1)/w2, mu = Delta/S; t1 = lam b/w1, t2 = (1-lam) b/w2, b = s3/S.  a in [0,pi], lam in [0,1].
Good set of row i = open cap {n.k_i > c_i}; bad area = 4pi - A1 - A2 + A12 with the closed-form area of the
intersection of two spherical caps.  Cross-checked against indep.exact_area_fraction (latitude integration).
Usage: two_row_exact.py label ...  -> results/two_row_exact.json
"""
import json
import os
import sys

import numpy as np
from scipy.optimize import minimize_scalar

import indep as I
from indep_search import SPECTRA


def cap(Kv, Cv):
    nk = np.linalg.norm(Kv)
    return Kv / nk, Cv / nk          # good iff n.k > c


def cap_area(c):
    c = min(1.0, max(-1.0, c))
    return 2 * np.pi * (1 - c)


def inter_area(k1, c1, k2, c2):
    """area of {n.k1 > c1} cap {n.k2 > c2}."""
    if c1 >= 1 or c2 >= 1:
        return 0.0
    if c1 <= -1:
        return cap_area(c2)
    if c2 <= -1:
        return cap_area(c1)
    r1, r2 = np.arccos(c1), np.arccos(c2)
    g = np.arccos(np.clip(k1 @ k2, -1, 1))
    if g >= r1 + r2:
        return 0.0
    if g <= abs(r1 - r2):
        return cap_area(c1 if r1 < r2 else c2)
    if r1 + r2 >= 2 * np.pi - g:      # caps cover the complement region: use inclusion-exclusion on complements
        # complement caps {n.k1 <= c1} = cap(-k1, -c1) etc.; both small; intersection of complements
        comp = inter_area(-k1, -c1, -k2, -c2) if (-c1 > -1 and -c2 > -1) else 0.0
        return cap_area(c1) + cap_area(c2) - (4 * np.pi - comp)
    cg, sg = np.cos(g), np.sin(g)
    A = np.arccos(np.clip((cg - c1 * c2) / (np.sin(r1) * np.sin(r2)), -1, 1))
    B = np.arccos(np.clip((c2 - cg * c1) / (sg * np.sin(r1)), -1, 1))
    C = np.arccos(np.clip((c1 - cg * c2) / (sg * np.sin(r2)), -1, 1))
    return 2 * (np.pi - A - c1 * B - c2 * C)


def two_row(s, a, lam):
    s1, s2, s3, S, Dl, T = I.spec(s)
    mu, b = Dl / S, s3 / S
    w1 = (1 - mu ** 2) / (2 * (1 - mu * np.cos(a)))
    w2 = 1 - w1
    h1 = np.array([np.sin(a), 0, np.cos(a)])
    h2 = (mu * np.array([0, 0, 1.0]) - w1 * h1) / w2
    h2 = h2 / np.linalg.norm(h2)
    h = np.stack([h1, h2])
    t = np.array([lam * b / w1, (1 - lam) * b / w2])
    p = S * np.array([w1, w2])
    return p, h, t


def bad_closed(s, h, t):
    Kv, Cv = I.planes(h, t, s)
    (k1, c1), (k2, c2) = cap(Kv[0], Cv[0]), cap(Kv[1], Cv[1])
    area = 4 * np.pi - cap_area(c1) - cap_area(c2) + inter_area(k1, c1, k2, c2)
    return area / (4 * np.pi)


def main():
    labs = sys.argv[1:]
    out = {}
    G = I.fib_grid(400000, 0.9)
    for lab in labs:
        s = np.array(SPECTRA[lab])
        bmax = max(I.band_zone(s, l) for l in np.linspace(0, 1, 4001))
        # validation of the closed form on random 2-row members
        rng = np.random.default_rng(5)
        val = []
        for _ in range(6):
            a, lam = rng.uniform(0, np.pi), rng.uniform(0, 1)
            p, h, t = two_row(s, a, lam)
            assert I.check_frame(p, h, t, s)
            val.append((bad_closed(s, h, t), I.exact_area_fraction(h, t, s, panels=150, order=10),
                        I.bad_fraction_grid(h, t, s, G)))
        vmax = max(abs(x - y) for x, y, _ in val)
        A = np.linspace(0, np.pi, 721)
        Lm = np.linspace(0, 1, 201)
        best = (-1, None, None)
        per_a = []
        for a in A:
            vals = [bad_closed(s, *two_row(s, a, l)[1:]) for l in Lm]
            j = int(np.argmax(vals))
            per_a.append(vals[j])
            if vals[j] > best[0]:
                best = (vals[j], a, Lm[j])
        # local refinement around the best grid point
        v0, a0, l0 = best
        from scipy.optimize import minimize
        o = minimize(lambda x: -bad_closed(s, *two_row(s, np.clip(x[0], 0, np.pi), np.clip(x[1], 0, 1))[1:]),
                     [a0, l0], method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-14))
        a1, l1 = np.clip(o.x[0], 0, np.pi), np.clip(o.x[1], 0, 1)
        v1 = bad_closed(s, *two_row(s, a1, l1)[1:])
        p, h, t = two_row(s, a1, l1)
        ex = I.exact_area_fraction(h, t, s)
        rec = dict(s=s.tolist(), band_max=bmax, closed_form_validation_max_abs_diff=vmax, validation=val,
                   grid_best=v0, grid_best_a=a0, grid_best_lam=l0, refined=v1, refined_a=a1, refined_lam=l1,
                   refined_exact_latitude=ex, refined_over_band=v1 / bmax,
                   per_a_profile_every_100=[(float(A[i]), float(per_a[i])) for i in range(0, len(A), 20)])
        out[lab] = rec
        print(lab, 'band_max %.9f  2-row max %.9f (a=%.5f lam=%.4f) exact-lat %.9f ratio %.6f  closedform-validation %.2e'
              % (bmax, v1, a1, l1, ex, v1 / bmax, vmax), flush=True)
        json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'two_row_exact.json'), 'w'),
                  indent=1, default=float)


if __name__ == '__main__':
    main()
