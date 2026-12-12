#!/usr/bin/env python3
"""Adversarial check of claim C4 (comparison of the three spectral exclusions; areas).

Exclusion sets (a spectrum is EXCLUDED when the condition holds), written here
independently from the nonmax/README and followup/README texts:
  L    nonmax/README lemma: largest Schmidt probability g1 > 4 max(g2, g3), g = s^2
  (i)  followup: necessary s1 < s2 + s3      -> excluded iff s1 >= s2 + s3
  (ii) followup: necessary s1 <= 2 m s3      -> excluded iff s1 >  2 m s3
(s sorted decreasingly; coordinates (x, y) = (s2/s1, s3/s1) on T = {0 <= y <= x <= 1}).

Parts
  A  exact areas by exact-rational polygon clipping (Fractions), and symbolic in m (sympy)
  B  exact set relations on a rational grid (Fractions), using UNSORTED, rescaled spectra
     fed through the original spectral conditions (tests the (x, y) translation too)
  C  end-to-end Monte Carlo through the original conditions (vectorised) and through the
     track's own classify() (imported, main() not run), several seeds, with z-scores
  D  reproduction of the track's saved Monte Carlo numbers (its areas() with its seed)
  E  examples, exactly, for m = 13 and m = 15; incomparability witnesses for m = 2..200
Writes results/c4_checks.json (only inside this folder).
"""
import importlib.util
import json
import os
import random
from fractions import Fraction as F

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', '..', '..', 'state', 'inequalities', 'check_spectra.py')
SPECTRA_JSON = os.path.join(HERE, '..', '..', '..', 'state', 'inequalities', 'results', 'spectra.json')


# ----------------------------------------------------------------- conditions
def L_excl(s):
    g = sorted((v * v for v in s), reverse=True)
    return g[0] > 4 * max(g[1], g[2])


def i_excl(s):
    t = sorted(s, reverse=True)
    return t[0] >= t[1] + t[2]


def ii_excl(s, m):
    t = sorted(s, reverse=True)
    return t[0] > 2 * m * t[2]


# ----------------------------------------------------------------- part A
def clip(poly, a, b, c):
    """Keep a x + b y <= c (Sutherland-Hodgman, exact Fractions)."""
    out = []
    n = len(poly)
    for k in range(n):
        P, Q = poly[k], poly[(k + 1) % n]
        fP = a * P[0] + b * P[1] - c
        fQ = a * Q[0] + b * Q[1] - c
        if fP <= 0:
            out.append(P)
        if (fP < 0 < fQ) or (fQ < 0 < fP):
            t = fP / (fP - fQ)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return out


def area(poly):
    if len(poly) < 3:
        return F(0)
    s = F(0)
    for k in range(len(poly)):
        (x1, y1), (x2, y2) = poly[k], poly[(k + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


T = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1))]


def region(halfplanes):
    P = list(T)
    for hp in halfplanes:
        P = clip(P, *hp)
    return area(P)


def part_A(m):
    a = F(1, 2 * m)
    Lh, Lc = (1, 0, F(1, 2)), (-1, 0, -F(1, 2))      # x <= 1/2 ; complement x >= 1/2
    Ih, Ic = (1, 1, 1), (-1, -1, -1)                  # x+y <= 1 ; complement x+y >= 1
    IIh, IIc = (0, 1, a), (0, -1, -a)                 # y <= a   ; complement y >= a
    AT = area(T)
    regs = {
        'L': [Lh], 'i': [Ih], 'ii': [IIh],
        'L_minus_i': [Lh, Ic], 'i_minus_L': [Ih, Lc],
        'ii_minus_i': [IIh, Ic], 'i_minus_ii': [Ih, IIc],
        'ii_minus_L': [IIh, Lc], 'L_minus_ii': [Lh, IIc],
        'L_and_ii': [Lh, IIh], 'i_and_ii': [Ih, IIh],
        'corner_1mx_lt_y_lt_a': [IIh, Ic],   # s1-s2 < s3 < s1/(2m)  <=>  1-x < y < a
    }
    out = {k: area_frac for k, area_frac in ((k, region(v) / AT) for k, v in regs.items())}
    return {k: str(v) for k, v in out.items()}, out


def part_A_symbolic():
    x, y, m = sp.symbols('x y m', positive=True)
    a = 1 / (2 * m)
    AT = sp.Rational(1, 2)
    L = sp.integrate(sp.integrate(1, (y, 0, x)), (x, 0, sp.Rational(1, 2)))
    I = sp.integrate(sp.integrate(1, (x, y, 1 - y)), (y, 0, sp.Rational(1, 2)))
    II = sp.integrate(sp.integrate(1, (x, y, 1)), (y, 0, a))          # valid for a <= 1
    IImI = sp.integrate(sp.integrate(1, (x, 1 - y, 1)), (y, 0, a))    # valid for a <= 1/2
    res = {'L': sp.simplify(L / AT), 'i': sp.simplify(I / AT),
           'ii': sp.simplify(sp.expand(II / AT)), 'ii_minus_i': sp.simplify(IImI / AT)}
    return {k: str(v) for k, v in res.items()}, res


# ----------------------------------------------------------------- part B
def part_B(N, ms=(13, 14, 15), seed=11):
    rng = random.Random(seed)
    eps = F(1, 10 ** 4)
    ys = {F(q, N) for q in range(N + 1)}
    for m in ms:                                     # the (ii) threshold lines and their neighbours
        a = F(1, 2 * m)
        ys |= {a, a - eps, a + eps, a / 2}
    xs = set(ys) | {F(1, 2), F(1, 2) - eps, F(1, 2) + eps}
    xs |= {1 - y for y in ys} | {1 - y + eps for y in ys} | {1 - y - eps for y in ys}
    xs = {x for x in xs if 0 <= x <= 1}
    pts = {(x, y) for x in xs for y in ys if y <= x}
    stats = {}
    viol = {'L_not_i': [], 'diag_mismatch_off_half': [], 'diag_half_not_as_claimed': [],
            'offdiag_slice_without_gap': []}
    n_iL_offdiag = 0
    cnt = 0
    corner_mismatch = {m: 0 for m in ms}
    for (x, y) in sorted(pts):
        c = F(rng.randint(1, 97), rng.randint(1, 97))
        s = [c, c * x, c * y]
        rng.shuffle(s)                      # unsorted, rescaled input
        Lv, iv = L_excl(s), i_excl(s)
        cnt += 1
        if Lv and not iv:
            viol['L_not_i'].append((str(x), str(y)))
        if y < x and iv and not Lv:
            n_iL_offdiag += 1
        if y == x:
            if x == F(1, 2):
                if not (iv and not Lv):
                    viol['diag_half_not_as_claimed'].append((str(x), str(y)))
            elif Lv != iv:
                viol['diag_mismatch_off_half'].append((str(x), str(y)))
        for m in ms:
            iiv = ii_excl(s, m)
            a = F(1, 2 * m)
            corner = (1 - x < y) and (y < a)
            if (iiv and not iv) != corner:
                corner_mismatch[m] += 1
    # per-fibre statement: fix t = s3/s2 in [0,1); excluded s1/s2 by (i) is [1+t, inf), by L (2, inf)
    for k in range(0, 1001):
        t = F(k, 1000)
        r_i, r_L = 1 + t, F(2)
        gap = r_L - r_i                       # (i)-only interval [1+t, 2] has positive length iff t<1
        if (t < 1) != (gap > 0):
            viol['offdiag_slice_without_gap'].append(str(t))
    stats.update(points=cnt, i_not_L_points_with_y_lt_x=n_iL_offdiag,
                 corner_set_equal_ii_minus_i_mismatches={str(m): v for m, v in corner_mismatch.items()},
                 violations={k: v[:10] for k, v in viol.items()},
                 n_violations={k: len(v) for k, v in viol.items()})
    return stats


# ----------------------------------------------------------------- part C
def vec_conditions(S, m):
    S = -np.sort(-S, axis=1)
    g = S ** 2
    L = g[:, 0] > 4 * np.maximum(g[:, 1], g[:, 2])
    I = S[:, 0] >= S[:, 1] + S[:, 2]
    II = S[:, 0] > 2 * m * S[:, 2]
    return L, I, II


def part_C(exact_by_m, seeds=(101, 202, 303, 404), n_keep=2_000_000, mod=None):
    out = {}
    for seed in seeds:
        rng = np.random.default_rng(seed)
        # exact uniform on T: sort two uniforms (x = max, y = min) -> density 2 on T
        u = rng.random((n_keep, 2))
        x, y = u.max(axis=1), u.min(axis=1)
        c = rng.uniform(0.1, 10.0, n_keep)
        S = np.stack([c, c * x, c * y], axis=1)
        perm = np.argsort(rng.random((n_keep, 3)), axis=1)          # random unsorted order
        S = np.take_along_axis(S, perm, axis=1)
        for m in (13, 15):
            L, I, II = vec_conditions(S, m)
            est = {'L': L.mean(), 'i': I.mean(), 'ii': II.mean(),
                   'ii_minus_i': (II & ~I).mean(), 'L_minus_i': (L & ~I).mean(),
                   'i_minus_L': (I & ~L).mean()}
            z = {}
            for k, v in est.items():
                p = float(exact_by_m[m][k])
                se = np.sqrt(max(p * (1 - p), 1e-300) / n_keep)
                z[k] = (float(v) - p) / se if p > 0 else (0.0 if v == 0 else float('inf'))
            out['seed%d_m%d' % (seed, m)] = dict(n=n_keep, est={k: float(v) for k, v in est.items()},
                                                 z=z, max_abs_z=max(abs(t) for t in z.values()))
    # agreement of the track's classify() with the vectorised conditions on a subsample
    agree = None
    if mod is not None:
        rng = np.random.default_rng(7)
        u = rng.random((20000, 2))
        x, y = u.max(axis=1), u.min(axis=1)
        S = np.stack([np.ones_like(x), x, y], axis=1)
        S = np.take_along_axis(S, np.argsort(rng.random((20000, 3)), axis=1), axis=1)
        mism = 0
        for m in (13, 15):
            L, I, II = vec_conditions(S, m)
            for r in range(S.shape[0]):
                c = mod.classify(S[r], m)
                if (c['L'], c['i'], c['ii']) != (bool(L[r]), bool(I[r]), bool(II[r])):
                    mism += 1
        agree = dict(samples=20000 * 2, mismatches=mism)
    return out, agree


# ----------------------------------------------------------------- part D
def part_D(mod):
    res = {}
    saved = json.load(open(SPECTRA_JSON))
    for m in (13, 15):
        ex, mc = mod.areas(m)
        rng = np.random.default_rng(3)
        xx, yy = rng.random(2_000_000), rng.random(2_000_000)
        kept = int((yy <= xx).sum())
        mine = {k: float(v / 0.5) for k, v in mc.items()}
        savedmc = saved['areas_m%d' % m]['monte_carlo_fraction_of_T']
        savedex = saved['areas_m%d' % m]['exact_fraction_of_T']
        res['m%d' % m] = dict(kept_samples=kept,
                              mc_reproduced_bitwise=all(mine[k] == savedmc[k] for k in savedmc),
                              exact_saved_match=all(abs(ex[k] / 0.5 - savedex[k]) == 0 for k in savedex))
    return res


# ----------------------------------------------------------------- part E
def part_E():
    ex = {}
    pts = {'(1,1,1/30)': [F(1), F(1), F(1, 30)], '(1,0.3,0.3)': [F(1), F(3, 10), F(3, 10)],
           '(1,0.6,0.3)': [F(1), F(3, 5), F(3, 10)], '(2,1,1)': [F(2), F(1), F(1)],
           '(1,1,0)': [F(1), F(1), F(0)]}
    for m in (13, 15):
        for k, s in pts.items():
            ex['%s_m%d' % (k, m)] = dict(L=L_excl(s), i=i_excl(s), ii=ii_excl(s, m))
    # incomparability witnesses for every m in 2..200
    bad = []
    for m in range(2, 201):
        w1 = [F(1), F(1), F(1, 4 * m)]              # only (ii)
        w2 = [F(1), F(3, 10), F(3, 10)]             # L and (i), not (ii)  (needs 3/10 >= 1/(2m))
        w3 = [F(1), F(1, 2), F(1, 2)]               # (i) only (boundary), not L, not (ii)
        ok = (ii_excl(w1, m) and not i_excl(w1) and not L_excl(w1)
              and L_excl(w2) and i_excl(w2) and not ii_excl(w2, m)
              and i_excl(w3) and not ii_excl(w3, m))
        if not ok:
            bad.append(m)
    # m = 1 (not a game size, recorded for completeness): is L contained in (ii)?
    m1_L_subset_ii = all((not L_excl([F(1), F(p, 200), F(q, 200)])) or ii_excl([F(1), F(p, 200), F(q, 200)], 1)
                         for p in range(201) for q in range(p + 1))
    return ex, bad, m1_L_subset_ii


def load_track_module():
    spec = importlib.util.spec_from_file_location('track_check_spectra', SRC)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)       # top level defines functions only; main() is not called
    return mod


def main():
    out = {}
    exactA = {}
    for m in (13, 14, 15):
        strs, vals = part_A(m)
        out['A_exact_fractions_m%d' % m] = strs
        out['A_percent_m%d' % m] = {k: '%.4f%%' % (100 * float(v)) for k, v in vals.items()}
        exactA[m] = vals
    out['A_symbolic_in_m'] = part_A_symbolic()[0]
    out['B_rational_grid'] = part_B(N=120)        # step 1/120 plus the threshold lines 1/2, 1-y, 1/(2m) (+-1e-4)
    mod = load_track_module()
    out['C_monte_carlo'], out['C_track_classify_agreement'] = part_C(exactA, mod=mod)
    out['D_track_mc_reproduction'] = part_D(mod)
    ex, bad, m1 = part_E()
    out['E_examples_exact'] = ex
    out['E_incomparability_witness_failures_m2_200'] = bad
    out['E_m1_L_subset_ii_on_grid'] = m1
    with open(os.path.join(HERE, 'results', 'c4_checks.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
