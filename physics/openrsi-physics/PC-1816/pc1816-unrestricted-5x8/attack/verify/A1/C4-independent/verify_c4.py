#!/usr/bin/env python3
"""Independent adversarial re-check of claim C4 (track A1, PC-1816).

Claim C4 (as relayed):
  The nonmax/README lemma (g1 > 4 max(g2,g3), i.e. s1 > 2 s2 for sorted s) is implied by
  (i) everywhere.  Its exclusion set is strictly smaller when s3 < s2 and coincides with
  (i)'s when s2 = s3, apart from the boundary s1 = 2 s2, which only (i) excludes.  (ii) is
  incomparable with both.  Exact area fractions in the triangle 0<=s3/s1<=s2/s1<=1:
  lemma 25%, (i) 50%, (ii) 7.54% (m=13) or 6.56% (m=15).  The part of (ii) outside (i) is
  0.148% or 0.111%: the near-rank-2 corner s1-s2 < s3 < s1/(2m).

Exclusion sets (a spectrum is EXCLUDED if it supports no pseudo-telepathy game):
  L   (nonmax/README sec. 4.4 lemma, literal): largest Schmidt probability g_max > 4 * (each other g)
  I   (followup (i) is the necessary condition s1 < s2+s3): excluded iff s1 >= s2 + s3   (sorted)
  II  (followup (ii) is the necessary condition s1 <= 2 m s3): excluded iff s1 > 2 m s3 (sorted)

Everything here is written from scratch (no code from attack/state/inequalities is used).
Methods:
  A. exact rational polygon clipping (Sutherland-Hodgman with Fractions) + shoelace areas
  B. exact horizontal slicing: piecewise-linear slice length integrated exactly by the
     trapezoid rule between all breakpoints (structurally different from A)
  C. exact integer-lattice enumeration of the triangle (all thresholds lie on the lattice,
     so every boundary point is classified exactly) -> pointwise set relations + Riemann sums
  D. exhaustive exact check over all unsorted integer amplitude triples in [0, R]^3
     (literal lemma predicate with g = s^2, no sorting assumption)
  E. scrambled-Sobol quasi-Monte Carlo (different method/seeds than the track's numpy MC)
  F. exact rational witnesses for every strict-containment / incomparability statement
  G. symbolic (sympy) certificates for the inclusions and the ray-wise comparison
Writes results/verify_c4.json.
"""
import json
import os
import re
import sys
import time
from fractions import Fraction as Fr

import numpy as np
import sympy as sp
from scipy.stats import qmc

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))   # pc1816-unrestricted-5x8
NONMAX_README = os.path.join(ROOT, 'nonmax', 'README.md')
FOLLOWUP_README = os.path.join(ROOT, 'followup', 'README.md')

MS = (13, 15)
CLAIMED_PCT = {  # as printed in the claim (rounded)
    'L': 25.0, 'I': 50.0, ('II', 13): 7.54, ('II', 15): 6.56,
    ('II_minus_I', 13): 0.148, ('II_minus_I', 15): 0.111,
}


# ----------------------------------------------------------------------------------
# 0. read the statements in the inputs (text only)
# ----------------------------------------------------------------------------------
def read_statements():
    nm = open(NONMAX_README, encoding='utf-8').read()
    fu = open(FOLLOWUP_README, encoding='utf-8').read()
    out = {}
    m = re.search(r'largest Schmidt probability g₁ exceeds 4·max\(g₂, g₃\)', nm)
    out['nonmax_lemma_text_found'] = bool(m)
    k = nm.find('A lemma on unbalanced states')
    out['nonmax_lemma_excerpt'] = nm[k:k + 120] if k >= 0 else None
    out['nonmax_lemma_threshold_text_found'] = 'g₁/(g₁ + 2 max(g₂, g₃)) > 2/3' in nm
    out['followup_amplitudes_text_found'] = 'Schmidt **amplitudes**' in fu
    out['followup_inequalities_text_found'] = bool(re.search(r's₁ < s₂ \+ s₃,\s+s₁ ≤ 2m s₃', fu))
    out['followup_m_definition_found'] = 'Set m = |X| + |Y|' in fu
    return out


# ----------------------------------------------------------------------------------
# A. exact polygon clipping
# ----------------------------------------------------------------------------------
def clip(poly, A, B, C):
    """Keep the closed half-plane A x + B y <= C (all Fractions)."""
    out = []
    n = len(poly)
    for k in range(n):
        P, Q = poly[k], poly[(k + 1) % n]
        fP = A * P[0] + B * P[1] - C
        fQ = A * Q[0] + B * Q[1] - C
        if fP <= 0:
            out.append(P)
        if (fP < 0 < fQ) or (fQ < 0 < fP):
            t = fP / (fP - fQ)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    ded = []
    for p in out:
        if not ded or ded[-1] != p:
            ded.append(p)
    if len(ded) > 1 and ded[0] == ded[-1]:
        ded.pop()
    return ded


def shoelace(poly):
    if len(poly) < 3:
        return Fr(0)
    s = Fr(0)
    for k in range(len(poly)):
        x1, y1 = poly[k]
        x2, y2 = poly[(k + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def halfplanes(a):
    # (A, B, C) meaning A x + B y <= C ; closures of the (possibly strict) sets
    h = Fr(1, 2)
    return {
        'L': (Fr(1), Fr(0), h),            # x <= 1/2       (lemma: x < 1/2)
        'notL': (Fr(-1), Fr(0), -h),       # x >= 1/2
        'I': (Fr(1), Fr(1), Fr(1)),        # x + y <= 1     ((i) excludes x+y <= 1)
        'notI': (Fr(-1), Fr(-1), Fr(-1)),  # x + y >= 1     (strict >, same area)
        'II': (Fr(0), Fr(1), a),           # y <= a         ((ii) excludes y < a)
        'notII': (Fr(0), Fr(-1), -a),      # y >= a
    }


REGIONS = {
    'L': ['L'], 'I': ['I'], 'II': ['II'],
    'II_minus_I': ['II', 'notI'], 'L_minus_I': ['L', 'notI'], 'I_minus_L': ['I', 'notL'],
    'L_minus_II': ['L', 'notII'], 'II_minus_L': ['II', 'notL'], 'I_minus_II': ['I', 'notII'],
    'L_and_II': ['L', 'II'], 'I_and_II': ['I', 'II'],
}


def areas_by_clipping(m):
    a = Fr(1, 2 * m)
    T = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(1))]   # 0 <= y <= x <= 1
    AT = shoelace(T)
    hp = halfplanes(a)
    res = {}
    for name, cuts in REGIONS.items():
        P = T
        for c in cuts:
            P = clip(P, *hp[c])
            if not P:
                break
        res[name] = shoelace(P) / AT
    return AT, res


# ----------------------------------------------------------------------------------
# B. exact horizontal slicing
# ----------------------------------------------------------------------------------
def slice_len(y, a, region):
    """x-length of {x : (x,y) in region} inside T (0<=y<=x<=1), exact Fractions."""
    lo, hi = y, Fr(1)          # T at height y: x in [y, 1]
    if y < 0 or y > 1:
        return Fr(0)
    def need(cond):
        nonlocal lo, hi
        kind, val = cond
        if kind == 'x<=':
            hi = min(hi, val)
        elif kind == 'x>=':
            lo = max(lo, val)
    conds = []
    for c in REGIONS[region]:
        if c == 'L':
            conds.append(('x<=', Fr(1, 2)))
        elif c == 'notL':
            conds.append(('x>=', Fr(1, 2)))
        elif c == 'I':
            conds.append(('x<=', 1 - y))
        elif c == 'notI':
            conds.append(('x>=', 1 - y))
        elif c == 'II':
            if y > a:
                return Fr(0)
        elif c == 'notII':
            if y < a:
                return Fr(0)
    for cnd in conds:
        need(cnd)
    return max(Fr(0), hi - lo)


def areas_by_slicing(m):
    a = Fr(1, 2 * m)
    # breakpoints in y where slice-length formula can change
    bps = sorted({Fr(0), Fr(1), a, Fr(1, 2), 1 - a, Fr(1, 2) - a})
    bps = [b for b in bps if 0 <= b <= 1]
    res = {}
    for name in REGIONS:
        tot = Fr(0)
        for y0, y1 in zip(bps[:-1], bps[1:]):
            # slice length is linear on the open interval (y0, y1); evaluate one-sided limits
            # via interior points (exact because linear): use points at 1/4 and 3/4 of the interval
            ya = y0 + (y1 - y0) / 4
            yb = y0 + 3 * (y1 - y0) / 4
            fa, fb = slice_len(ya, a, name), slice_len(yb, a, name)
            # linear extrapolation to the ends, then trapezoid == exact integral of linear fn
            slope = (fb - fa) / (yb - ya)
            f0 = fa - slope * (ya - y0)
            f1 = fb + slope * (y1 - yb)
            # sanity: midpoint must agree with linearity
            ym = (y0 + y1) / 2
            assert slice_len(ym, a, name) == (f0 + f1) / 2, (name, y0, y1)
            tot += (f0 + f1) / 2 * (y1 - y0)
        res[name] = tot / Fr(1, 2)
    return res


# ----------------------------------------------------------------------------------
# C. exact integer lattice over the triangle
# ----------------------------------------------------------------------------------
def lattice_check(N):
    i = np.arange(N + 1, dtype=np.int64)
    I_, J_ = np.meshgrid(i, i, indexing='ij')
    keep = J_ <= I_                     # s1 = N >= s2 = i >= s3 = j >= 0
    ii, jj = I_[keep], J_[keep]
    n = ii.size
    out = {'N': N, 'points': int(n)}
    # literal lemma with g = s^2 : g1 = N^2 is the largest (sorted); exceeds 4*max(g2,g3)
    Llit = N * N > 4 * np.maximum(ii * ii, jj * jj)
    Lsim = N > 2 * ii
    out['lemma_literal_equals_s1_gt_2s2'] = bool(np.array_equal(Llit, Lsim))
    Iex = N >= ii + jj
    out['L_subset_I'] = bool(not np.any(Llit & ~Iex))
    out['L_points_with_I_strict'] = bool(np.all((N > ii + jj)[Llit]))   # even strict
    diag = ii == jj
    d_diff = np.where(diag & (Llit != Iex))[0]
    out['diag_points_where_L_ne_I'] = [[int(N), int(ii[k]), int(jj[k])] for k in d_diff]
    off = jj < ii
    out['offdiag_I_minus_L_count'] = int(np.sum(off & Iex & ~Llit))
    for m in MS:
        IIex = N > 2 * m * jj
        corner = (N - ii < jj) & (2 * m * jj < N)
        rec = {
            'II_minus_I_equals_corner_pointwise': bool(np.array_equal(IIex & ~Iex, corner)),
            'corner_has_s3_lt_s2_everywhere': bool(np.all((jj < ii)[corner])),
            'count_II_minus_I': int(np.sum(IIex & ~Iex)),
            'count_I_minus_II': int(np.sum(Iex & ~IIex)),
            'count_L_minus_II': int(np.sum(Llit & ~IIex)),
            'count_II_minus_L': int(np.sum(IIex & ~Llit)),
            'frac_L': float(np.mean(Llit)), 'frac_I': float(np.mean(Iex)),
            'frac_II': float(np.mean(IIex)), 'frac_II_minus_I': float(np.mean(IIex & ~Iex)),
            'frac_L_minus_I': float(np.mean(Llit & ~Iex)),
        }
        out['m%d' % m] = rec
    return out


# ----------------------------------------------------------------------------------
# D. exhaustive unsorted integer triples (literal lemma, no sorting assumption)
# ----------------------------------------------------------------------------------
def exhaustive_triples(R):
    r = np.arange(R + 1, dtype=np.int64)
    A, B, C = np.meshgrid(r, r, r, indexing='ij')
    A, B, C = A.ravel(), B.ravel(), C.ravel()
    nz = (A + B + C) > 0
    A, B, C = A[nz], B[nz], C[nz]
    g = np.stack([A * A, B * B, C * C], axis=1)
    # literal lemma: the largest g exceeds 4 * max of the other two (index of max; ties -> fails)
    gs = np.sort(g, axis=1)
    Llit = gs[:, 2] > 4 * np.maximum(gs[:, 1], gs[:, 0])
    s = np.sort(np.stack([A, B, C], axis=1), axis=1)[:, ::-1]
    s1, s2, s3 = s[:, 0], s[:, 1], s[:, 2]
    Lsim = s1 > 2 * s2
    Iex = s1 >= s2 + s3
    out = {'R': R, 'triples': int(A.size),
           'lemma_literal_equals_sorted_s1_gt_2s2': bool(np.array_equal(Llit, Lsim)),
           'L_subset_I': bool(not np.any(Llit & ~Iex)),
           'count_L': int(Llit.sum()), 'count_I': int(Iex.sum()),
           'count_I_minus_L': int((Iex & ~Llit).sum()),
           'count_I_minus_L_with_s3_eq_s2': int((Iex & ~Llit & (s2 == s3)).sum()),
           'count_I_minus_L_with_s3_eq_s2_not_on_s1_eq_2s2': int((Iex & ~Llit & (s2 == s3) & (s1 != 2 * s2)).sum())}
    for m in MS:
        IIex = s1 > 2 * m * s3
        out['m%d' % m] = {
            'II_minus_I': int((IIex & ~Iex).sum()), 'I_minus_II': int((Iex & ~IIex).sum()),
            'L_minus_II': int((Llit & ~IIex).sum()), 'II_minus_L': int((IIex & ~Llit).sum()),
            'II_minus_I_equals_corner': bool(np.array_equal(IIex & ~Iex, (s1 - s2 < s3) & (2 * m * s3 < s1))),
        }
    return out


# ----------------------------------------------------------------------------------
# E. scrambled Sobol QMC (different method than plain numpy MC)
# ----------------------------------------------------------------------------------
def qmc_areas(log2n=20, seeds=(101, 202, 303)):
    out = {}
    for seed in seeds:
        sob = qmc.Sobol(d=2, scramble=True, seed=seed)
        U = sob.random_base2(m=log2n)
        x = np.maximum(U[:, 0], U[:, 1])   # folding: uniform on 0 <= y <= x <= 1
        y = np.minimum(U[:, 0], U[:, 1])
        s = np.stack([np.ones_like(x), x, y], axis=1)
        g = s ** 2
        L = g[:, 0] > 4 * np.maximum(g[:, 1], g[:, 2])
        I = s[:, 0] >= s[:, 1] + s[:, 2]
        rec = {'n': int(x.size), 'L': float(L.mean()), 'I': float(I.mean()),
               'L_minus_I': float((L & ~I).mean())}
        for m in MS:
            II = s[:, 0] > 2 * m * s[:, 2]
            rec['II_m%d' % m] = float(II.mean())
            rec['II_minus_I_m%d' % m] = float((II & ~I).mean())
        out[str(seed)] = rec
    return out


# ----------------------------------------------------------------------------------
# F. exact witnesses
# ----------------------------------------------------------------------------------
def classify_exact(s, m):
    s = sorted([Fr(v) for v in s], reverse=True)
    g = [v * v for v in s]
    return {'L': g[0] > 4 * max(g[1], g[2]), 'I': s[0] >= s[1] + s[2], 'II': s[0] > 2 * m * s[2]}


def witnesses():
    pts = {
        '(1,1,1/30)': (1, 1, Fr(1, 30)),
        '(1,1,1/31)': (1, 1, Fr(1, 31)),
        '(1,3/10,3/10)': (1, Fr(3, 10), Fr(3, 10)),
        '(1,3/5,3/10)': (1, Fr(3, 5), Fr(3, 10)),
        '(2,1,1) boundary': (2, 1, 1),
        '(1,1,0) rank 2': (1, 1, 0),
        '(1,1/2,1/4)': (1, Fr(1, 2), Fr(1, 4)),
    }
    out = {}
    for m in MS:
        out['m%d' % m] = {k: classify_exact(v, m) for k, v in pts.items()}
    return out


# ----------------------------------------------------------------------------------
# G. symbolic certificates (sympy)
# ----------------------------------------------------------------------------------
def symbolic():
    s1, s2, s3, t, r, mm = sp.symbols('s1 s2 s3 t r m', real=True)
    out = {}
    # L => I : s1 - s2 - s3 = (s1 - 2 s2) + (s2 - s3); with s1 - 2 s2 > 0 and s2 - s3 >= 0
    out['identity_L_implies_I'] = bool(sp.expand((s1 - 2 * s2) + (s2 - s3) - (s1 - s2 - s3)) == 0)
    # ray-wise: fix r = s3/s2 in [0,1], t = s1/s2 >= 1.  I-set: t >= 1 + r ; L-set: t > 2.
    Iset = None  # built per r value below
    Lset = sp.Interval(1, sp.oo).intersect(sp.Interval.open(2, sp.oo))
    rec = {}
    for rv in [sp.Integer(0), sp.Rational(1, 7), sp.Rational(1, 2), sp.Rational(99, 100), sp.Integer(1)]:
        Ii = sp.Interval(1, sp.oo).intersect(sp.Interval(1 + rv, sp.oo))
        Ll = Lset
        rec[str(rv)] = {'I_set': str(Ii), 'L_set': str(Ll), 'L_subset_I': bool(Ll.is_subset(Ii)),
                        'I_minus_L': str(sp.Complement(Ii, Ll))}
    out['raywise'] = rec
    # general r in [0,1): I \ L = [1+r, 2], nonempty since 1 + r < 2; r = 1: I \ L = {2}
    # area formulas with a = 1/(2m) as fractions of the triangle (area 1/2)
    a, y = sp.symbols('a y', positive=True)
    area_II = sp.integrate(1 - y, (y, 0, a)) / sp.Rational(1, 2)          # y in [0,a], x in [y,1]
    area_IIminusI = sp.integrate(1 - (1 - y), (y, 0, a)) / sp.Rational(1, 2)  # x in [1-y,1]
    out['formula_II_frac'] = str(sp.simplify(area_II))
    out['formula_II_minus_I_frac'] = str(sp.simplify(area_IIminusI))
    for m in MS:
        out['II_frac_m%d' % m] = str(sp.nsimplify(area_II.subs(a, sp.Rational(1, 2 * m))))
        out['II_minus_I_frac_m%d' % m] = str(sp.nsimplify(area_IIminusI.subs(a, sp.Rational(1, 2 * m))))
    return out


def pct(fr):
    return float(fr) * 100


def main():
    t0 = time.time()
    res = {'python': sys.version.split()[0]}
    res['statements'] = read_statements()
    print('statements', json.dumps(res['statements'], ensure_ascii=False, indent=1))

    # A + B exact areas
    exact = {}
    for m in list(MS) + list(range(2, 41)):
        AT, ac = areas_by_clipping(m)
        asl = areas_by_slicing(m)
        a = Fr(1, 2 * m)
        formulas = {'L': Fr(1, 4), 'I': Fr(1, 2), 'II': 2 * a - a * a, 'II_minus_I': a * a,
                    'L_minus_I': Fr(0), 'I_minus_L': Fr(1, 4), 'II_minus_L': a,
                    'L_and_II': a - a * a}
        agree_methods = all(ac[k] == asl[k] for k in REGIONS)
        agree_formula = all(ac[k] == v for k, v in formulas.items())
        if m in MS or not (agree_methods and agree_formula):
            exact['m%d' % m] = {
                'clipping': {k: str(v) for k, v in ac.items()},
                'slicing': {k: str(v) for k, v in asl.items()},
                'clipping_eq_slicing': agree_methods, 'formulas_hold': agree_formula,
                'percent': {k: round(pct(v), 6) for k, v in ac.items()},
            }
        else:
            exact.setdefault('m2_to_m40_all_agree', []).append(m)
    res['exact_areas'] = exact
    print('exact areas', json.dumps({k: v for k, v in exact.items() if k.startswith('m1')}, indent=1))

    # rounding check vs the claim
    rc = {}
    for m in MS:
        e = exact['m%d' % m]['percent']
        rc['m%d' % m] = {
            'L': (e['L'], CLAIMED_PCT['L'], round(e['L'], 2) == CLAIMED_PCT['L']),
            'I': (e['I'], CLAIMED_PCT['I'], round(e['I'], 2) == CLAIMED_PCT['I']),
            'II': (e['II'], CLAIMED_PCT[('II', m)], round(e['II'], 2) == CLAIMED_PCT[('II', m)]),
            'II_minus_I': (e['II_minus_I'], CLAIMED_PCT[('II_minus_I', m)],
                           round(e['II_minus_I'], 3) == CLAIMED_PCT[('II_minus_I', m)]),
        }
    res['rounding_vs_claim'] = rc
    print('rounding', json.dumps(rc, indent=1))

    # C lattice
    res['lattice'] = lattice_check(1560)        # 1560 = lcm-friendly: divisible by 2, 26, 30
    print('lattice', json.dumps(res['lattice'], indent=1))
    # D exhaustive triples
    res['triples'] = exhaustive_triples(64)
    print('triples', json.dumps(res['triples'], indent=1))
    # E QMC
    res['qmc'] = qmc_areas()
    print('qmc', json.dumps(res['qmc'], indent=1))
    # F witnesses
    w = witnesses()
    res['witnesses'] = w
    print('witnesses', json.dumps(w, indent=1))
    # G symbolic
    res['symbolic'] = symbolic()
    print('symbolic', json.dumps(res['symbolic'], indent=1))
    res['elapsed_s'] = time.time() - t0
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'verify_c4.json'), 'w') as f:
        json.dump(res, f, indent=1, default=str, ensure_ascii=False)
    print('elapsed %.1fs' % res['elapsed_s'])


if __name__ == '__main__':
    main()
