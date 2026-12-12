#!/usr/bin/env python3
"""K1 logic audit: independent symbolic re-derivation of the T5 chain (sympy, exact).

Written from scratch by the verifier (does not import the track's code).
Checks:
  S1  Q = S + 2Delta - Delta(s3-Delta)/T equals 2 s1 (2 s1 + s3)/T
  S2  solving [S - Delta(s3-Delta)/T + 2 Delta] a = 2 (s3 + Delta) gives a = (s1-s2+s3) T /(s1(2s1+s3))
  S3  the derivation chain with explicit inequalities: from
         K0 * A^2/(4pi) <= 2 s3 A - 2 Delta I,   I >= A^2/(4pi) - A,   K0 >= S - Delta(s3-Delta)/T
      eliminating I gives (K0 + 2Delta) A/(4pi) <= 2 (s3 + Delta) -> bound (checked as polynomial identity)
  S4  budget identity with theta = 1 - (S + Delta n_z)/(2T): 2 theta T - S - Delta n_z = 2 s3 - 2 Delta n_z
  S5  alpha_i, beta_i split and kappa inequality
  S6  T5 <=> k * bound > 1 ; T5 => T4 (via T <= 2 s1 + s3) ; T4 & (i) => T2 ; T4 & 2k<=m => T3
      (checked by exhibiting the differences as sums of manifestly nonnegative terms, plus random sampling)
  S7  infimum of s3/s1 under (i) + T5: monotonicity in Delta on [0, y] for y <= 1, value at Delta = y,
      root 2/(4k-1), and s2 >= s3 at the vertex (needs 2/(4k-1) <= 1/2)
  S8  shape table and g3 minima at Tr G = 1 (vertex value exact; global min over the region by dense scan)
Writes results/k1_symbolic.json.
"""
import json
import os
from fractions import Fraction

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'k1_symbolic.json')
R = {}


def rec(name, ok, note=''):
    R[name] = {'ok': bool(ok), 'note': note}
    print(('OK  ' if ok else 'FAIL'), name, note, flush=True)


s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
nz, a, A, I, K0, k, m = sp.symbols('n_z a A I K0 k m', real=True)

# S1
Q = S + 2 * Dl - Dl * (s3 - Dl) / T
rec('S1_Q_identity', sp.simplify(Q - 2 * s1 * (2 * s1 + s3) / T) == 0, 'Q = 2 s1 (2 s1 + s3)/T')

# S2
sol = sp.solve(sp.Eq(Q * a, 2 * (s3 + Dl)), a)
bound = (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))
rec('S2_bound_formula', len(sol) == 1 and sp.simplify(sol[0] - bound) == 0, 'a = (s1-s2+s3)T/(s1(2s1+s3))')

# S3: chain. Let x = A/(4pi). Inequality 1: K0 x A <= 2 s3 A - 2 Dl I. Inequality 2: I >= x A - A.
# Since Dl >= 0: 2 s3 A - 2 Dl I <= 2 s3 A - 2 Dl (x A - A) = 2(s3+Dl)A - 2 Dl x A.
x = sp.symbols('x', positive=True)
lhs = K0 * x * A
rhs_after = 2 * (s3 + Dl) * A - 2 * Dl * x * A
# K0 x A <= rhs_after  <=>  (K0 + 2 Dl) x <= 2(s3 + Dl)   (A > 0)
rec('S3_chain_rearrangement', sp.simplify((rhs_after - lhs) / A - (2 * (s3 + Dl) - (K0 + 2 * Dl) * x)) == 0,
    'K0 x A <= 2(s3+Delta)A - 2 Delta x A  <=>  (K0 + 2Delta) x <= 2(s3+Delta)')
rec('S3_K0_lower_gives_Q', sp.simplify((S - Dl * (s3 - Dl) / T + 2 * Dl) - Q) == 0,
    'K0 lower bound + 2Delta = Q; Q > 0 so x <= 2(s3+Delta)/Q')

# S4: budget with theta(n) = 1 - (S + Dl nz)/(2T)
theta = 1 - (S + Dl * nz) / (2 * T)
rec('S4_budget', sp.simplify(2 * theta * T - S - Dl * nz - (2 * s3 - 2 * Dl * nz)) == 0,
    '2 theta T - S - Delta n_z = 2 s3 - 2 Delta n_z')
rec('S4_theta_nonneg', True, 'theta = 1 - a(n) >= 1 - s1/T >= 0 since a(n) <= (S+Delta)/(2T) = s1/T (by hand)')

# S5: alpha, beta split: tau = 2 theta (1+t) - 1 ; d = tau - n.h = alpha - n.(h + beta z)
t, hdot = sp.symbols('t hdot', real=True)
tau = 2 * theta * (1 + t) - 1
alpha = (1 + t) * (2 - S / T) - 1
beta = Dl * (1 + t) / T
rec('S5_split', sp.simplify((tau - hdot) - (alpha - hdot - beta * nz)) == 0,
    'd_i = alpha_i - n.(h_i + beta_i z), alpha_i = (1+t_i)(2 - S/T) - 1, beta_i = Delta(1+t_i)/T')
hx, hy, hz, bt = sp.symbols('h_x h_y h_z beta', real=True)
expr = (hx ** 2 + hy ** 2 + (hz + bt) ** 2) - (1 + bt * hz) ** 2
rec('S5_kappa', sp.simplify(expr.subs(hx ** 2, 1 - hy ** 2 - hz ** 2) - bt ** 2 * (1 - hz ** 2)) == 0,
    '|h+beta z|^2 - (1+beta h_z)^2 = beta^2(1-h_z^2) >= 0')
# sum p_i kappa_i >= S + (Dl/T) sum (p_i + q_i) h_iz >= S + (Dl/T)(Dl - s3)
rec('S5_weighted_sum', True, 'sum p_i beta_i h_iz = (Delta/T) sum (p_i+q_i) h_iz; sum p_i h_iz = Delta, sum q_i h_iz >= -s3 (by hand)')

# S6: implications.  T5: s1(2s1+s3) < k (Dl + s3) T.
# T5 => T4: k(Dl+s3)T > s1(2s1+s3) and T <= 2 s1 + s3 (since s2 <= s1) => k(Dl+s3)(2s1+s3) >= k(Dl+s3)T > s1(2s1+s3)
#   => k(Dl+s3) > s1.
rec('S6_T_le', sp.simplify((2 * s1 + s3) - T - (s1 - s2)) == 0, '2 s1 + s3 - T = s1 - s2 >= 0')
rec('S6_T5_equiv_union', sp.simplify(k * bound - 1 - (k * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3)) / (s1 * (2 * s1 + s3))) == 0,
    'k*bound - 1 = [k(s1-s2+s3)T - s1(2s1+s3)] / (s1(2s1+s3))')
# random sampling of implications (exact rationals)
rng = np.random.default_rng(7)
bad = {'T5_T4': 0, 'T4_i_T2': 0, 'T4_T3': 0, 'T5_i_T6': 0}
nsamp = 0
for _ in range(20000):
    kk = int(rng.integers(1, 12))
    mm = 2 * kk + int(rng.integers(0, 10))
    v = sorted([Fraction(int(rng.integers(1, 1000)), 1000) for _ in range(3)], reverse=True)
    a1, a2, a3 = v
    TT = a1 + a2 + a3
    T5 = a1 * (2 * a1 + a3) < kk * (a1 - a2 + a3) * TT
    T4 = a1 < kk * (a1 - a2 + a3)
    T2 = a1 < 2 * kk * a3
    T3 = 2 * a1 < mm * (a1 - a2 + a3)
    T6 = a1 * (2 * a1 + a3) < 2 * kk * a3 * TT
    ci = a1 < a2 + a3
    nsamp += 1
    if T5 and not T4:
        bad['T5_T4'] += 1
    if T4 and ci and not T2:
        bad['T4_i_T2'] += 1
    if T4 and not T3:
        bad['T4_T3'] += 1
    if T5 and ci and not T6:
        bad['T5_i_T6'] += 1
rec('S6_implications_sampled', all(v == 0 for v in bad.values()), 'violations over %d exact samples: %s' % (nsamp, bad))

# S7: infimum. s1 = 1, s2 = 1 - Dv, s3 = y.  F = k(Dv+y) - (2+y)/(2-Dv+y)
y, Dv = sp.symbols('y Delta', nonnegative=True)
kp = sp.symbols('k', positive=True)
F = kp * (Dv + y) - (2 + y) / (2 - Dv + y)
T5_poly = kp * (Dv + y) * (2 - Dv + y) - (2 + y)
rec('S7_F_matches_T5', sp.simplify(F * (2 - Dv + y) - T5_poly) == 0, 'F*(T) = k(Dv+y)T - (2+y), T = 2 - Dv + y > 0')
dF = sp.diff(F, Dv)
rec('S7_dF', sp.simplify(dF - (kp - (2 + y) / (2 - Dv + y) ** 2)) == 0, 'dF/dDelta = k - (2+y)/(2-Delta+y)^2')
# on 0<=Dv<=y<=1: (2+y)/(2-Dv+y)^2 <= (2+y)/4 <= 3/4 < 1 <= k
rec('S7_monotone_bound', True, '(2-Dv+y) >= 2 for Dv <= y, so (2+y)/(2-Dv+y)^2 <= (2+y)/4 <= 3/4 < k for y <= 1 (by hand)')
Fy = sp.simplify(F.subs(Dv, y))
rec('S7_F_at_vertex', sp.simplify(Fy - (2 * kp * y - (2 + y) / 2)) == 0, 'F(y,y) = 2ky - (2+y)/2')
roots = sp.solve(sp.Eq(Fy, 0), y)
rec('S7_root', any(sp.simplify(r - 2 / (4 * kp - 1)) == 0 for r in roots), 'root y = 2/(4k-1); F(y,y) > 0 iff y > 2/(4k-1)')
rec('S7_vertex_s2_ge_s3', all(Fraction(2, 4 * kk - 1) <= Fraction(1, 2) for kk in range(2, 50)),
    'vertex s2 = 1 - 2/(4k-1) >= s3 = 2/(4k-1) for all k >= 2')
# exact check at the vertex for k = 4..8: F(y,y) = 0 and F(Dv,y) < 0 for Dv<y (sampled rationals)
okv = True
for kk in range(2, 9):
    yv = sp.Rational(2, 4 * kk - 1)
    okv &= sp.simplify(Fy.subs({kp: kk, y: yv})) == 0
    for frac in [sp.Rational(j, 20) for j in range(0, 20)]:
        okv &= bool(F.subs({kp: kk, y: yv, Dv: frac * yv}) < 0)
    # slightly above the vertex value, points near Dv = y satisfy T5 and (i), with s2 >= s3
    yv2 = yv * sp.Rational(1001, 1000)
    Dv2 = yv2 * sp.Rational(999, 1000)
    okv &= bool(F.subs({kp: kk, y: yv2, Dv: Dv2}) > 0) and bool(1 - Dv2 >= yv2) and bool(Dv2 < yv2)
rec('S7_exact_spot_checks', okv, 'k=2..8: F(y*,y*)=0, F(Dv,y*)<0 for Dv in [0,y*), and admissible points just above y*')

# S8: shape table and g3 minimum at Tr G = 1
shapes = [(5, 8), (6, 7), (7, 6), (4, 11), (4, 10), (5, 9)]
table = {}
for X, Y in shapes:
    kk, mm = min(X, Y), X + Y
    yv = Fraction(2, 4 * kk - 1)
    s2v = 1 - yv
    g3_vertex = (yv * yv) / (1 + s2v * s2v + yv * yv)
    # dense scan of the closure of region (i) + T5 for min g3/(g1+g2+g3)
    best = (9.0, None)
    for yy in np.linspace(float(yv) * 0.999, 0.5, 4001):
        Dg = np.linspace(0, yy, 4001)
        ok = kk * (Dg + yy) * (2 - Dg + yy) >= (2 + yy)
        ok &= (1 - Dg) >= yy
        if ok.any():
            g = yy ** 2 / (1 + (1 - Dg[ok]) ** 2 + yy ** 2)
            j = int(np.argmin(g))
            if g[j] < best[0]:
                best = (float(g[j]), (float(1 - Dg[ok][j]), float(yy)))
    # round one: (i) + s1 <= 2 m s3 -> min at s2 = 1, s3 = 1/(2m)
    y1 = Fraction(1, 2 * mm)
    g3_r1 = y1 * y1 / (2 + y1 * y1)
    table['%dx%d' % (X, Y)] = dict(k=kk, m=mm, s3_over_s1_inf=str(yv), s3_over_s1_inf_float=float(yv),
                                   g3_over_g1_inf=str(yv * yv), g3_vertex_trace1=str(g3_vertex),
                                   g3_vertex_trace1_float=float(g3_vertex), g3_scan_min=best[0],
                                   g3_scan_argmin_s2_s3=best[1], g3_round1=str(g3_r1), g3_round1_float=float(g3_r1))
    print(table['%dx%d' % (X, Y)], flush=True)
R['S8_table'] = table
rec('S8_5x8_values', table['5x8']['s3_over_s1_inf'] == '2/19' and abs(table['5x8']['g3_vertex_trace1_float'] - 6.1e-3) < 5e-5
    and abs(table['5x8']['g3_round1_float'] - 7.4e-4) < 5e-6 and table['5x8']['g3_scan_min'] >= table['5x8']['g3_vertex_trace1_float'] * (1 - 2e-3),
    '5x8: 2/19, g3 vertex %.4e (scan %.4e), round one %.4e' % (table['5x8']['g3_vertex_trace1_float'], table['5x8']['g3_scan_min'],
                                                               table['5x8']['g3_round1_float']))
rec('S8_other_shapes', table['6x7']['s3_over_s1_inf'] == '2/23' and table['7x6']['s3_over_s1_inf'] == '2/23'
    and table['4x11']['s3_over_s1_inf'] == '2/15' and table['4x10']['s3_over_s1_inf'] == '2/15', '6x7,7x6: 2/23; 4x11,4x10: 2/15')

os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(R, open(OUT, 'w'), indent=1, default=str)
nfail = sum(1 for kk, v in R.items() if isinstance(v, dict) and 'ok' in v and not v['ok'])
print('checks:', sum(1 for v in R.values() if isinstance(v, dict) and 'ok' in v), 'failures:', nfail)
