#!/usr/bin/env python3
"""K5 stress test: exact (sympy, rational) checks of the deterministic numbers in claim K5.
  * pdF one-input bound (s1-s2+s3)T/(s1(2s1+s3)) at (1,17/19,2/19) and (1,13/15,2/15): 1/5 and 1/4
  * band frame E' (lam=0) zone {-a2/(1-b2) <= n_z <= a1/(1+b1)} measure: 19/160 and 5/32
  * the band value is maximised at lam = 0 at both vertices (derivative of the zone length in lam < 0)
  * closed form along Delta = s3 = y (s1 = 1): band(y) = 4y/((2+y)(2-3y)); k*band = 1 <=> 3y^2+4(k+1)y-4 = 0
    <=> y = (2/3)(sqrt((k+1)^2+3)-(k+1)); values for k = 4,5,6
  * the zone lies inside [-1,1] and 1 - b2 > 0 at these spectra
Writes results/verify_exact.json.
"""
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
out = {}


def pieces(s1, s2, s3, lam):
    S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
    t1, t2 = lam * s3 / s1, (1 - lam) * s3 / s2
    a1 = (S + 2 * s3) * (1 + t1) / T - 1
    b1 = Dl * (1 + t1) / T
    a2 = (S + 2 * s3) * (1 + t2) / T - 1
    b2 = Dl * (1 + t2) / T
    zhi = a1 / (1 + b1)
    zlo = -a2 / (1 - b2)
    return sp.simplify(zhi), sp.simplify(zlo), sp.simplify(b2)


lam = sp.symbols('lam', nonnegative=True)
for name, s in (('5x8_vertex', (1, sp.Rational(17, 19), sp.Rational(2, 19))),
                ('4x11_vertex', (1, sp.Rational(13, 15), sp.Rational(2, 15)))):
    s1, s2, s3 = s
    T = s1 + s2 + s3
    bound = sp.nsimplify((s1 - s2 + s3) * T / (s1 * (2 * s1 + s3)))
    zhi, zlo, b2 = pieces(s1, s2, s3, lam)
    meas = sp.simplify((zhi - zlo) / 2)
    m0 = sp.nsimplify(meas.subs(lam, 0))
    dm = sp.simplify(sp.diff(meas, lam))
    # derivative negative on [0,1]?
    dm_max = max(float(dm.subs(lam, sp.Rational(i, 100))) for i in range(101))
    out[name] = dict(bound=str(bound), band_lam0=str(m0), ratio=str(sp.nsimplify(m0 / bound)),
                     zone=[str(sp.nsimplify(zlo.subs(lam, 0))), str(sp.nsimplify(zhi.subs(lam, 0)))],
                     one_minus_b2_at_lam0=str(sp.nsimplify(1 - b2.subs(lam, 0))),
                     max_dmeasure_dlam_on_grid=dm_max)
    print(name, out[name])
assert out['5x8_vertex']['bound'] == '1/5' and out['5x8_vertex']['band_lam0'] == '19/160'
assert out['4x11_vertex']['bound'] == '1/4' and out['4x11_vertex']['band_lam0'] == '5/32'

# closed form along Delta = s3 = y, s1 = 1
y, k = sp.symbols('y k', positive=True)
zhi, zlo, b2 = pieces(1, 1 - y, y, 0)
band = sp.simplify((zhi - zlo) / 2)
target = 4 * y / ((2 + y) * (2 - 3 * y))
out['band_along_Delta_eq_s3'] = dict(band=str(band), equals_4y_over=(sp.simplify(band - target) == 0))
root = sp.Rational(2, 3) * (sp.sqrt((k + 1) ** 2 + 3) - (k + 1))
chk = sp.simplify((3 * y ** 2 + 4 * (k + 1) * y - 4).subs(y, root))
eq = sp.simplify(sp.numer(sp.together(k * target - 1)) + 2 * (3 * y ** 2 + 4 * (k + 1) * y - 4))
out['closed_form_root_check'] = str(chk)
out['k_band_minus_1_numerator_relation'] = str(eq)
vals = {}
for kk in (4, 5, 6):
    r = root.subs(k, kk)
    vals[str(kk)] = dict(y=str(sp.nsimplify(r)), float=float(r), band_at_root=float(target.subs(y, r)), one_over_k=1 / kk,
                         proven_vertex=float(sp.Rational(2, 4 * kk - 1)))
out['conjectural_vertex'] = vals
print(out['band_along_Delta_eq_s3'], out['closed_form_root_check'], out['k_band_minus_1_numerator_relation'])
print(vals)
json.dump(out, open(os.path.join(HERE, 'results', 'verify_exact.json'), 'w'), indent=1)
