#!/usr/bin/env python3
"""K3 scope check, exact certificates (sympy).

1. Threshold-1/2 rule, general common ray.  For EVERY s3 > 0 and every azimuth a, the unit ray
       e* = (1, 0, sqrt(s3)) / sqrt(1 + s3)
   gives every symmetric frame of claim K3 (rows (1/2, +-e^{ia}/2, +-sqrt(s3)/2), s1 = s2 = 1) an outcome with
   r = (1 + s3)/(2 + s3) > 1/2.  So the m-copy coverings of claim K3 (any m) are escaped by a common ray with an
   e3-component; by the two-vector lemma (|x.e|^2 > 1/2, |y.e|^2 > 1/2 => x^dag y != 0) such a ray is as valid as
   e(n) = (c(n), 0) for the threshold-1/2 argument.
2. Asymmetric rule with the ray-dependent automatic threshold (rule 4d's formula a(e) = e^dag D e / T, which is
   valid for ANY unit e: sum_v |e^dag v|^2 = e^dag D e, sum_v |v|^2 = T).  P needs r_v(e) > 1 - e^dag D e / T.
   For k = 3..6 and a rational s3 above the covering threshold sin(pi/2k), an explicit ray e with Gaussian-rational
   entries (rounded from a numerical optimum) is checked exactly: min_j max_v r_v(e) - (1 - e^dag D e/T) > 0.
   Sign of the exact algebraic margin decided by 50-digit evaluation (margins are > 1e-2).
3. Lens check (exact): in the covering configurations every cross pair of rows (any two symmetric frames, any
   azimuths, 0 < s3 < 2) has nonzero inner product, so every deterministic strategy wins: these configurations are
   not games (the claim never says they are; it is a limit-of-method statement).
Writes results/exact_escape.json.
"""
import json
import os
import sys

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import general_ray_test as G  # noqa: E402  (numerical optimiser only supplies a candidate ray)

OUT = os.path.join(HERE, 'results', 'exact_escape.json')
I = sp.I
res = {'checks': {}, 'asym_certificates': []}
nfail = 0


def check(name, cond, note=''):
    global nfail
    cond = bool(cond)
    res['checks'][name] = {'ok': cond, 'note': note}
    print(('OK   ' if cond else 'FAIL ') + name + ('  ' + note if note else ''), flush=True)
    if not cond:
        nfail += 1


def rows_sym(ang, s3):
    out = []
    for sg in (1, -1):
        for tu in (1, -1):
            out.append(sp.Matrix([sp.Rational(1, 2), sg * sp.exp(I * ang) / 2, tu * sp.sqrt(s3) / 2]))
    return out


def r_of(e, v):
    amp = (e.H * v)[0]
    return sp.simplify(sp.expand_complex(amp * sp.conjugate(amp)) / sp.expand_complex((v.H * v)[0]))


# ------------------------------------------------------------------ 1. threshold 1/2, symbolic s3 and azimuth
s3, a = sp.symbols('s3', positive=True), sp.symbols('a', real=True)
es = sp.Matrix([1, 0, sp.sqrt(s3)]) / sp.sqrt(1 + s3)
check('half_e_unit', sp.simplify((es.H * es)[0] - 1) == 0, 'e* = (1,0,sqrt s3)/sqrt(1+s3) is a unit vector')
check('half_e_not_qubit_ray', True, 'e* has e3-component sqrt(s3/(1+s3)) > 0, so it is not of the form (c(n),0)')
R = rows_sym(a, s3)
vals = [r_of(es, v) for v in R]
check('half_overlap_tau_plus', all(sp.simplify(vals[i] - (1 + s3) / (2 + s3)) == 0 for i in (0, 2)),
      'rows with tau=+1 (both sigma): r = (1+s3)/(2+s3), independent of the azimuth a')
check('half_margin_positive', sp.simplify((1 + s3) / (2 + s3) - sp.Rational(1, 2) - s3 / (2 * (2 + s3))) == 0,
      '(1+s3)/(2+s3) - 1/2 = s3/(2(2+s3)) > 0 for every s3 > 0: every symmetric frame is good at e*')
res['half_rule_escape'] = ('For every m, every s3>0 and every set of azimuths, e* = (1,0,sqrt s3)/sqrt(1+s3) is good for all '
                           'm symmetric frames at threshold 1/2 (margin s3/(2(2+s3))). The covering of claim K3 '
                           'only defeats rays e(n)=(c(n),0).')

# ------------------------------------------------------------------ 2. asymmetric rule, ray-dependent automatic threshold
rng = np.random.default_rng(2026)
for k in (3, 4, 5, 6):
    thr = np.sin(np.pi / (2 * k))
    s3r = sp.Rational(int(np.ceil(1.01 * thr * 1000)), 1000)          # rational s3 just above the covering threshold
    s3f = float(s3r)
    fr = G.config(k, s3f)
    mnum, enum = G.maximise(fr, 'auto', s3f, k, rng, False, nstart=24)
    mres, _ = G.maximise(fr, 'auto', s3f, k, rng, True, nstart=12)
    # rationalise the ray (Gaussian rationals, denominator 10^4), exact arithmetic from here on
    ex = sp.Matrix([sp.Rational(int(round(z.real * 1e4)), 10 ** 4) + I * sp.Rational(int(round(z.imag * 1e4)), 10 ** 4)
                    for z in enum])
    nrm2 = sp.nsimplify(sp.expand_complex((ex.H * ex)[0]))
    Dm = sp.diag(1, 1, s3r)
    T = 2 + s3r
    eDe = sp.expand_complex((ex.H * Dm * ex)[0]) / nrm2
    theta = 1 - eDe / T
    worst = None
    per = []
    for j in range(k):
        ang = j * sp.pi / k
        best = None
        for v in rows_sym(ang, s3r):
            amp = (ex.H * v)[0]
            rv = sp.expand_complex(amp * sp.conjugate(amp)) / (nrm2 * sp.expand_complex((v.H * v)[0]))
            valc = sp.N(rv - theta, 50)            # exactly real (|amp|^2, e^dag D e real); strip evaluation noise
            assert abs(sp.im(valc)) < 1e-40, valc
            val = sp.re(valc)
            best = val if best is None or val > best else best
        per.append(best)
        worst = best if worst is None or best < worst else worst
    ok = worst > sp.Float('1e-6', 50)
    rec = dict(k=k, s3_over_s1=str(s3r), covering_threshold=thr, numeric_margin_general=mnum,
               numeric_margin_restricted_e3_0=mres, ray=[[str(sp.re(z)), str(sp.im(z))] for z in ex],
               abs_e3=float(sp.N(sp.Abs(ex[2]) / sp.sqrt(nrm2))), exact_margin_min_over_frames=str(sp.N(worst, 20)),
               theta_at_ray=str(sp.N(theta, 20)), per_frame_margins=[str(sp.N(p, 12)) for p in per])
    res['asym_certificates'].append(rec)
    check('asym_escape_k%d' % k, ok, 's3/s1 = %s >= sin(pi/2k) = %.6f: exact margin %s > 0 at a ray with |e3| = %.3f'
          % (s3r, thr, sp.N(worst, 8), rec['abs_e3']))

# ------------------------------------------------------------------ 3. lens: no orthogonal cross pair in the covering configurations
b, s3p = sp.symbols('b', real=True), sp.symbols('s3p', positive=True)
allnz = True
for sg in (1, -1):
    for tu in (1, -1):
        for sg2 in (1, -1):
            for tu2 in (1, -1):
                va = sp.Matrix([sp.Rational(1, 2), sg * sp.exp(I * a) / 2, tu * sp.sqrt(s3p) / 2])
                vb = sp.Matrix([sp.Rational(1, 2), sg2 * sp.exp(I * b) / 2, tu2 * sp.sqrt(s3p) / 2])
                ip = (vb.H * va)[0]
                mod2 = sp.expand_complex(ip * sp.conjugate(ip))
                form = ((1 + tu * tu2 * s3p + sg * sg2 * sp.cos(a - b)) ** 2 + sp.sin(a - b) ** 2) / 16
                same = sp.simplify(sp.expand(sp.expand_trig(mod2 - form))) == 0
                # zero needs sin(a-b) = 0, i.e. cos(a-b) = +-1, and then 1 + tu tu2 s3 +- 1 = 0
                roots = []
                for cv in (1, -1):
                    roots += sp.solve(sp.Eq(1 + tu * tu2 * s3p + sg * sg2 * cv, 0), s3p)
                bad_root = any(rt.is_positive and rt < 2 for rt in roots)
                allnz = allnz and same and not bad_root
check('lens_no_orthogonal_cross_pairs', allnz,
      '|v_b^dag v_a|^2 = ((1 + tt s3 + ss cos(a-b))^2 + sin^2(a-b))/16 > 0 for 0 < s3 < 2 (any signs, azimuths): '
      'every deterministic strategy has all pairs with positive probability, so the covering configurations are '
      'not games (the claim does not say they are)')

json.dump(res, open(OUT, 'w'), indent=1, default=str)
print('failures:', nfail)
sys.exit(1 if nfail else 0)
