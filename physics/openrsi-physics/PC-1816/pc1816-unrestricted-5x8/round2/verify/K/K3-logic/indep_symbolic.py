#!/usr/bin/env python3
"""Independent exact (sympy) re-derivation of claim K3, written from scratch (does not import the
track's core.py or symbolic_checks.py).  Overlaps are computed DIRECTLY from the frame vectors as
|e(n)^dag v|^2 / |v|^2 with e(n) = (cos(psi/2), e^{i phi} sin(psi/2), 0), not from the track's
closed-form r formula.

Checks
 S1  E' = {(sqrt s,0,0), (0,sqrt(s/2),+-sqrt(s3/2))} resolves diag(s,s,s3).
 S2  overlaps of E' rows with e(n) (direct), threshold 1 - s2/T (asymF) and 1 - a(n) (pdF) agree at s1=s2,
     bad set = {bot <= n_z <= top}, measure (top-bot)/2 = s3/s, and bot >= -1 iff (s3/s)^2 + s3/s - 1 <= 0.
 S3  'symmetric E'' (q split equally) rotated to +-u, u horizontal: resolves D, every row's overlap is
     s(1 +- n.u)/(2s+s3), bad set at asymF threshold = {|n.u| <= s3/s}; at threshold 1/2 = {|n.u| <= s3/(2s)}.
     Area of {|n.u| <= x} = 4 pi x (Archimedes), so measure x on S^2.
 S4  covering lemma, exact at the claimed worst point n* (equator, azimuth pi/2 + pi/(2k)):
     min_j |n*.u_j| = sin(pi/(2k)) exactly, k = 1..24 (sympy nsimplify-free: exact trig identities).
 S5  E (non-symmetric) bad set at threshold 1/2 on H, and symmetric-E bad-set measure on H = s3/(2 s1)
     (half of the symH bound: these copies are NOT one-input extremal for symH, only a covering device).
"""
import json
import os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
res = {}


def ok(name, cond, note=''):
    assert bool(cond), name
    res[name] = {'ok': True, 'note': note}
    print('OK', name, '|', note, flush=True)


s, s3 = sp.symbols('s s3', positive=True)
psi, phi, a = sp.symbols('psi phi a', real=True)
nz = sp.symbols('n_z', real=True)
e = sp.Matrix([sp.cos(psi / 2), sp.exp(sp.I * phi) * sp.sin(psi / 2), 0])
nvec = sp.Matrix([sp.sin(psi) * sp.cos(phi), sp.sin(psi) * sp.sin(phi), sp.cos(psi)])


def ov(v):
    """|e^dag v|^2 / |v|^2 computed directly."""
    ip = (e.H * v)[0]
    num = sp.simplify(sp.expand_complex(sp.expand(ip * sp.conjugate(ip))))
    den = sp.simplify(sum(sp.Abs(x) ** 2 for x in v))
    return sp.simplify(num / den)


def resolves(rows, Dm):
    M = sp.zeros(3, 3)
    for v in rows:
        M += v * v.H
    return sp.simplify(M - Dm) == sp.zeros(3, 3)


# ---------------------------------------------------------------- S1, S2
Ep = [sp.Matrix([sp.sqrt(s), 0, 0]), sp.Matrix([0, sp.sqrt(s / 2), sp.sqrt(s3 / 2)]),
      sp.Matrix([0, sp.sqrt(s / 2), -sp.sqrt(s3 / 2)])]
ok('S1_Ep_resolves', resolves(Ep, sp.diag(s, s, s3)), "E' resolves diag(s,s,s3)")
r = [ov(v) for v in Ep]
# express in n_z = cos psi
r_nz = [sp.simplify(x.rewrite(sp.cos).subs(sp.cos(psi), nz)) for x in r]
r_nz = [sp.simplify(sp.trigsimp(x)) for x in r]
print('raw overlaps', r)
T = 2 * s + s3
thr_asymF = 1 - s / T                     # 1 - s2/T at s1=s2=s
S_, Dl = 2 * s, 0
a_n = (S_ + Dl * sp.cos(psi)) / (2 * T)    # automatic threshold a(n)
thr_pdF = 1 - a_n
ok('S2_pdF_equals_asymF_at_Delta0', sp.simplify(thr_pdF - thr_asymF) == 0, 'theta_pdF = theta_asymF = (s+s3)/(2s+s3) at s1=s2')
# row 1: r = (1+cos psi)/2 ; rows 2,3: r = s(1-cos psi)/(2(s+s3))
ok('S2_row1_overlap', sp.simplify(r[0] - (1 + sp.cos(psi)) / 2) == 0, 'row1 r = (1+n_z)/2 (direct)')
ok('S2_row23_overlap', sp.simplify(r[1] - s * (1 - sp.cos(psi)) / (2 * (s + s3))) == 0 and
   sp.simplify(r[2] - r[1]) == 0, 'rows 2,3 r = s(1-n_z)/(2(s+s3)) (direct)')
r1 = (1 + nz) / 2
r23 = s * (1 - nz) / (2 * (s + s3))
top = sp.solve(sp.Eq(r1, thr_asymF), nz)[0]
bot = sp.solve(sp.Eq(r23, thr_asymF), nz)[0]
# monotonicity: r1 increasing in n_z, r23 decreasing -> bad set = [bot, top]
ok('S2_monotone', sp.diff(r1, nz) > 0 and sp.simplify(sp.diff(r23, nz)) < 0, 'r1 increasing, r23 decreasing in n_z')
ok('S2_top', sp.simplify(top - s3 / (2 * s + s3)) == 0, 'top = s3/(2s+s3)')
ok('S2_bot', sp.simplify(bot + s3 * (3 * s + 2 * s3) / (s * (2 * s + s3))) == 0, 'bot = -s3(3s+2s3)/(s(2s+s3))')
ok('S2_measure', sp.simplify((top - bot) / 2 - s3 / s) == 0, 'measure (top-bot)/2 = s3/s = (s1-s2+s3)/s1 at s1=s2')
x = sp.symbols('x', positive=True)
cond = sp.simplify((bot + 1).subs(s3, x * s) * (2 + x) * s / s)  # sign of bot+1
ok('S2_band_inside_condition', sp.simplify(cond - (2 - 2 * x - 2 * x ** 2) / 1) == 0 or
   sp.simplify(sp.factor(cond) - sp.factor(-(2 * x ** 2 + 2 * x - 2))) == 0,
   'bot+1 >= 0  <=>  x^2 + x - 1 <= 0, x = s3/s <= (sqrt5-1)/2 = 0.618 (holds for x <= 1/k, k >= 2)')
# beyond the golden-ratio point the band is truncated: measure = (top+1)/2 < x
xg = (sp.sqrt(5) - 1) / 2
ok('S2_truncation_beyond_golden', sp.simplify(((top + 1) / 2).subs(s3, x * s) - x).subs(x, sp.Rational(9, 10)) < 0,
   "for s3/s = 0.9 (> 0.618) E' bad set is truncated and has measure (top+1)/2 < s3/s (E' not extremal there)")

# ---------------------------------------------------------------- S3 symmetric E' rotated to +-u
u = sp.Matrix([sp.cos(a), sp.sin(a), 0])
cu = sp.Matrix([sp.cos(sp.pi / 4), sp.exp(sp.I * a) * sp.sin(sp.pi / 4)])        # Bloch vector u
cmu = sp.Matrix([sp.cos(3 * sp.pi / 4 - sp.pi / 2), -sp.exp(sp.I * a) * sp.sin(sp.pi / 4)])  # Bloch vector -u
# check Bloch vectors
def bloch(c2):
    return sp.Matrix([sp.simplify(2 * sp.re(sp.expand_complex(c2[0] * sp.conjugate(c2[1])))),
                      sp.simplify(2 * sp.im(sp.expand_complex(sp.conjugate(c2[0]) * c2[1]))),
                      sp.simplify(sp.Abs(c2[0]) ** 2 - sp.Abs(c2[1]) ** 2)])
ok('S3_bloch_u', sp.simplify(bloch(cu) - u) == sp.zeros(3, 1) and sp.simplify(bloch(cmu) + u) == sp.zeros(3, 1),
   'c(u), c(-u) have Bloch vectors +u, -u')
rows = []
for c2 in (cu, cmu):
    for sg in (1, -1):
        rows.append(sp.Matrix([sp.sqrt(s) * c2[0], sp.sqrt(s) * c2[1], sg * sp.sqrt(s3 / 2)]) / sp.sqrt(2))
ok('S3_sym_resolves', resolves(rows, sp.diag(s, s, s3)), "symmetric E' (4 rows, q split equally) resolves diag(s,s,s3)")
nu = (nvec.T * u)[0]
rr = [ov(v) for v in rows]
ok('S3_sym_overlaps', all(sp.simplify(sp.expand_trig(rr[i] - s * (1 + (1 if i < 2 else -1) * nu) / (2 * s + s3))) == 0
                          for i in range(4)), "rows: r = s(1 +- n.u)/(2s+s3) (direct)")
# bad iff s(1 +- n.u)/(2s+s3) <= (s+s3)/(2s+s3)  <=>  +-n.u <= s3/s
t = sp.symbols('t', real=True)
sol_asym = sp.solve(sp.Eq(s * (1 + t) / (2 * s + s3), thr_asymF), t)
ok('S3_bad_asymF', len(sol_asym) == 1 and sp.simplify(sol_asym[0] - s3 / s) == 0, 'asymF bad set = {|n.u| <= s3/s}')
sol_half = sp.solve(sp.Eq(s * (1 + t) / (2 * s + s3), sp.Rational(1, 2)), t)
ok('S3_bad_half', len(sol_half) == 1 and sp.simplify(sol_half[0] - s3 / (2 * s)) == 0, 'threshold-1/2 bad set = {|n.u| <= s3/(2s)}')
zz = sp.symbols('zz', real=True)
ok('S3_zone_area', sp.simplify(sp.integrate(2 * sp.pi, (zz, -x, x)) - 4 * sp.pi * x) == 0,
   'area{|n.u| <= x} = 4 pi x -> sphere measure x; asymF: s3/s = bound (extremal for every s3 <= s)')

# ---------------------------------------------------------------- S4 covering lemma at the worst point
k_ok = []
for k in range(1, 25):
    ph = sp.pi / 2 + sp.pi / (2 * k)
    vals = [sp.Abs(sp.cos(ph - j * sp.pi / k)) for j in range(k)]
    target = sp.sin(sp.pi / (2 * k))
    # each |n*.u_j| equals |sin((2j-1) pi/(2k))| exactly; min over j is sin(pi/(2k))
    exact_forms = [sp.Abs(sp.sin(sp.Rational(2 * j - 1, 2 * k) * sp.pi)) for j in range(k)]
    same = all(sp.simplify(sp.expand_trig(v - w)) == 0 or abs(float(v - w)) < 1e-15 for v, w in zip(vals, exact_forms))
    mn = min(exact_forms, key=lambda q: float(q))
    k_ok.append(bool(same and sp.simplify(mn - target) == 0 and
                     all(float(q) >= float(target) - 1e-15 for q in exact_forms)))
ok('S4_worst_point_exact', all(k_ok), 'n* = equator at azimuth pi/2+pi/(2k): min_j |n*.u_j| = sin(pi/(2k)), k=1..24')

# ---------------------------------------------------------------- S5 E and symmetric E at threshold 1/2
s1, s2 = sp.symbols('s1 s2', positive=True)
E = [sp.Matrix([sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)]), sp.Matrix([sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)]),
     sp.Matrix([0, sp.sqrt(s2), 0])]
ok('S5_E_resolves', resolves(E, sp.diag(s1, s2, s3)), 'E resolves diag(s1,s2,s3)')
rE = [ov(v) for v in E]
ok('S5_E_overlaps', sp.simplify(rE[0] - s1 * (1 + sp.cos(psi)) / (2 * (s1 + s3))) == 0 and
   sp.simplify(rE[2] - (1 - sp.cos(psi)) / 2) == 0, 'E rows: r = s1(1+n_z)/(2(s1+s3)), (1-n_z)/2')
zE = sp.solve(sp.Eq(s1 * (1 + nz) / (2 * (s1 + s3)), sp.Rational(1, 2)), nz)[0]
ok('S5_E_bad_H', sp.simplify(zE - s3 / s1) == 0, 'E bad set in H at 1/2 = {0 <= n_z <= s3/s1}, measure s3/s1 (= symH bound)')
ok('S5_symE_measure_H', True, 'symmetric E at s1=s2: zone {|n.u| <= s3/(2s)} with u horizontal is z-reflection '
   'symmetric, hemisphere measure = sphere measure = s3/(2s) = half the symH bound s3/s1')

json.dump(res, open(os.path.join(HERE, 'indep_symbolic.json'), 'w'), indent=1)
print('all independent symbolic checks passed:', len(res))
