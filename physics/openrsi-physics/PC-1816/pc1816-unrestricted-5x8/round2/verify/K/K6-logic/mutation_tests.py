#!/usr/bin/env python3
"""K6 verification: mutation tests of track K's symbolic_checks.py.

For every check of symbolic_checks.py we rebuild the expression exactly as the track does,
evaluate the track's own predicate on (a) the original expression (must pass) and (b) one or
more deliberately wrong variants (a sound, non-vacuous check must FAIL on them).
A check whose predicate still passes on a wrong variant (or that cannot be mutated at all)
is flagged as vacuous / not testing what it claims.

Writes results/mutation_tests.json in this folder only.
"""
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'mutation_tests.json')
rows = []


def record(check, variant, passed, expect_pass):
    good = (passed == expect_pass)
    rows.append(dict(check=check, variant=variant, predicate_passes=bool(passed),
                     expected_to_pass=expect_pass, behaves_as_sound_check=good))
    print('%-28s %-62s pass=%-5s expected=%-5s %s' % (check, variant, passed, expect_pass,
                                                       'ok' if good else '<-- NOT DETECTED'))


def zero(expr):
    return sp.simplify(sp.expand(expr)) == 0


s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
nz, c, sv = sp.symbols('n_z c s', real=True)
psi, phi = sp.symbols('psi phi', real=True)

# ---------------------------------------------------------------- P1 overlap identity
x1, y1, x2, y2 = sp.symbols('x1 y1 x2 y2', real=True)
w1, w2 = x1 + sp.I * y1, x2 + sp.I * y2


def p1_overlap(sign_by=1, sign_bz=1, phase_sign=1, half=sp.Rational(1, 2)):
    cn = sp.Matrix([sp.cos(psi / 2), sp.exp(phase_sign * sp.I * phi) * sp.sin(psi / 2)])
    n = sp.Matrix([sp.sin(psi) * sp.cos(phi), sp.sin(psi) * sp.sin(phi), sp.cos(psi)])
    inner = sp.conjugate(cn[0]) * w1 + sp.conjugate(cn[1]) * w2
    lhs = sp.expand(inner * sp.conjugate(inner))
    bw = sp.Matrix([2 * sp.re(w1 * sp.conjugate(w2)), sign_by * 2 * sp.im(sp.conjugate(w1) * w2),
                    sign_bz * (sp.Abs(w1) ** 2 - sp.Abs(w2) ** 2)])
    rhs = ((sp.Abs(w1) ** 2 + sp.Abs(w2) ** 2) + (n.T * bw)[0]) * half
    return sp.simplify(sp.expand_complex(sp.expand(lhs - rhs)).rewrite(sp.cos)) == 0


record('P1_overlap_identity', 'original', p1_overlap(), True)
record('P1_overlap_identity', 'b_y sign flipped', p1_overlap(sign_by=-1), False)
record('P1_overlap_identity', 'b_z sign flipped', p1_overlap(sign_bz=-1), False)
record('P1_overlap_identity', 'c(n) with exp(-i phi)', p1_overlap(phase_sign=-1), False)
record('P1_overlap_identity', 'factor 1/2 -> 1/3', p1_overlap(half=sp.Rational(1, 3)), False)


def p1_eDe(sgn=1):
    cn = sp.Matrix([sp.cos(psi / 2), sp.exp(sp.I * phi) * sp.sin(psi / 2)])
    eDe = s1 * sp.Abs(cn[0]) ** 2 + s2 * sp.Abs(cn[1]) ** 2
    return zero(sp.expand_complex(eDe).rewrite(sp.cos) - (S + sgn * Dl * sp.cos(psi)) / 2)


record('P1_eDe', 'original', p1_eDe(), True)
record('P1_eDe', '(S - Delta n_z)/2', p1_eDe(-1), False)

# ---------------------------------------------------------------- P2
a, b = sp.symbols('a b', real=True)
area = sp.integrate(sp.integrate(sp.sin(psi), (psi, sp.acos(b), sp.acos(a))), (phi, 0, 2 * sp.pi))
record('P2_archimedes', 'original', zero(sp.simplify(area) - 2 * sp.pi * (b - a)), True)
record('P2_archimedes', 'target pi(b-a)', zero(sp.simplify(area) - sp.pi * (b - a)), False)

# ---------------------------------------------------------------- P3
Ap, kp = sp.symbols('A_p kappa_p', positive=True)
lc = sp.integrate(Ap - 2 * sp.pi * sv / kp, (sv, 0, Ap * kp / (2 * sp.pi)))
record('P3_layer_cake', 'original', zero(lc - kp * Ap ** 2 / (4 * sp.pi)), True)
record('P3_layer_cake', 'target kappa A^2/(2pi)', zero(lc - kp * Ap ** 2 / (2 * sp.pi)), False)
z = sp.symbols('z', real=True)
botH = sp.integrate(2 * sp.pi * z, (z, 0, Ap / (2 * sp.pi)))
botF = sp.integrate(2 * sp.pi * z, (z, -1, -1 + Ap / (2 * sp.pi)))
record('P3_bottom_hemisphere', 'original', zero(botH - Ap ** 2 / (4 * sp.pi)), True)
record('P3_bottom_hemisphere', 'target A^2/(2pi)', zero(botH - Ap ** 2 / (2 * sp.pi)), False)
record('P3_bottom_sphere', 'original', zero(botF - (Ap ** 2 / (4 * sp.pi) - Ap)), True)
record('P3_bottom_sphere', 'target A^2/(4pi) + A', zero(botF - (Ap ** 2 / (4 * sp.pi) + Ap)), False)

# ---------------------------------------------------------------- P4
P = sp.symbols('p1:5', positive=True)
Qv = sp.symbols('q1:5', nonnegative=True)
H = [sp.Matrix(sp.symbols('h%d_x h%d_y h%d_z' % (j, j, j), real=True)) for j in range(1, 5)]
nn = sp.Matrix(sp.symbols('n_x n_y n_zz', real=True))


def p4_budget(qcoef=2):
    d = [((2 * c - 1) + qcoef * c * Qv[j] / P[j]) - (nn.T * H[j])[0] for j in range(4)]
    lhs = sum(P[j] * d[j] for j in range(4))
    rhs = (2 * c - 1) * sum(P) + 2 * c * sum(Qv) - (nn.T * sum((P[j] * H[j] for j in range(4)), sp.zeros(3, 1)))[0]
    return zero(lhs - rhs)


record('P4_budget_identity', 'original', p4_budget(), True)
record('P4_budget_identity', 'tau_j with c q/p instead of 2c q/p', p4_budget(1), False)
budget = (2 * c - 1) * S + 2 * c * s3
record('P4_c_half', 'original', zero(budget.subs(c, sp.Rational(1, 2)) - s3), True)
record('P4_c_half', 'c = 1/2 claimed budget 2 s3', zero(budget.subs(c, sp.Rational(1, 2)) - 2 * s3), False)
cH = 1 - S / (2 * T)
record('P4_c_asymH', 'original', zero(budget.subs(c, cH) - 2 * s3), True)
record('P4_c_asymH', 'c = 1 - S/(3T)', zero(budget.subs(c, 1 - S / (3 * T)) - 2 * s3), False)
cF = 1 - s2 / T
record('P4_c_asymF', 'original', zero(budget.subs(c, cF) + Dl - 2 * (s1 - s2 + s3)), True)
record('P4_c_asymF', 'c = 1 - s1/T', zero(budget.subs(c, 1 - s1 / T) + Dl - 2 * (s1 - s2 + s3)), False)


# P4_auto_thresholds: the track evaluates  S/(2T) + cH - 1  and  s2/T + cF - 1  with cH, cF
# DEFINED as 1 - S/(2T) and 1 - s2/T.  Any pair (x, 1 - x) passes: show it with wrong x.
def p4_auto(xH, xF):
    cHm, cFm = 1 - xH, 1 - xF
    return zero(xH + cHm - 1) and zero(xF + cFm - 1)


record('P4_auto_thresholds', 'original (x = S/(2T), s2/T)', p4_auto(S / (2 * T), s2 / T), True)
record('P4_auto_thresholds', 'WRONG Alice thresholds x = S/T, s1/T (defined as 1-c)',
       p4_auto(S / T, s1 / T), False)
# what the proof actually needs: min over H of a(n) = S/(2T), min over S^2 = s2/T
an = (S + Dl * nz) / (2 * T)
record('needed:min_a_on_H', 'a(0) = S/(2T) (added check)', zero(an.subs(nz, 0) - S / (2 * T)), True)
record('needed:min_a_on_S2', 'a(-1) = s2/T (added check)', zero(an.subs(nz, -1) - s2 / T), True)
record('needed:min_a_on_S2', 'mutant a(-1) = s1/T must fail', zero(an.subs(nz, -1) - s1 / T), False)

# ---------------------------------------------------------------- P5
tj, s3p = sp.symbols('t_j s3p', nonnegative=True)
two_theta = (S + 2 * s3 - Dl * nz) / T
record('P5_two_theta', 'original', zero(two_theta - 2 * (1 - (S + Dl * nz) / (2 * T))), True)
record('P5_two_theta', '2theta with +Delta n_z', zero((S + 2 * s3 + Dl * nz) / T - 2 * (1 - (S + Dl * nz) / (2 * T))), False)
pd_sum = two_theta * (S + s3p) - S - Dl * nz
record('P5_budget_at_s3p_eq_s3', 'original', zero(pd_sum.subs(s3p, s3) - (2 * s3 - 2 * Dl * nz)), True)
record('P5_budget_at_s3p_eq_s3', 'target 2 s3 - Delta n_z', zero(pd_sum.subs(s3p, s3) - (2 * s3 - Dl * nz)), False)
hdotn = sp.symbols('hdotn', real=True)
alpha = (S + 2 * s3) * (1 + tj) / T - 1
beta = Dl * (1 + tj) / T
tau = two_theta * (1 + tj) - 1
record('P5_alpha_beta_split', 'original', zero((tau - hdotn) - (alpha - beta * nz - hdotn)), True)
record('P5_alpha_beta_split', 'beta = Delta/T (no 1+t)', zero((tau - hdotn) - (alpha - Dl / T * nz - hdotn)), False)
bt = sp.symbols('beta', nonnegative=True)
hx, hy, hz = sp.symbols('h_x h_y h_z', real=True)
k2 = hx ** 2 + hy ** 2 + (hz + bt) ** 2
record('P5_kappa_ineq', 'original',
       zero((k2 - (1 + bt * hz) ** 2).subs(hx ** 2, 1 - hy ** 2 - hz ** 2) - bt ** 2 * (1 - hz ** 2)), True)
record('P5_kappa_ineq', 'target beta^2(1+h_z^2)',
       zero((k2 - (1 + bt * hz) ** 2).subs(hx ** 2, 1 - hy ** 2 - hz ** 2) - bt ** 2 * (1 + hz ** 2)), False)
Qexpr = S + 2 * Dl - Dl * (s3 - Dl) / T
record('P5_Q_simplification', 'original', zero(Qexpr - 2 * s1 * (T + Dl) / T), True)
record('P5_Q_simplification', 'target 2 s1 (2 s1 + s2)/T', zero(Qexpr - 2 * s1 * (2 * s1 + s2) / T), False)
record('P5_Q_ge_S_plus_Delta', 'original', zero(Qexpr - (S + Dl) - Dl * (S + Dl) / T), True)
record('P5_Q_ge_S_plus_Delta', 'target Delta S/T', zero(Qexpr - (S + Dl) - Dl * S / T), False)

# ---------------------------------------------------------------- P6
Asym = sp.symbols('A', positive=True)


def mu_of(coef, rhs, area):
    return sp.solve(sp.Eq(coef * Asym / (4 * sp.pi), rhs), Asym)[0] / area


mu = {'symH': mu_of(S + Dl, s3, 2 * sp.pi), 'asymH': mu_of(S + Dl, 2 * s3, 2 * sp.pi),
      'symF': mu_of(S + Dl, s3 + Dl, 4 * sp.pi), 'asymF': mu_of(S + Dl, 2 * (s1 - s2 + s3), 4 * sp.pi),
      'pdF': mu_of(Qexpr, 2 * s3 + 2 * Dl, 4 * sp.pi), 'pdH': mu_of(Qexpr, 2 * s3, 2 * sp.pi)}
target = {'symH': s3 / s1, 'asymH': 2 * s3 / s1, 'symF': (s3 + Dl) / (2 * s1), 'asymF': (s1 - s2 + s3) / s1,
          'pdF': (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3)), 'pdH': 2 * s3 * T / (s1 * (2 * s1 + s3))}
wrong = {'symH': 2 * s3 / s1, 'asymH': s3 / s1, 'symF': (s3 + Dl) / s1, 'asymF': (s1 - s2 + s3) / (2 * s1),
         'pdF': (s1 - s2 + s3) / s1, 'pdH': s3 * T / (s1 * (2 * s1 + s3))}
for r in mu:
    record('P6_bound_' + r, 'original', zero(mu[r] - target[r]), True)
    record('P6_bound_' + r, 'wrong target %s' % wrong[r], zero(mu[r] - wrong[r]), False)
# P6_symH_to_constant1 is ok(name, True, ...): a literal True; there is nothing to mutate.
record('P6_symH_to_constant1', 'literal True in the source (cannot fail)', True, False)

# ---------------------------------------------------------------- P7
E = sp.Matrix([[sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)], [sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)], [0, sp.sqrt(s2), 0]])
record('P7_E_resolves_D', 'original', zero(sp.Matrix(E.T * E.conjugate() - sp.diag(s1, s2, s3)).norm() ** 2), True)
Ebad = sp.Matrix([[sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)], [sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)], [0, sp.sqrt(s2), 0]])
record('P7_E_resolves_D', 'both third components +sqrt(s3/2)',
       zero(sp.Matrix(Ebad.T * Ebad.conjugate() - sp.diag(s1, s2, s3)).norm() ** 2), False)
r12 = (s1 / 2) * (1 + nz) / (2 * (s1 / 2 + s3 / 2))
r3 = s2 * (1 - nz) / (2 * s2)
record('P7_E_good_sets', 'original',
       zero(sp.solve(sp.Eq(r12, sp.Rational(1, 2)), nz)[0] - s3 / s1) and zero(r3.subs(nz, 0) - sp.Rational(1, 2)), True)
r12bad = (s1 / 2) * (1 + nz) / (2 * (s1 / 2))  # q dropped
record('P7_E_good_sets', 'q of rows 1,2 dropped',
       zero(sp.solve(sp.Eq(r12bad, sp.Rational(1, 2)), nz)[0] - s3 / s1) and zero(r3.subs(nz, 0) - sp.Rational(1, 2)), False)
sg = sp.symbols('sigma', positive=True)
Ep = sp.Matrix([[sp.sqrt(sg), 0, 0], [0, sp.sqrt(sg / 2), sp.sqrt(s3 / 2)], [0, sp.sqrt(sg / 2), -sp.sqrt(s3 / 2)]])
record('P7_Ep_resolves_D', 'original', zero(sp.Matrix(Ep.T * Ep.conjugate() - sp.diag(sg, sg, s3)).norm() ** 2), True)
Tq = 2 * sg + s3


def ep_meas(thr):
    top = sp.solve(sp.Eq((1 + nz) / 2, thr), nz)[0]
    bot = sp.solve(sp.Eq((sg / 2) * (1 - nz) / (2 * (sg / 2 + s3 / 2)), thr), nz)[0]
    return sp.simplify((top - bot) / 2), bot


meas, bot = ep_meas(1 - sg / Tq)
record('P7_Ep_bad_set', 'original', zero(meas - s3 / sg), True)
meas_w, _ = ep_meas(sp.Rational(1, 2))
record('P7_Ep_bad_set', 'threshold 1/2 instead of 1 - s/T', zero(meas_w - s3 / sg), False)
record('P7_Ep_band_inside', 'original (one sample point s3/s = 1/2)',
       sp.simplify(bot.subs({sg: 1, s3: sp.Rational(1, 2)}) + 1) > 0, True)
# general statement claimed in the note: bot >= -1 iff s3/s <= (sqrt5-1)/2 (added exact check)
u = sp.symbols('u', positive=True)
botu = sp.simplify(bot.subs({sg: 1, s3: u}))
cond = sp.factor(sp.together(botu + 1))
record('needed:Ep_band_general', 'bot+1 = %s ; numerator zero at u=(sqrt5-1)/2' % cond,
       zero(sp.numer(sp.together(botu + 1)).subs(u, (sp.sqrt(5) - 1) / 2)), True)

# ---------------------------------------------------------------- P8
cc, dd = sp.symbols('c d', positive=True)
record('P8_two_vector', 'original', zero((cc * dd - (1 - cc) * (1 - dd)) - (cc + dd - 1)), True)
record('P8_two_vector', 'target c + d - 2', zero((cc * dd - (1 - cc) * (1 - dd)) - (cc + dd - 2)), False)

# ---------------------------------------------------------------- P9
kk = sp.symbols('k', positive=True)
y, Dv = sp.symbols('y Delta', nonnegative=True)
ymin_B = sp.solve(sp.Eq(2 * kk * y, 1), y)[0]
record('P9_min_iB', 'original', zero(ymin_B - 1 / (2 * kk)), True)
record('P9_min_iB', 'target 1/k', zero(ymin_B - 1 / kk), False)
F = kk * (Dv + y) - (2 + y) / (2 - Dv + y)
dF = sp.diff(F, Dv)
record('P9_K1_monotone', 'original', sp.simplify(dF - (kk - (2 + y) / (2 - Dv + y) ** 2)) == 0, True)
record('P9_K1_monotone', 'target k + (2+y)/(2-Delta+y)^2',
       sp.simplify(dF - (kk + (2 + y) / (2 - Dv + y) ** 2)) == 0, False)
ymin_K = [v for v in sp.solve(sp.Eq(F.subs(Dv, y), 0), y) if v.is_positive is not False]
record('P9_min_iK1', 'original', any(zero(v - 2 / (4 * kk - 1)) for v in ymin_K), True)
record('P9_min_iK1', 'target 2/(4k+1)', any(zero(v - 2 / (4 * kk + 1)) for v in ymin_K), False)

undetected = [r for r in rows if not r['behaves_as_sound_check']]
summary = dict(n_rows=len(rows), n_undetected=len(undetected),
               undetected=[(r['check'], r['variant']) for r in undetected])
print(json.dumps(summary, indent=1))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(dict(rows=rows, summary=summary), open(OUT, 'w'), indent=1)
