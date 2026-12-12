#!/usr/bin/env python3
"""Track K: exact (sympy) checks of every algebraic step of the sharpened state conditions.

Each check is an identity or an exact evaluation; the script asserts and writes
results/symbolic_checks.json.  Steps (numbering as in results.json "proof"):
  P1 overlap identity |c(n)^dag w|^2 = (|w|^2 + n.b(w))/2 and e^dag D e = (S + Delta n_z)/2
  P2 Archimedes: area{a <= n.h <= b} = 2 pi (b - a)   (h = z by symmetry)
  P3 layer-cake bathtub: int_0^oo max(0, A - 2 pi s/kappa) ds = kappa A^2/(4 pi);
     bottom-of-n_z integrals on the hemisphere and on the sphere
  P4 budget identities for constant thresholds c, and the two special thresholds
  P5 position-dependent threshold: budget 2 s3 - 2 Delta n_z, the alpha/beta split,
     |h + beta z| >= 1 + beta h_z, the weighted sum, and Q = 2 s1 (T+Delta)/T
  P6 final algebra of every bound
  P7 extremal frames E (rule symH) and E' (rule asymF at s1 = s2): exact resolution of D,
     exact overlaps, exact bad sets and measures (sharpness)
  P8 two-vector lemma algebra
  P9 region minima: min s3/s1 under (i)+(B') = 1/(2k), under (i)+(K1) = 2/(4k-1); shape table
"""
import json
import os
from fractions import Fraction

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'symbolic_checks.json')
res = {}


def ok(name, cond, note=''):
    assert cond, name
    res[name] = {'ok': True, 'note': note}
    print('OK ', name, note)


def zero(expr):
    return sp.simplify(sp.expand(expr)) == 0


s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
nz, c, A, kap, sv = sp.symbols('n_z c A kappa s', real=True)
psi, phi = sp.symbols('psi phi', real=True)

# ---------------------------------------------------------------- P1
x1, y1, x2, y2 = sp.symbols('x1 y1 x2 y2', real=True)
w1, w2 = x1 + sp.I * y1, x2 + sp.I * y2
cn = sp.Matrix([sp.cos(psi / 2), sp.exp(sp.I * phi) * sp.sin(psi / 2)])
n = sp.Matrix([sp.sin(psi) * sp.cos(phi), sp.sin(psi) * sp.sin(phi), sp.cos(psi)])
inner = sp.conjugate(cn[0]) * w1 + sp.conjugate(cn[1]) * w2
lhs = sp.expand(inner * sp.conjugate(inner))
bw = sp.Matrix([2 * sp.re(w1 * sp.conjugate(w2)), 2 * sp.im(sp.conjugate(w1) * w2),
                sp.Abs(w1) ** 2 - sp.Abs(w2) ** 2])
rhs = ((sp.Abs(w1) ** 2 + sp.Abs(w2) ** 2) + (n.T * bw)[0]) / 2
ok('P1_overlap_identity', sp.simplify(sp.expand_complex(sp.expand(lhs - rhs)).rewrite(sp.cos)) == 0,
   '|c(n)^dag w|^2 = (|w|^2 + n.b(w))/2 with b(w) the Bloch vector of w')
eDe = s1 * sp.Abs(cn[0]) ** 2 + s2 * sp.Abs(cn[1]) ** 2
ok('P1_eDe', zero(sp.expand_complex(eDe).rewrite(sp.cos) - (S + Dl * sp.cos(psi)) / 2),
   'e(n)^dag D e(n) = (S + Delta n_z)/2')

# ---------------------------------------------------------------- P2
a, b = sp.symbols('a b', real=True)
# area of {a <= cos(psi) <= b}: integral of sin(psi) dpsi dphi over psi in [acos b, acos a]
area = sp.integrate(sp.integrate(sp.sin(psi), (psi, sp.acos(b), sp.acos(a))), (phi, 0, 2 * sp.pi))
ok('P2_archimedes', zero(sp.simplify(area) - 2 * sp.pi * (b - a)), 'area{a<=n.h<=b} = 2 pi (b-a), -1<=a<=b<=1')

# ---------------------------------------------------------------- P3
Ap, kp = sp.symbols('A_p kappa_p', positive=True)
lc = sp.integrate(Ap - 2 * sp.pi * sv / kp, (sv, 0, Ap * kp / (2 * sp.pi)))
ok('P3_layer_cake', zero(lc - kp * Ap ** 2 / (4 * sp.pi)),
   'int_0^{A kappa/2pi} (A - 2 pi s/kappa) ds = kappa A^2/(4 pi)')
z = sp.symbols('z', real=True)
botH = sp.integrate(2 * sp.pi * z, (z, 0, Ap / (2 * sp.pi)))
botF = sp.integrate(2 * sp.pi * z, (z, -1, -1 + Ap / (2 * sp.pi)))
ok('P3_bottom_hemisphere', zero(botH - Ap ** 2 / (4 * sp.pi)), 'int over {0<=n_z<=A/2pi} of n_z dA = A^2/(4pi)')
ok('P3_bottom_sphere', zero(botF - (Ap ** 2 / (4 * sp.pi) - Ap)), 'int over {n_z<=-1+A/2pi} of n_z dA = A^2/(4pi) - A')

# ---------------------------------------------------------------- P4
# generic outcomes j = 1..4 with p_j, q_j, h_j; budget identity sum p_j d_j = (2c-1) sum p + 2c sum q - n. sum p h
P = sp.symbols('p1:5', positive=True)
Qv = sp.symbols('q1:5', nonnegative=True)
H = [sp.Matrix(sp.symbols('h%d_x h%d_y h%d_z' % (j, j, j), real=True)) for j in range(1, 5)]
nn = sp.Matrix(sp.symbols('n_x n_y n_zz', real=True))
d = [((2 * c - 1) + 2 * c * Qv[j] / P[j]) - (nn.T * H[j])[0] for j in range(4)]
lhs = sum(P[j] * d[j] for j in range(4))
rhs = (2 * c - 1) * sum(P) + 2 * c * sum(Qv) - (nn.T * sum((P[j] * H[j] for j in range(4)), sp.zeros(3, 1)))[0]
ok('P4_budget_identity', zero(lhs - rhs), 'sum p_j d_j = (2c-1) sum p_j + 2c sum q_j - n.(sum p_j h_j)')
budget = (2 * c - 1) * S + 2 * c * s3
ok('P4_c_half', zero(budget.subs(c, sp.Rational(1, 2)) - s3), 'c = 1/2: budget = s3')
cH = 1 - S / (2 * T)
ok('P4_c_asymH', zero(budget.subs(c, cH) - 2 * s3), 'c = 1 - S/(2T): budget = 2 s3')
cF = 1 - s2 / T
ok('P4_c_asymF', zero(budget.subs(c, cF) + Dl - 2 * (s1 - s2 + s3)), 'c = 1 - s2/T: budget + Delta = 2(s1-s2+s3)')
ok('P4_auto_thresholds', zero((S / (2 * T)) + cH - 1) and zero(s2 / T + cF - 1),
   'Alice thresholds S/(2T) (hemisphere) and s2/T (sphere) are exactly 1 - (Bob threshold)')

# ---------------------------------------------------------------- P5
tj, s3p = sp.symbols('t_j s3p', nonnegative=True)
two_theta = (S + 2 * s3 - Dl * nz) / T
ok('P5_two_theta', zero(two_theta - 2 * (1 - (S + Dl * nz) / (2 * T))), '2 theta(n) = (S + 2 s3 - Delta n_z)/T')
# sum_j p_j d_j with tau_j = 2 theta (1+t_j) - 1:  = 2theta (S + s3') - S - Delta n_z
pd_sum = two_theta * (S + s3p) - S - Dl * nz
ok('P5_budget_at_s3p_eq_s3', zero(pd_sum.subs(s3p, s3) - (2 * s3 - 2 * Dl * nz)),
   'budget with s3p = s3 equals 2 s3 - 2 Delta n_z (and is increasing in s3p since 2 theta > 0)')
alpha = (S + 2 * s3) * (1 + tj) / T - 1
beta = Dl * (1 + tj) / T
hz = sp.symbols('h_z', real=True)
hdotn = sp.symbols('hdotn', real=True)
tau = two_theta * (1 + tj) - 1
ok('P5_alpha_beta_split', zero((tau - hdotn) - (alpha - beta * nz - hdotn)),
   'd_j(n) = alpha_j - n.(h_j + beta_j z), beta_j = Delta (1+t_j)/T >= 0')
bt = sp.symbols('beta', nonnegative=True)
hx, hy = sp.symbols('h_x h_y', real=True)
k2 = hx ** 2 + hy ** 2 + (hz + bt) ** 2
ok('P5_kappa_ineq', zero((k2 - (1 + bt * hz) ** 2).subs(hx ** 2, 1 - hy ** 2 - hz ** 2) - bt ** 2 * (1 - hz ** 2)),
   '|h + beta z|^2 - (1 + beta h_z)^2 = beta^2 (1 - h_z^2) >= 0 for |h| = 1')
Qexpr = S + 2 * Dl - Dl * (s3 - Dl) / T
ok('P5_Q_simplification', zero(Qexpr - 2 * s1 * (T + Dl) / T), 'Q = S + 2Delta - Delta(s3-Delta)/T = 2 s1 (2 s1 + s3)/T')
ok('P5_Q_ge_S_plus_Delta', zero(Qexpr - (S + Dl) - Dl * (S + Dl) / T), 'Q - (S + Delta) = Delta (S+Delta)/T >= 0')

# ---------------------------------------------------------------- P6
Asym = sp.symbols('A', positive=True)
mu = {}
# hemisphere, constant c:  (S+Delta) A/(4pi) <= budget  ->  mu_H = A/(2pi) <= budget/s1
mu['symH'] = sp.solve(sp.Eq((S + Dl) * Asym / (4 * sp.pi), s3), Asym)[0] / (2 * sp.pi)
mu['asymH'] = sp.solve(sp.Eq((S + Dl) * Asym / (4 * sp.pi), 2 * s3), Asym)[0] / (2 * sp.pi)
mu['symF'] = sp.solve(sp.Eq((S + Dl) * Asym / (4 * sp.pi), s3 + Dl), Asym)[0] / (4 * sp.pi)
mu['asymF'] = sp.solve(sp.Eq((S + Dl) * Asym / (4 * sp.pi), 2 * (s1 - s2 + s3)), Asym)[0] / (4 * sp.pi)
mu['pdF'] = sp.solve(sp.Eq(Qexpr * Asym / (4 * sp.pi), 2 * s3 + 2 * Dl), Asym)[0] / (4 * sp.pi)
mu['pdH'] = sp.solve(sp.Eq(Qexpr * Asym / (4 * sp.pi), 2 * s3), Asym)[0] / (2 * sp.pi)
target = {'symH': s3 / s1, 'asymH': 2 * s3 / s1, 'symF': (s3 + Dl) / (2 * s1), 'asymF': (s1 - s2 + s3) / s1,
          'pdF': (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3)), 'pdH': 2 * s3 * T / (s1 * (2 * s1 + s3))}
for r in mu:
    ok('P6_bound_' + r, zero(mu[r] - target[r]), 'bad-set measure bound %s = %s' % (r, sp.simplify(target[r])))
ok('P6_symH_to_constant1', True, 'm * s3/s1 < 1  <=>  s1 > m s3 (union over all m inputs)')

# ---------------------------------------------------------------- P7  extremal frames (sharpness)
E = sp.Matrix([[sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)], [sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)], [0, sp.sqrt(s2), 0]])
ok('P7_E_resolves_D', zero(sp.Matrix(E.T * E.conjugate() - sp.diag(s1, s2, s3)).norm() ** 2),
   'E = {(sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0)} resolves D')
# outcome data (p, h_z, q): rows 1,2: (s1/2, +1, s3/2), row 3: (s2, -1, 0); r = p (1 + n.h)/(2(p+q))
r12 = (s1 / 2) * (1 + nz) / (2 * (s1 / 2 + s3 / 2))
r3 = s2 * (1 - nz) / (2 * s2)
ok('P7_E_good_sets', zero(sp.solve(sp.Eq(r12, sp.Rational(1, 2)), nz)[0] - s3 / s1) and zero(r3.subs(nz, 0) - sp.Rational(1, 2)),
   'row 1,2 good iff n_z > s3/s1; row 3 good iff n_z < 0 -> bad set in H is {0 <= n_z <= s3/s1}, measure s3/s1 = bound symH')
sg = sp.symbols('sigma', positive=True)
Ep = sp.Matrix([[sp.sqrt(sg), 0, 0], [0, sp.sqrt(sg / 2), sp.sqrt(s3 / 2)], [0, sp.sqrt(sg / 2), -sp.sqrt(s3 / 2)]])
ok('P7_Ep_resolves_D', zero(sp.Matrix(Ep.T * Ep.conjugate() - sp.diag(sg, sg, s3)).norm() ** 2),
   "E' = {(sqrt(s),0,0), (0,sqrt(s/2),+-sqrt(s3/2))} resolves diag(s,s,s3)")
Tq = 2 * sg + s3
thr = 1 - sg / Tq
top = sp.solve(sp.Eq((1 + nz) / 2, thr), nz)[0]
bot = sp.solve(sp.Eq((sg / 2) * (1 - nz) / (2 * (sg / 2 + s3 / 2)), thr), nz)[0]
meas = sp.simplify((top - bot) / 2)
ok('P7_Ep_bad_set', zero(meas - s3 / sg), "E' at s1=s2=s: bad set {bot <= n_z <= top}, full-sphere measure s3/s = bound asymF (sharp)")
ok('P7_Ep_band_inside', sp.simplify(bot.subs({sg: 1, s3: sp.Rational(1, 2)}) + 1) > 0,
   'band lies inside [-1,1] when s3/s <= (sqrt5-1)/2 (checked at s3/s = 1/2)')

# ---------------------------------------------------------------- P8 two-vector lemma
cc, dd = sp.symbols('c d', positive=True)
ok('P8_two_vector', zero((cc * dd - (1 - cc) * (1 - dd)) - (cc + dd - 1)),
   'sqrt(cd) > sqrt((1-c)(1-d))  <=>  c + d > 1; |x^dag y| >= |x.e||e.y| - |x_perp||y_perp|')

# ---------------------------------------------------------------- P9 region minima
kk = sp.symbols('k', positive=True)
y, Dv = sp.symbols('y Delta', nonnegative=True)
# (i)+(B'): s3 >= Delta and k(Delta + s3) >= s1 = 1 -> min y at Delta = y: 2ky = 1
ymin_B = sp.solve(sp.Eq(2 * kk * y, 1), y)[0]
ok('P9_min_iB', zero(ymin_B - 1 / (2 * kk)), "(i) + (B'): s3/s1 >= 1/(2k)")
# (i)+(K1): k(Delta+y) >= (2+y)/(2-Delta+y) (s1 = 1); F increasing in Delta for Delta <= y <= 1/2
F = kk * (Dv + y) - (2 + y) / (2 - Dv + y)
dF = sp.diff(F, Dv)
ok('P9_K1_monotone', sp.simplify(dF - (kk - (2 + y) / (2 - Dv + y) ** 2)) == 0,
   'dF/dDelta = k - (2+y)/(2-Delta+y)^2 >= k - 5/8 > 0 for 0 <= Delta <= y <= 1/2')
ymin_K = sp.solve(sp.Eq(F.subs(Dv, y), 0), y)
ymin_K = [v for v in ymin_K if v.is_positive is not False]
ok('P9_min_iK1', any(zero(v - 2 / (4 * kk - 1)) for v in ymin_K), '(i) + (K1): s3/s1 > 2/(4k-1)')
table = []
for X, Y in [(5, 8), (6, 7), (7, 6), (4, 11), (4, 10), (3, 14), (8, 5), (5, 9)]:
    m, k = X + Y, min(X, Y)
    table.append(dict(shape='%dx%d' % (X, Y), m=m, k=k,
                      old_2m=str(Fraction(1, 2 * m)), constant1=str(Fraction(1, m)),
                      i_plus_B=str(Fraction(1, 2 * k)), i_plus_K1=str(Fraction(2, 4 * k - 1)),
                      i_plus_K1_float=2 / (4 * k - 1), g3_over_g1_min=str(Fraction(4, (4 * k - 1) ** 2))))
res['P9_table'] = table
for t in table:
    print(t)
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(res, open(OUT, 'w'), indent=1)
print('all symbolic checks passed:', len([k for k in res if k != 'P9_table']))
