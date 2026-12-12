#!/usr/bin/env python3
"""K6 verification: exact (sympy) checks of algebraic steps of track K's proof that
symbolic_checks.py does NOT cover (found by reading results.json "proof" line by line).

G1  r_i <= theta  <=>  n.h_i <= tau_i := 2 theta (1+t_i) - 1   (identity r - theta = (n.h - tau)/(2(1+t)))
G2  |b(w)| = |w|^2 (so |h_i| = 1, used for kappa = 1 in rules 4a-4c and in the kappa inequality)
G3  b(w) = (Tr sx ww^+, Tr sy ww^+, Tr sz ww^+): linear, so sum p_i h_i = Bloch(diag(s1,s2)) = (0,0,Delta)
G4  sum p_i beta_i h_iz = (Delta/T) sum (p_i+q_i) h_iz
G5  sum (p_i+q_i) h_iz - (Delta - s3) = [sum p_i h_iz - Delta] + sum q_i (1+h_iz) + (s3 - sum q_i)  (>= 0)
G6  reduction bathtub -> P6 endpoint, for all six rules (the step P6 takes as its starting point)
G7  k*bound < 1  <=>  the polynomial forms T1..T6 (positive denominators)
G8  implications T5=>T4=>T3, T6=>T2=>T1
G9  2c-1 = s3/T (cH), (Delta+s3)/T (cF), s3/T (pd at Delta=0): tau >= 2c-1 > 0 (Step 6)
G10 region minimum under (i)+T5: g(Delta) = k(Delta+y)(2-Delta+y) has g' = 2k(1-Delta) > 0, g(y) = 4ky;
    and the 5/8 bound claimed in P9_K1_monotone; exact rational spot checks around the vertex
G11 Born rule <alpha beta|psi> = (D^1/2 beta)^+ (D^1/2 conj alpha); frames of E, E' come from orthonormal bases
G12 averaging: e^+ D e / Tr D with the moments (Step 1)
"""
import json
import os
from fractions import Fraction

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'gap_checks.json')
res = {}


def ok(name, cond, note=''):
    res[name] = {'ok': bool(cond), 'note': note}
    print('OK ' if cond else 'FAIL', name, note)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
nz = sp.symbols('n_z', real=True)

# G1
p, q, th, hn = sp.symbols('p q theta hn', real=True)
pp = sp.symbols('pp', positive=True)
qq = sp.symbols('qq', nonnegative=True)
t = qq / pp
r = pp * (1 + hn) / (2 * (pp + qq))
tau = 2 * th * (1 + t) - 1
ok('G1_r_vs_tau', zero(r - th - (hn - tau) / (2 * (1 + t))),
   'r - theta = (n.h - tau)/(2(1+t)) with 1+t > 0, so r <= theta iff n.h <= tau')

# G2, G3
x1, y1, x2, y2 = sp.symbols('x1 y1 x2 y2', real=True)
w = sp.Matrix([x1 + sp.I * y1, x2 + sp.I * y2])
W = w * w.H
sx = sp.Matrix([[0, 1], [1, 0]]); sy = sp.Matrix([[0, -sp.I], [sp.I, 0]]); sz = sp.Matrix([[1, 0], [0, -1]])
bw = sp.Matrix([2 * sp.re(w[0] * sp.conjugate(w[1])), 2 * sp.im(sp.conjugate(w[0]) * w[1]),
                sp.Abs(w[0]) ** 2 - sp.Abs(w[1]) ** 2])
btr = sp.Matrix([sp.expand((sx * W).trace()), sp.expand((sy * W).trace()), sp.expand((sz * W).trace())])
ok('G3_bloch_is_pauli_trace', all(zero(sp.expand_complex(bw[i] - btr[i])) for i in range(3)),
   'b(w) = Tr(sigma ww^+) (linear in ww^+)')
M = sp.diag(s1, s2)
ok('G3_moment_bloch', [sp.simplify((sx * M).trace()), sp.simplify((sy * M).trace()), sp.simplify((sz * M).trace())]
   == [0, 0, s1 - s2] and zero(M.trace() - S),
   'sum_i w_i w_i^+ = diag(s1,s2) => sum p_i = S, sum p_i h_i = (0,0,Delta)')
nb2 = sp.expand_complex(bw.dot(bw))
ok('G2_bloch_norm', zero(nb2 - (x1 ** 2 + y1 ** 2 + x2 ** 2 + y2 ** 2) ** 2), '|b(w)|^2 = |w|^4, so |h| = 1')

# G4, G5 (4 generic outcomes)
P = sp.symbols('p1:5', positive=True)
Qv = sp.symbols('q1:5', nonnegative=True)
Hz = sp.symbols('hz1:5', real=True)
beta = [Dl * (1 + Qv[j] / P[j]) / T for j in range(4)]
ok('G4_beta_sum', zero(sum(P[j] * beta[j] * Hz[j] for j in range(4)) - Dl / T * sum((P[j] + Qv[j]) * Hz[j] for j in range(4))),
   'sum p_i beta_i h_iz = (Delta/T) sum (p_i+q_i) h_iz')
lhs = sum((P[j] + Qv[j]) * Hz[j] for j in range(4)) - (Dl - s3)
rhs = (sum(P[j] * Hz[j] for j in range(4)) - Dl) + sum(Qv[j] * (1 + Hz[j]) for j in range(4)) + (s3 - sum(Qv))
ok('G5_lower_bound_decomp', zero(lhs - rhs),
   'sum(p+q)h_z - (Delta - s3) = 0 + sum q(1+h_z) + (s3 - sum q) >= 0 ; times Delta/T >= 0 gives Step 4d bound')

# G6 reduction: K A^2/(4pi) <= b0 A - b1 int_B n_z, int_B n_z >= A^2/(4pi) - [sphere] A
Asym = sp.symbols('A', positive=True)
Kc = S
Kpd = S - Dl * (s3 - Dl) / T
rules = {  # K, b0, b1, sphere?
    'symH': (Kc, s3, Dl, False), 'symF': (Kc, s3, Dl, True),
    'asymH': (Kc, 2 * s3, Dl, False), 'asymF': (Kc, 2 * s3 + Dl, Dl, True),
    'pdH': (Kpd, 2 * s3, 2 * Dl, False), 'pdF': (Kpd, 2 * s3, 2 * Dl, True)}
target = {'symH': s3 / s1, 'asymH': 2 * s3 / s1, 'symF': (s3 + Dl) / (2 * s1), 'asymF': (s1 - s2 + s3) / s1,
          'pdF': (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3)), 'pdH': 2 * s3 * T / (s1 * (2 * s1 + s3))}
# budget constant parts from the general formula (2c-1) S + 2c s3 (P4) for the constant rules
c = sp.symbols('c', real=True)
gen = (2 * c - 1) * S + 2 * c * s3
cvals = {'symH': sp.Rational(1, 2), 'symF': sp.Rational(1, 2), 'asymH': 1 - S / (2 * T), 'asymF': 1 - s2 / T}
for rname, (K, b0, b1, sphere) in rules.items():
    # with int_B n_z >= L(A), b1 >= 0:  K A^2/4pi <= b0 A - b1 L(A)
    L = Asym ** 2 / (4 * sp.pi) - (Asym if sphere else 0)
    ineq = sp.expand(b0 * Asym - b1 * L - K * Asym ** 2 / (4 * sp.pi))  # must be >= 0
    # ineq = A * (lin0 - lin1 * A); bad-set area bound A <= lin0/lin1
    poly = sp.Poly(sp.expand(ineq / Asym), Asym)
    coeffs = poly.all_coeffs()
    lin1, lin0 = -coeffs[0], coeffs[1]
    Amax = sp.simplify(lin0 / lin1)
    mu = sp.simplify(Amax / (4 * sp.pi if sphere else 2 * sp.pi))
    good = zero(mu - target[rname])
    note = 'A <= %s ; mu <= %s' % (sp.factor(Amax), sp.factor(mu))
    if rname in cvals:
        good = good and zero(gen.subs(c, cvals[rname]) - b0)
        note += ' ; b0 matches (2c-1)S+2c s3 at c=%s' % cvals[rname]
    ok('G6_reduction_' + rname, good and zero(lin1 - (K + b1) / (4 * sp.pi)), note)
ok('G6_Kpd_plus_2Delta_is_Q', zero(Kpd + 2 * Dl - (S + 2 * Dl - Dl * (s3 - Dl) / T)), 'K_pd + 2 Delta = Q')

# G7 union bound -> polynomial theorems
k, m = sp.symbols('k m', positive=True)
polys = {'T1': (m, 'symH', m * s3 - s1), 'T2': (k, 'asymH', 2 * k * s3 - s1),
         'T3': (m, 'symF', m * (s1 - s2 + s3) - 2 * s1), 'T4': (k, 'asymF', k * (s1 - s2 + s3) - s1),
         'T5': (k, 'pdF', k * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3)),
         'T6': (k, 'pdH', 2 * k * s3 * T - s1 * (2 * s1 + s3))}
for name, (mult, rname, pol) in polys.items():
    expr = sp.together(mult * target[rname] - 1)
    num, den = sp.fraction(expr)
    # den must be a positive monomial/product, num must equal pol times a positive constant
    ratio = sp.simplify(num / pol)
    ok('G7_union_' + name, ratio.is_positive is True and sp.simplify(den).is_positive is True,
       'mult*bound - 1 = (%s)/(%s), ratio num/poly = %s' % (sp.factor(num), sp.factor(den), ratio))

# G8 implications
P5 = k * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3)
P4 = k * (s1 - s2 + s3) - s1
ok('G8_T5_implies_T4', zero(P4 * (2 * s1 + s3) - (P5 + k * (s1 - s2 + s3) * Dl)),
   '(2s1+s3)*[k(D+s3)-s1] = T5poly + k(D+s3)*Delta >= T5poly > 0')
P6 = 2 * k * s3 * T - s1 * (2 * s1 + s3)
P2 = 2 * k * s3 - s1
ok('G8_T6_implies_T2', zero(P2 * (2 * s1 + s3) - (P6 + 2 * k * s3 * Dl)),
   '(2s1+s3)*[2k s3 - s1] = T6poly + 2k s3 Delta')
ok('G8_T4_T3_T2_T1', zero(m * (s1 - s2 + s3) - 2 * s1 - (2 * P4 + (m - 2 * k) * (s1 - s2 + s3))) and
   zero(m * s3 - s1 - (P2 + (m - 2 * k) * s3)), 'm >= 2k gives T4=>T3 and T2=>T1')

# G9 thresholds for Step 6
cH, cF = 1 - S / (2 * T), 1 - s2 / T
ok('G9_tau_floor', zero(2 * cH - 1 - s3 / T) and zero(2 * cF - 1 - (Dl + s3) / T) and
   zero((2 * (1 - (S + Dl * nz) / (2 * T)) - 1).subs(s2, s1) - s3 / (2 * s1 + s3)),
   '2c-1 = s3/T (asymH), (Delta+s3)/T (asymF), s3/T (pd at Delta=0): all > 0, so tau_i >= 2c-1 > 0')

# G10 region minimum
y, D = sp.symbols('y Delta', nonnegative=True)
g = k * (D + y) * (2 - D + y)
ok('G10_g_derivative', zero(sp.diff(g, D) - 2 * k * (1 - D)) and zero(g.subs(D, y) - 4 * k * y),
   "T5 at s1=1: g(Delta) > 2+y; g' = 2k(1-Delta) > 0 on [0,y], g(y) = 4ky -> need 4ky > 2+y, y > 2/(4k-1)")
ok('G10_T5_at_s1_1', zero(P5.subs({s1: 1, s2: 1 - D, s3: y}) - (g - (2 + y))), 'T5 polynomial at s1=1 equals g - (2+y)')
bound58 = (2 + y) / 4 - (2 + y) / (2 - D + y) ** 2
ok('G10_5_8_bound', zero(bound58 - (2 + y) * ((2 - D + y) ** 2 - 4) / (4 * (2 - D + y) ** 2)),
   '(2+y)/(2-D+y)^2 <= (2+y)/4 <= 5/8 when 2-D+y >= 2 and y <= 1/2')
spot = []
for kk in range(2, 9):
    yv = Fraction(2, 4 * kk - 1)
    # at y = 2/(4k-1): max over Delta in [0,y] of g - (2+y) equals 0 at Delta=y (not attained, strict (i))
    val_at_vertex = kk * (2 * yv) * 2 - (2 + yv)
    # just above: y = yv*(1+1/10^6), Delta = y*(1-1/10^7): T5 satisfied and (i) satisfied
    y2 = yv * (1 + Fraction(1, 10 ** 6)); D2 = y2 * (1 - Fraction(1, 10 ** 7))
    t5 = kk * (D2 + y2) * (2 - D2 + y2) - (2 + y2)
    # just below: y = yv*(1-1/10^6), any Delta<=y fails: check at Delta=y (the max)
    y3 = yv * (1 - Fraction(1, 10 ** 6))
    t5b = kk * (2 * y3) * 2 - (2 + y3)
    spot.append(dict(k=kk, vertex=str(yv), g_minus_rhs_at_vertex=str(val_at_vertex), above_ok=t5 > 0 and D2 < y2,
                     below_max_negative=t5b < 0, s2_ge_s3_at_vertex=(1 - yv) >= yv))
ok('G10_spot_checks', all(sv['g_minus_rhs_at_vertex'] == '0' and sv['above_ok'] and sv['below_max_negative']
                          and sv['s2_ge_s3_at_vertex'] for sv in spot), 'exact rational spot checks k=2..8')
res['G10_spot'] = spot

# G11 Born rule and orthonormal-basis origin of E, E'
a = sp.Matrix(sp.symbols('a1:4', complex=True)); bb = sp.Matrix(sp.symbols('b1:4', complex=True))
sq = sp.diag(sp.sqrt(s1), sp.sqrt(s2), sp.sqrt(s3))
amp = sum([s1, s2, s3][i] * sp.conjugate(a[i]) * sp.conjugate(bb[i]) for i in range(3))
ok('G11_born_rule', zero(amp - ((sq * bb).H * (sq * a.conjugate()))[0]),
   '<alpha beta|psi> = sum s_i conj(a_i) conj(b_i) = (D^1/2 beta)^+ (D^1/2 conj alpha)')
Dh = sp.diag(sp.sqrt(s1), sp.sqrt(s2), sp.sqrt(s3))
basisE = [sp.Matrix([1, 0, 1]) / sp.sqrt(2), sp.Matrix([1, 0, -1]) / sp.sqrt(2), sp.Matrix([0, 1, 0])]
basisEp = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 1]) / sp.sqrt(2), sp.Matrix([0, 1, -1]) / sp.sqrt(2)]
Erows = [Dh * v for v in basisE]; Eprows = [Dh * v for v in basisEp]
on = lambda B: all(zero((B[i].H * B[j])[0] - (1 if i == j else 0)) for i in range(3) for j in range(3))
ok('G11_E_from_ONB', on(basisE) and all(zero(e_) for e_ in (sum((r_ * r_.H for r_ in Erows), sp.zeros(3)) - sp.diag(s1, s2, s3))),
   'E = D^1/2 {(1,0,+-1)/sqrt2, (0,1,0)}: filtered frame of an orthonormal basis')
ok('G11_Ep_from_ONB', on(basisEp) and all(zero(e_) for e_ in (sum((r_ * r_.H for r_ in Eprows), sp.zeros(3)) - sp.diag(s1, s2, s3))),
   "E' = D^1/2 {(1,0,0), (0,1,+-1)/sqrt2} for general s (track checks only s1 = s2)")

# G12 averaging
ok('G12_averaging_trace', zero(sp.diag(s1, s2, s3).trace() - T), 'sum |v_i|^2 = Tr D = T; max r >= e^+De/T = a(n)')

# G13 meridian coverings (section 3 of the report; not in symbolic_checks.py)
# symmetric frame at s=(s,s,s3): outcomes (p=s, h=+-u, q=s3/2) (each realised as a +- pair)
sS, s3S = sp.symbols('sS s3S', positive=True)
tS = (s3S / 2) / sS
TS = 2 * sS + s3S
tau_half = 2 * sp.Rational(1, 2) * (1 + tS) - 1
tau_asym = 2 * (1 - sS / TS) * (1 + tS) - 1
ok('G13_symmetric_zone_half', zero(tau_half - s3S / (2 * sS)), 'theta=1/2: bad set {|n.u| <= s3/(2s)}; m zones cover H iff s3/s >= 2 sin(pi/2m)')
ok('G13_symmetric_zone_asym', zero(tau_asym - s3S / sS), 'theta=1-s/T: bad set {|n.u| <= s3/s}; k zones cover S^2 iff s3/s >= sin(pi/2k)')
# open-lead closed form (conjecture algebra only): band frame E' on Delta = y (s1=1), rule pdF
yy, kq = sp.symbols('yy kq', positive=True)
top = yy / (2 + yy); botb = -3 * yy / (2 - 3 * yy)
mu_band = (top - botb) / 2
roots = sp.solve(sp.Eq(kq * mu_band, 1), yy)
target_root = sp.Rational(2, 3) * (sp.sqrt((kq + 1) ** 2 + 3) - (kq + 1))
ok('G13_band_closed_form', any(zero(rr - target_root) for rr in roots) and
   sp.nsimplify(mu_band.subs(yy, sp.Rational(2, 19))) == sp.Rational(19, 160),
   "E' value on Delta=y: k mu = 1 <=> 3y^2+4(k+1)y-4=0; at 5x8 vertex mu = 19/160 (conjecture algebra only)")

n_fail = sum(1 for kx, v in res.items() if isinstance(v, dict) and 'ok' in v and not v['ok'])
print('gap checks: %d, failures: %d' % (sum(1 for v in res.values() if isinstance(v, dict) and 'ok' in v), n_fail))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(res, open(OUT, 'w'), indent=1, default=str)
