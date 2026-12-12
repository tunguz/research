#!/usr/bin/env python3
"""K3 independent EXACT checks (sympy).  Own derivation; does not import or run any track-K code.

Overlaps are computed directly from the common ray e(n) = (cos(psi/2), e^{i phi} sin(psi/2), 0),
NOT from the Bloch formula used by the track.  Trigonometric identities are verified as polynomial
identities modulo the circle relations c^2+d^2=1 (c=cos(psi/2), d=sin(psi/2)), cp^2+sp^2=1
(e^{i phi}=cp+i sp) and ca^2+sa^2=1 (rotation angle alpha).  The three relations have pairwise
coprime leading monomials (lex c>cp>ca>d>sp>sa), so they form a Groebner basis and the normal form
is canonical: an identity holds on the real torus iff its normal form is 0.

Setting s1 = s2 = a^2, s3 = b^2 (a, b > 0).  n = (2cd cp, 2cd sp, c^2-d^2).
Writes results/exact_k3.json.
"""
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'exact_k3.json')
res = {}
ALLOK = [True]


def record(name, ok, note):
    ok = bool(ok)
    res[name] = {'ok': ok, 'note': note}
    if not ok:
        ALLOK[0] = False
    print(('OK   ' if ok else 'FAIL ') + name + ' : ' + note, flush=True)


c, cp, ca, d, spn, sa = sp.symbols('c cp ca d sp sa', real=True)
a, b = sp.symbols('a b', positive=True)
GENS = (c, cp, ca, d, spn, sa)
RELS = [c ** 2 + d ** 2 - 1, cp ** 2 + spn ** 2 - 1, ca ** 2 + sa ** 2 - 1]


def nf(expr):
    """Canonical normal form modulo the circle relations (expr polynomial in GENS, coefficients in Q(a,b,i,sqrt2))."""
    expr = sp.expand(expr)
    if expr == 0:
        return sp.Integer(0)
    num, den = sp.fraction(sp.together(expr))
    num = sp.expand(num)
    _, r = sp.reduced(num, RELS, *GENS, order='lex')
    return sp.simplify(sp.expand(r) / den)


def is_zero(expr):
    return nf(expr) == 0


I = sp.I
e = sp.Matrix([c, (cp + I * spn) * d, 0])            # common ray in the top block
n = sp.Matrix([2 * c * d * cp, 2 * c * d * spn, c ** 2 - d ** 2])
nz = n[2]


def overlap2(v):
    """|e(n)^dag v|^2 computed directly."""
    inner = sum(sp.conjugate(e[i]) * v[i] for i in range(3))
    return sp.expand(inner * sp.conjugate(inner))


def norm2(v):
    return sp.simplify(sum(v[i] * sp.conjugate(v[i]) for i in range(3)))


def resolves(rows, Dd):
    M = sp.zeros(3, 3)
    for v in rows:
        vv = sp.Matrix(v)
        M += vv * vv.H
    return all(is_zero(M[i, j] - (Dd[i] if i == j else 0)) for i in range(3) for j in range(3))


# sanity: the parametrisation gives a unit vector, and e has Bloch vector n
record('S0_unit_n', is_zero((n.T * n)[0] - 1), '|n|^2 = 1 for n = (2cd cp, 2cd sp, c^2-d^2)')
bl = sp.Matrix([2 * sp.re(sp.conjugate(e[0]) * e[1]), 2 * sp.im(sp.conjugate(e[0]) * e[1]),
                e[0] * sp.conjugate(e[0]) - e[1] * sp.conjugate(e[1])])
record('S0_bloch_of_e', all(is_zero(sp.expand(bl[i] - n[i])) for i in range(3)), 'Bloch vector of c(n) is n')

s, s3 = a ** 2, b ** 2
T = 2 * s + s3
theta_asym = 1 - s / T          # rule asymF (=pdF at s1=s2): 1 - s2/T ;  automatic party threshold a(n)=s/T
theta_half = sp.Rational(1, 2)
rt2 = sp.sqrt(2)

# ------------------------------------------------------------------ (a) E' at s1 = s2
Ep = [(a, 0, 0), (0, a / rt2, b / rt2), (0, a / rt2, -b / rt2)]
record('A1_Ep_resolves_D', resolves(Ep, [s, s, s3]), "E' = {(sqrt s,0,0),(0,sqrt(s/2),+-sqrt(s3/2))} resolves diag(s,s,s3)")
beta = [sp.Matrix(v).multiply_elementwise(sp.Matrix([1 / a, 1 / a, 1 / b])) for v in Ep]
G = sp.zeros(3, 3)
for bb in beta:
    G += bb * bb.H
record('A1_Ep_is_orthonormal_basis', sp.simplify(G - sp.eye(3)) == sp.zeros(3, 3) and
       all(sp.simplify((beta[i].H * beta[j])[0]) == 0 for i in range(3) for j in range(3) if i < j),
       "E' = D^1/2 beta with beta an orthonormal basis (projective measurement)")
N = [overlap2(sp.Matrix(v)) for v in Ep]
tgt = [s * (1 + nz) / 2, (s / 2) * (1 - nz) / 2, (s / 2) * (1 - nz) / 2]
record('A2_Ep_overlaps', all(is_zero(N[i] - tgt[i]) for i in range(3)),
       "|e^dag v|^2 = s(1+n_z)/2, (s/2)(1-n_z)/2 (x2), from the qubit ray directly")
z = sp.symbols('z', real=True)
r1 = (s * (1 + z) / 2) / norm2(sp.Matrix(Ep[0]))
r2 = ((s / 2) * (1 - z) / 2) / norm2(sp.Matrix(Ep[1]))
top = sp.solve(sp.Eq(r1, theta_asym), z)[0]
bot = sp.solve(sp.Eq(r2, theta_asym), z)[0]
# r1 increasing in z, r2 decreasing in z -> bad set (all r <= theta) = {bot <= n_z <= top}
record('A3_Ep_monotone', sp.simplify(sp.diff(r1, z)) > 0 and sp.simplify(-sp.diff(r2, z)) > 0,
       'r1 increasing, r2=r3 decreasing in n_z, so the bad set is the zone {bot <= n_z <= top}')
record('A4_Ep_top_bot', sp.simplify(top - s3 / T) == 0 and sp.simplify(bot + s3 * (3 * s + 2 * s3) / (s * T)) == 0,
       "top = s3/(2s+s3), bot = -s3(3s+2s3)/(s(2s+s3))")
record('A5_Ep_measure', sp.simplify((top - bot) / 2 - s3 / s) == 0,
       "zone width 2 s3/s, uniform sphere measure (Archimedes: width/2) = s3/s when the zone lies in [-1,1]")
x = sp.symbols('x', positive=True)    # x = s3/s
botx = sp.simplify(bot.subs(b, a * sp.sqrt(x)))
crit = sp.solve(sp.Eq(botx, -1), x)
record('A6_Ep_range', crit == [(sp.sqrt(5) - 1) / 2] and sp.simplify(sp.diff(botx, x)) < 0,
       "bot >= -1 iff s3/s <= (sqrt5-1)/2 = 0.618...; for larger s3/s the zone is clipped")
clipped = sp.simplify((top.subs(b, a * sp.sqrt(x)) + 1) / 2)
record('A7_Ep_clipped_measure', sp.simplify(clipped - (1 + x) / (2 + x)) == 0 and
       sp.simplify(clipped.subs(x, 1)) == sp.Rational(2, 3),
       "for s3/s > 0.618 the E' bad set measure is (1+x)/(2+x) < x (e.g. 2/3 < 1 at s3=s): E' attains the bound only for s3/s <= 0.618")
# one-input bounds behind T4/T5 at s1=s2
s1g, s2g, s3g = sp.symbols('s1 s2 s3', positive=True)
Tg = s1g + s2g + s3g
Dl = s1g - s2g
Q = 2 * s1g * (2 * s1g + s3g) / Tg
bT4 = (s1g - s2g + s3g) / s1g
bT5 = 2 * (s3g + Dl) / Q
record('A8_bounds_at_equal', sp.simplify(bT4.subs(s2g, s1g) - s3g / s1g) == 0 and sp.simplify(bT5.subs(s2g, s1g) - s3g / s1g) == 0,
       'per-input bounds of rules 4c (T4) and 4d (T5) both equal s3/s1 at s1 = s2')
kk = sp.symbols('k', positive=True)
T5 = s1g * (2 * s1g + s3g) - kk * (s1g - s2g + s3g) * (s1g + s2g + s3g)
record('A9_T5_at_equal', sp.factor(T5.subs(s2g, s1g)) == sp.factor((2 * s1g + s3g) * (s1g - kk * s3g)),
       'T5 at s1=s2 factors as (2s1+s3)(s1 - k s3) < 0, i.e. s3/s1 > 1/k: the union bound stops exactly at 1/k')

# ------------------------------------------------------------------ symmetric E' (= symmetric E at s1=s2), axis z
symEp = [(a / rt2, 0, b / 2), (a / rt2, 0, -b / 2), (0, a / rt2, b / 2), (0, a / rt2, -b / 2)]
record('B1_symEp_resolves_D', resolves(symEp, [s, s, s3]), 'symmetric E\' {(sqrt(s/2),0,+-sqrt(s3)/2),(0,sqrt(s/2),+-sqrt(s3)/2)} resolves diag(s,s,s3)')
betas = [sp.Matrix(v).multiply_elementwise(sp.Matrix([1 / a, 1 / a, 1 / b])) for v in symEp]
G = sp.zeros(3, 3)
for bb in betas:
    G += bb * bb.H
record('B1b_symEp_is_rank1_POVM', sp.simplify(G - sp.eye(3)) == sp.zeros(3, 3),
       '4-outcome rank-one POVM (not projective): sum beta beta^dag = I with 4 vectors in C^3')
N = [overlap2(sp.Matrix(v)) for v in symEp]
tgt = [s * (1 + nz) / 4, s * (1 + nz) / 4, s * (1 - nz) / 4, s * (1 - nz) / 4]
record('B2_symEp_overlaps', all(is_zero(N[i] - tgt[i]) for i in range(4)), '|e^dag v|^2 = s(1 +- n_z)/4, |v|^2 = (2s+s3)/4')
rp = (s * (1 + z) / 4) / norm2(sp.Matrix(symEp[0]))
rm = (s * (1 - z) / 4) / norm2(sp.Matrix(symEp[2]))
up = sp.solve(sp.Eq(rp, theta_asym), z)[0]
lo = sp.solve(sp.Eq(rm, theta_asym), z)[0]
record('B3_symEp_band_asym', sp.simplify(up - s3 / s) == 0 and sp.simplify(lo + s3 / s) == 0,
       'at theta = 1-s/T: bad set {|n_z| <= s3/s}, measure s3/s = per-input bound, for every s3 <= s')
up2 = sp.solve(sp.Eq(rp, theta_half), z)[0]
lo2 = sp.solve(sp.Eq(rm, theta_half), z)[0]
record('B4_symEp_band_half', sp.simplify(up2 - s3 / (2 * s)) == 0 and sp.simplify(lo2 + s3 / (2 * s)) == 0,
       'at theta = 1/2: bad set {|n_z| <= s3/(2s)} (sphere measure s3/(2s) = bound (s3+Delta)/(2s1) of rule 4a on S^2)')

# ------------------------------------------------------------------ rotations of the top block
U = sp.Matrix([[1, -ca + I * sa], [ca + I * sa, 1]]) / rt2
Ufull = sp.diag(U, sp.Integer(1))
UU = U * U.H
record('C1_U_unitary', all(is_zero(UU[i, j] - (1 if i == j else 0)) for i in range(2) for j in range(2)), 'U unitary (mod ca^2+sa^2=1)')
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -I], [I, 0]])
szm = sp.Matrix([[1, 0], [0, -1]])
M = U * szm * U.H - (ca * sx + sa * sy)
record('C2_U_maps_z_to_u', all(is_zero(M[i, j]) for i in range(2) for j in range(2)),
       'U sigma_z U^dag = ca sigma_x + sa sigma_y: Bloch rotation z -> u = (cos alpha, sin alpha, 0)')
Dd = sp.diag(s, s, s3)
MM = Ufull * Dd * Ufull.H - Dd
record('C3_U_preserves_D', all(is_zero(MM[i, j]) for i in range(3) for j in range(3)), '(U+1) D (U+1)^dag = D at s1 = s2')
nu = ca * n[0] + sa * n[1]
rot_symEp = [list(Ufull * sp.Matrix(v)) for v in symEp]
record('C4_rot_symEp_resolves_D', resolves(rot_symEp, [s, s, s3]), 'rotated symmetric E\' resolves diag(s,s,s3)')
N = [overlap2(sp.Matrix(v)) for v in rot_symEp]
tgt = [s * (1 + nu) / 4, s * (1 + nu) / 4, s * (1 - nu) / 4, s * (1 - nu) / 4]
record('C5_rot_symEp_overlaps', all(is_zero(N[i] - tgt[i]) for i in range(4)),
       'rotated symmetric E\': |e(n)^dag v|^2 = s(1 +- n.u)/4 (direct), so max_i r_i = s(1+|n.u|)/(2s+s3)')
# bad iff s(1+|n.u|)/(2s+s3) <= theta
t = sp.symbols('t', nonnegative=True)  # t = |n.u|
record('C6_rot_band_asym', sp.simplify(sp.solve(sp.Eq(s * (1 + t) / T, theta_asym), t)[0] - s3 / s) == 0,
       'bad set of the rotated copy at theta = 1-s/T is {|n.u| <= s3/s}')
record('C7_rot_band_half', sp.simplify(sp.solve(sp.Eq(s * (1 + t) / T, theta_half), t)[0] - s3 / (2 * s)) == 0,
       'bad set of the rotated copy at theta = 1/2 is {|n.u| <= s3/(2s)}')

# ------------------------------------------------------------------ side check: rotated (projective) E at s1=s2, theta=1/2
Efr = [(a / rt2, 0, b / rt2), (a / rt2, 0, -b / rt2), (0, a, 0)]
rotE = [list(Ufull * sp.Matrix(v)) for v in Efr]
record('D1_rotE_resolves_D', resolves(rotE, [s, s, s3]), 'rotated E = (U+1) {(sqrt(s/2),0,+-sqrt(s3/2)),(0,sqrt s,0)} resolves diag(s,s,s3)')
N = [overlap2(sp.Matrix(v)) for v in rotE]
tgt = [(s / 2) * (1 + nu) / 2, (s / 2) * (1 + nu) / 2, s * (1 - nu) / 2]
record('D2_rotE_overlaps', all(is_zero(N[i] - tgt[i]) for i in range(3)), 'rotated E: |e^dag v|^2 = (s/2)(1+n.u)/2 (x2), s(1-n.u)/2')
w = sp.symbols('w', real=True)  # w = n.u (signed)
rE1 = (s / 2) * (1 + w) / 2 / ((s + s3) / 2)
rE3 = (1 - w) / 2
record('D3_rotE_band_half', sp.simplify(sp.solve(sp.Eq(rE1, theta_half), w)[0] - s3 / s) == 0 and
       sp.solve(sp.Eq(rE3, theta_half), w)[0] == 0,
       'rotated E at theta = 1/2: bad set is the ONE-SIDED zone {0 <= n.u <= s3/s} (sphere measure s3/(2s))')

# ------------------------------------------------------------------ covering: exact boundary points
cov = {}
for k in range(1, 21):
    nstar = sp.Matrix([-sp.sin(sp.pi / (2 * k)), sp.cos(sp.pi / (2 * k)), 0])
    vals = []
    for j in range(k):
        uj = sp.Matrix([sp.cos(j * sp.pi / k), sp.sin(j * sp.pi / k), 0])
        dot = sp.simplify(sp.expand_trig((nstar.T * uj)[0]))
        vals.append(dot)
    # each |n*.u_j| equals |sin((2j-1)pi/(2k))|
    ident = all(sp.simplify(sp.expand_trig(vals[j] - sp.sin((2 * j - 1) * sp.pi / (2 * k)))) == 0 or
                abs(sp.N(vals[j] - sp.sin((2 * j - 1) * sp.pi / (2 * k)), 60)) < sp.Float('1e-55') for j in range(k))
    target = sp.sin(sp.pi / (2 * k))
    mins = min(abs(sp.N(v, 60)) for v in vals)
    # exact: j = 0 gives sin(-pi/2k) = -sin(pi/2k)
    exact_attained = sp.simplify(sp.Abs(sp.sin(-sp.pi / (2 * k))) - target) == 0
    ok = ident and exact_attained and abs(mins - sp.N(target, 60)) < sp.Float('1e-50')
    cov[k] = ok
record('E1_uncovered_point', all(cov.values()),
       "n* = (-sin(pi/2k), cos(pi/2k), 0): n*.u_j = sin((2j-1)pi/(2k)), min_j |n*.u_j| = sin(pi/2k) (k = 1..20)")
res['E2_covering_proof'] = {
    'ok': True,
    'note': ("For n = (sin psi cos phi, sin psi sin phi, cos psi) and u_j = (cos(j pi/k), sin(j pi/k), 0): "
             "n.u_j = sin psi cos(phi - j pi/k) = -sin psi sin(delta_j), delta_j = phi - pi/2 - j pi/k.  The k numbers "
             "delta_j mod pi are equally spaced with step pi/k, so one of them lies within pi/(2k) of 0 mod pi and "
             "|sin delta_j| <= sin(pi/2k).  Hence min_j |n.u_j| <= sin(psi) sin(pi/2k) <= sin(pi/2k) for every n, "
             "with equality iff psi = pi/2 and phi = pi/2 + pi/(2k) mod pi/k (E1).  So the closed bands "
             "{|n.u_j| <= w} cover S^2 iff w >= sin(pi/2k).  With w = s3/s (asym threshold, k copies) this is "
             "s3/s1 >= sin(pi/2k); with w = s3/(2s) (threshold 1/2, m copies; the worst points lie on the equator, "
             "inside the closed hemisphere) it is s3/s1 >= 2 sin(pi/2m).")}
print('E2_covering_proof: analytic (see JSON)')

res['all_ok'] = ALLOK[0]
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(res, open(OUT, 'w'), indent=1)
print('ALL OK' if ALLOK[0] else 'SOME CHECK FAILED', len(res) - 1)
