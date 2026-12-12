#!/usr/bin/env python3
"""K6 independent re-check of the algebra in track K's proof (round2/state/constant/results.json "proof").

Written from the proof TEXT only; it does not import, copy or call the track's scripts.
Where possible a different route is used than the track's symbolic_checks.py:
  * overlap identity via the projector identity c c^dag = (I + n.sigma)/2 for an arbitrary unit spinor
    (Groebner reduction modulo |c|^2 = 1), not via an explicit (psi, phi) parametrisation;
  * Archimedes via the hat-box Jacobian |r_z x r_phi| = 1, not via integrating sin(psi);
  * every budget is recomputed from the general moment identities of a frame (which the track does not check);
  * every measure bound is DERIVED from (bathtub lower bound) <= (budget integral) by a generic reduction routine,
    instead of solving the already-reduced linear equation;
  * the bad sets of the extremal frames are computed from the raw overlaps |e(n)^dag v|^2 / |v|^2.
Each entry records whether the step is also covered by the track's script ("track_check") so that the
coverage claim of K6 can be audited.

Labels: every check below is exact (sympy, rational arithmetic) unless marked 'numeric-sanity'.
"""
import json
import os
import random
from fractions import Fraction

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'independent_symbolic.json')
RES = []


def rec(step, name, ok, method, track_check, note=''):
    RES.append(dict(step=step, name=name, ok=bool(ok), method=method, track_check=track_check, note=note))
    print('%s  [%s] %s  (track: %s)  %s' % ('PASS' if ok else 'FAIL', step, name, track_check, note), flush=True)


def Z(e):
    e = sp.expand(e)
    if e == 0:
        return True
    return sp.simplify(e) == 0


def ZC(e):
    """zero test for complex expressions in real symbols"""
    e = sp.expand(sp.expand_complex(e))
    return Z(sp.re(e)) and Z(sp.im(e))


s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3
nz = sp.symbols('n_z', real=True)
I2 = sp.eye(2)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
szm = sp.Matrix([[1, 0], [0, -1]])
SIG = [sx, sy, szm]


def dag(M):
    return M.conjugate().T


# =====================================================================================  Step 1
a1, a2, b1, b2 = sp.symbols('a1 a2 b1 b2', real=True)
c = sp.Matrix([a1 + sp.I * a2, b1 + sp.I * b2])           # arbitrary spinor, unit norm imposed below
normc = a1 ** 2 + a2 ** 2 + b1 ** 2 + b2 ** 2 - 1
nvec = [sp.expand(sp.expand_complex((dag(c) * s_ * c)[0])) for s_ in SIG]   # Bloch vector of c


def reduce_norm(e):
    e = sp.expand(sp.expand_complex(e))
    re_, im_ = sp.re(e), sp.im(e)
    out = []
    for part in (re_, im_):
        part = sp.expand(part)
        if part == 0:
            out.append(0)
            continue
        _, r = sp.reduced(part, [normc], a1, a2, b1, b2)
        out.append(sp.expand(r))
    return out


proj_err = c * dag(c) - (I2 + sum((nvec[i] * SIG[i] for i in range(3)), sp.zeros(2))) / 2
ok = all(all(x == 0 for x in reduce_norm(proj_err[i, j])) for i in range(2) for j in range(2))
rec('1', 'projector identity c c^dag = (I + n.sigma)/2 for every unit spinor, n = c^dag sigma c', ok,
    'Groebner remainder mod |c|^2=1', 'no (track uses explicit psi,phi spinor)')
ok = Z(sp.expand(sum(x ** 2 for x in nvec)) - (a1 ** 2 + a2 ** 2 + b1 ** 2 + b2 ** 2) ** 2)
rec('1', '|n| = |c|^2 (so n is a unit vector for unit c)', ok, 'polynomial identity', 'no')

x1, y1, x2, y2 = sp.symbols('x1 y1 x2 y2', real=True)
w = sp.Matrix([x1 + sp.I * y1, x2 + sp.I * y2])
bw = [sp.expand(sp.expand_complex((dag(w) * s_ * w)[0])) for s_ in SIG]          # b(w) = w^dag sigma w
bw_comp = [2 * (x1 * x2 + y1 * y2), 2 * (x1 * y2 - y1 * x2), x1 ** 2 + y1 ** 2 - x2 ** 2 - y2 ** 2]
ok = all(Z(bw[i] - bw_comp[i]) for i in range(3))
rec('1', 'b(w) = w^dag sigma w equals (2Re(w1* w2), 2Im(w1* w2), |w1|^2-|w2|^2) [same convention as n]', ok,
    'expansion', 'partly (track writes the component formula directly)')
pw = x1 ** 2 + y1 ** 2 + x2 ** 2 + y2 ** 2
lhs = sp.expand(sp.expand_complex(sp.Abs((dag(c) * w)[0]) ** 2))
rhs = (pw + sum(nvec[i] * bw[i] for i in range(3))) / 2
ok = all(x == 0 for x in reduce_norm(lhs - rhs))
rec('1', 'overlap identity |c^dag w|^2 = (|w|^2 + n.b(w))/2 (any unit spinor c with Bloch vector n)', ok,
    'Groebner remainder mod |c|^2=1', 'yes (P1_overlap_identity, different parametrisation)')
ok = Z(sp.expand(sum(x ** 2 for x in bw)) - pw ** 2)
rec('1', '|b(w)| = |w|^2, so h = b(w)/p is a unit vector when p>0', ok, 'polynomial identity', 'no')

# e^dag D e with e = (c, 0): only the top block matters
eDe = sp.expand(sp.expand_complex((dag(c) * sp.diag(s1, s2) * c)[0]))
ok = all(x == 0 for x in reduce_norm(eDe - (S + Dl * nvec[2]) / 2))
rec('1', "e(n)^dag D e(n) = (S + Delta n_z)/2", ok, 'Groebner remainder mod |c|^2=1', 'yes (P1_eDe)')

# frame moment identities: sum_i w_i w_i^dag = diag(s1,s2) (top block of D), sum |gamma_i|^2 = D_33 = s3
# linearity: b(w) = Tr(sigma w w^dag), p = Tr(w w^dag) -> sum b(w_i) = Tr(sigma diag(s1,s2)), sum p_i = s1+s2
WW = w * dag(w)
ok = all(Z(sp.expand(sp.expand_complex((s_ * WW).trace())) - bw[i]) for i, s_ in enumerate(SIG))
ok = ok and Z(sp.expand(sp.expand_complex(WW.trace())) - pw)
rec('4', 'b(w) = Tr(sigma w w^dag) and p = Tr(w w^dag) (linear in w w^dag)', ok, 'expansion',
    'no (moment identities are not checked by the track)')
mom = [sp.simplify((s_ * sp.diag(s1, s2)).trace()) for s_ in SIG]
ok = Z(mom[0]) and Z(mom[1]) and Z(mom[2] - Dl) and Z(sp.diag(s1, s2).trace() - S)
rec('4', 'frame moments: sum p_i = S, sum p_i h_i = Delta z, sum q_i = s3 (from sum v v^dag = D)', ok,
    'trace identities', 'no (assumed in P4/P6 of the track)')

# general symbolic frame: v_i = D^(1/2) conj(alpha_i) with alpha_i rows of a symbolic real rotation (Cayley)
u1, u2, u3 = sp.symbols('u1 u2 u3', real=True)
K = sp.Matrix([[0, -u3, u2], [u3, 0, -u1], [-u2, u1, 0]])
R = sp.simplify((sp.eye(3) - K) * (sp.eye(3) + K).inv())
ok_orth = Z(sp.simplify((R * R.T - sp.eye(3)).norm() ** 2))
Dh = sp.diag(sp.sqrt(s1), sp.sqrt(s2), sp.sqrt(s3))
V = [Dh * R[i, :].T for i in range(3)]
ps = [sp.simplify(v[0] ** 2 + v[1] ** 2) for v in V]
pbs = [[sp.simplify(2 * v[0] * v[1]), 0, sp.simplify(v[0] ** 2 - v[1] ** 2)] for v in V]
qs = [sp.simplify(v[2] ** 2) for v in V]
ok = ok_orth and Z(sp.simplify(sum(ps)) - S) and Z(sp.simplify(sum(pb[0] for pb in pbs))) and \
    Z(sp.simplify(sum(pb[2] for pb in pbs)) - Dl) and Z(sp.simplify(sum(qs)) - s3)
rec('4', 'moment identities on a 3-parameter symbolic family of filtered orthonormal bases (Cayley rotation)', ok,
    'exact rational functions', 'no')

# r_i formula and the threshold equivalence
p, q, nh, th = sp.symbols('p q nh theta', real=True)
t = q / p
r = ((p + p * nh) / 2) / (p + q)                      # |e^dag v|^2/|v|^2, |e^dag v|^2 from the overlap identity
ok = Z(r - (1 + nh) / (2 * (1 + t)))
tau = 2 * th * (1 + t) - 1
ok = ok and Z((r - th) - (nh - tau) / (2 * (1 + t)))
rec('4', 'r_i = (1+n.h_i)/(2(1+t_i)) and r_i - theta = (n.h_i - tau_i)/(2(1+t_i)), tau_i = 2 theta(1+t_i)-1 '
         '(so r_i <= theta iff d_i = tau_i - n.h_i >= 0, as 1+t_i > 0)', ok, 'rational identity',
    'no (used implicitly in P4/P7)')

# averaging: sum_i r_i |v_i|^2 = sum_i |e^dag v_i|^2 = e^dag D e ; sum |v_i|^2 = T  => max r_i >= a(n)
nxs, nys = sp.symbols('n_x0 n_y0', real=True)
ok = Z(sp.simplify(sum(((ps[i] + nxs * pbs[i][0] + nys * pbs[i][1] + nz * pbs[i][2]) / 2) for i in range(3))) - (S + Dl * nz) / 2)
ok = ok and Z(sp.simplify(sum(ps[i] + qs[i] for i in range(3))) - T)
rec('1', 'on the Cayley family, any n: sum |e^dag v_i|^2 = (S+Delta n_z)/2 and sum |v_i|^2 = T '
         '(weighted mean => some r_i >= a(n) = (S+Delta n_z)/(2T))', ok, 'exact', 'partly (P1_eDe)')

# =====================================================================================  Step 2
xa, xb, ya, yb, cc = sp.symbols('A_x A_y Bx By c', nonnegative=True)
aa, bb = sp.symbols('a b', nonnegative=True)
ok = Z(aa * bb - (1 - aa) * (1 - bb) - (aa + bb - 1))
rec('2', 'two-vector lemma: ab - (1-a)(1-b) = a + b - 1 (a=|x.e|^2>=c, b=|y.e|^2>1-c => sqrt(ab) > sqrt((1-a)(1-b)))',
    ok, 'polynomial identity', 'yes (P8_two_vector)')
# decomposition x^dag y = conj(x_e) y_e + x_perp^dag y_perp with e = first basis vector (unitary invariance),
# |x_perp|^2 = 1 - |x_e|^2 for unit x
X = sp.Matrix(sp.symbols('X1:4', complex=True))
Y = sp.Matrix(sp.symbols('Y1:4', complex=True))
ok = Z((dag(X) * Y)[0] - (sp.conjugate(X[0]) * Y[0] + sp.conjugate(X[1]) * Y[1] + sp.conjugate(X[2]) * Y[2]))
rec('2', 'x^dag y = conj(x_e) y_e + x_perp^dag y_perp (then reverse triangle + Cauchy-Schwarz)', ok,
    'identity', 'no (inequality steps not symbolic in track)')

# =====================================================================================  Step 3
zz, ph = sp.symbols('z phi', real=True)
rr = sp.Matrix([sp.sqrt(1 - zz ** 2) * sp.cos(ph), sp.sqrt(1 - zz ** 2) * sp.sin(ph), zz])
crs = rr.diff(zz).cross(rr.diff(ph))
jac2 = sp.simplify(crs.dot(crs))          # real components; sqrt(1-z^2)^2 = 1-z^2
ok = Z(jac2 - 1)
rec('3', 'hat-box Jacobian |r_z x r_phi| = 1 on the unit sphere (Archimedes: area{a<=n.k<=b} = 2pi(b-a))', ok,
    'symbolic Jacobian', 'yes (P2_archimedes, different route)')
A, kap, sig, al = sp.symbols('A kappa sigma alpha', positive=True)
lc = sp.integrate(sp.Piecewise((A - 2 * sp.pi * sig / kap, sig < A * kap / (2 * sp.pi)), (0, True)), (sig, 0, sp.oo))
ok = Z(sp.simplify(lc) - kap * A ** 2 / (4 * sp.pi))
rec('3', 'layer cake: int_0^oo (A - 2 pi sigma/kappa)^+ dsigma = kappa A^2/(4pi)', ok, 'Piecewise integral',
    'yes (P3_layer_cake)')
h = A / (2 * sp.pi)
z0 = al / kap
band = sp.integrate((al - kap * zz) * 2 * sp.pi, (zz, z0 - h, z0))
ok = Z(sp.simplify(band) - kap * A ** 2 / (4 * sp.pi))
rec('3', 'equality case: int over the band {alpha - kappa h < kappa n.k <= alpha}, h=A/2pi, of f = kappa A^2/(4pi)',
    ok, 'integral in hat-box coordinates', 'no (track checks only the two n_z special cases)')
Hz = sp.integrate(zz * 2 * sp.pi, (zz, 0, h))
Sz = sp.integrate(zz * 2 * sp.pi, (zz, -1, -1 + h))
ok = Z(Hz - A ** 2 / (4 * sp.pi)) and Z(Sz - (A ** 2 / (4 * sp.pi) - A))
rec('3', 'special cases: zone {0<=n_z<=A/2pi}: int n_z = A^2/4pi; south cap: int n_z = A^2/4pi - A', ok,
    'integral', 'yes (P3_bottom_*)')
# special cases are instances of the lemma: n_z = 0 - 1*n.(-z) (alpha=0,kappa=1) on H, 1+n_z = 1 - n.(-z) on S^2
nvx, nvy = sp.symbols('nv_x nv_y', real=True)
nv = sp.Matrix([nvx, nvy, zz])
kneg = sp.Matrix([0, 0, -1])
ok = Z((0 - 1 * (nv.T * kneg)[0]) - zz) and Z((1 - 1 * (nv.T * kneg)[0]) - (1 + zz))
# the lemma with (alpha, kappa) = (0, 1) resp. (1, 1) gives the stated lower bounds
low1 = (1 * A ** 2 / (4 * sp.pi))            # int_B n_z >= A^2/4pi  (B in H, f = n_z >= 0)
low2 = (1 * A ** 2 / (4 * sp.pi)) - A        # int_B n_z = int_B (1+n_z) - A >= A^2/4pi - A
ok = ok and Z(low1 - Hz) and Z(low2 - Sz)    # equality exactly for the zone / south cap computed above
rec('3', 'n_z bathtubs are the lemma with (alpha,kappa,k)=(0,1,-z) on H and (1,1,-z) for 1+n_z on S^2; '
         'their equality cases are the zone/cap integrals above', ok, 'identity', 'n/a')

# =====================================================================================  Step 4 budgets
q0, thv = sp.symbols('q0 thetav', nonnegative=True)
NN = 5
P = sp.symbols('P1:%d' % (NN + 1), positive=True)
Qs = sp.symbols('Q1:%d' % (NN + 1), nonnegative=True)
Hs = [sp.Matrix(sp.symbols('H%d_x H%d_y H%d_z' % (j, j, j), real=True)) for j in range(1, NN + 1)]
nx, ny = sp.symbols('n_x n_y', real=True)
nn = sp.Matrix([nx, ny, nz])
dsum = sum(P[j] * ((2 * thv * (1 + Qs[j] / P[j]) - 1) - (nn.T * Hs[j])[0]) for j in range(NN))
generic = 2 * thv * sum(P[j] + Qs[j] for j in range(NN)) - sum(P) - (nn.T * sum((P[j] * Hs[j] for j in range(NN)), sp.zeros(3, 1)))[0]
ok = Z(dsum - generic)
rec('4', 'sum_{p_i>0} p_i d_i = 2 theta sum(p_i+q_i) - sum p_i - n.sum p_i h_i (theta any scalar, may depend on n)',
    ok, 'identity, 5 outcomes', 'yes (P4_budget_identity, 4 outcomes)')
# substitute the moments (sum p = S, sum p h = Delta z, sum_{p>0} q = s3 - q0, q0 = q-mass on p=0 outcomes)
budget_general = 2 * thv * (S + s3 - q0) - S - Dl * nz
ok = Z((budget_general - (2 * thv * T - S - Dl * nz)) + 2 * thv * q0)
rec('4', 'budget = 2 theta (T - q0) - S - Delta n_z <= 2 theta T - S - Delta n_z (theta>=0, q0>=0); '
         'equality iff q0 = 0, so the summary phrase "exact identity sum p_i d_i = s3-(s1-s2)n_z" holds only '
         'when no outcome has p_i = 0 < q_i (e.g. it fails for the computational-basis frame)', ok, 'identity',
    'partly (track substitutes sum q = s3 directly)')
an = (S + Dl * nz) / (2 * T)
rules = {'theta=1/2': (sp.Rational(1, 2), s3 - Dl * nz),
         'theta=1-S/(2T)': (1 - S / (2 * T), 2 * s3 - Dl * nz),
         'theta=1-s2/T': (1 - s2 / T, Dl + 2 * s3 - Dl * nz),
         'theta=1-a(n)': (1 - an, 2 * s3 - 2 * Dl * nz)}
for nm, (thr, claimed) in rules.items():
    ok = Z(sp.simplify(2 * thr * T - S - Dl * nz - claimed))
    rec('4', 'budget at %s equals %s' % (nm, claimed), ok, 'rational identity',
        'yes (P4_c_* / P5_budget_at_s3p_eq_s3)')
# theta >= 0 for each rule (needed for the <= above)
ok = Z(sp.simplify((1 - S / (2 * T)) - (S + 2 * s3) / (2 * T))) and Z(sp.simplify((1 - s2 / T) - (s1 + s3) / T))
ok = ok and Z(sp.simplify((1 - an).subs(nz, 1) - (s2 + s3) / T))  # min over n_z in [-1,1] at n_z = 1 (Delta>=0)
rec('4', 'thresholds are positive: 1-S/(2T)=(S+2s3)/(2T), 1-s2/T=(s1+s3)/T, 1-a(n) >= (s2+s3)/T', ok,
    'rational identity', 'no')
# automatic thresholds of the free party
ok = Z(sp.simplify(an - S / (2 * T) - Dl * nz / (2 * T))) and Z(sp.simplify(an - s2 / T - Dl * (1 + nz) / (2 * T)))
rec('5', 'free party: a(n) - S/(2T) = Delta n_z/(2T) >= 0 on H, a(n) - s2/T = Delta(1+n_z)/(2T) >= 0 on S^2', ok,
    'rational identity', 'partly (P4_auto_thresholds is the tautology c + (1-c) = 1)')

# =====================================================================================  Step 4d details
tj = sp.symbols('t_j', nonnegative=True)
tau_pd = sp.expand(2 * (1 - an) * (1 + tj) - 1)
poly = sp.Poly(sp.together(tau_pd * T).expand(), nz)
alpha_c = sp.simplify(poly.coeff_monomial(1) / T)
beta_c = sp.simplify(-poly.coeff_monomial(nz) / T)
ok = Z(alpha_c - ((S + 2 * s3) * (1 + tj) / T - 1)) and Z(beta_c - Dl * (1 + tj) / T)
rec('4d', 'tau_i(n) = alpha_i - beta_i n_z with alpha_i = (S+2s3)(1+t_i)/T - 1, beta_i = Delta(1+t_i)/T', ok,
    'coefficient extraction', 'yes (P5_alpha_beta_split)')
hx, hy, hz, bt = sp.symbols('h_x h_y h_z beta', real=True)
k2 = hx ** 2 + hy ** 2 + (hz + bt) ** 2
_, rem = sp.reduced(sp.expand(k2 - (1 + bt * hz) ** 2 - bt ** 2 * (1 - hz ** 2)), [hx ** 2 + hy ** 2 + hz ** 2 - 1], hx, hy, hz, bt)
ok = (sp.expand(rem) == 0)
rec('4d', '|h+beta z|^2 = (1+beta h_z)^2 + beta^2(1-h_z^2) for |h|=1, so kappa_i >= |1+beta_i h_iz| >= 1+beta_i h_iz',
    ok, 'Groebner remainder mod |h|^2=1', 'yes (P5_kappa_ineq)')
pj, qj = sp.symbols('p_j q_j', positive=True)
ok = Z(pj * (Dl * (1 + qj / pj) / T) - Dl * (pj + qj) / T)
rec('4d', 'weighted sum: p_i beta_i = Delta (p_i+q_i)/T, so sum p_i(1+beta_i h_iz) = S + (Delta/T) sum (p_i+q_i) h_iz',
    ok, 'rational identity', 'NO (listed in the track docstring but no check exists)')
# sum (p_i+q_i) h_iz = sum p_i h_iz + sum q_i h_iz >= Delta - sum q_i >= Delta - s3 ; then lower bound L
Lval = S + (Dl / T) * (Dl - s3)
ok = Z(Lval - (S - Dl * (s3 - Dl) / T))
rec('4d', 'sum p_i kappa_i >= S + (Delta/T)(Delta - s3) = S - Delta(s3-Delta)/T (uses sum p_i h_iz = Delta, '
          'q_i h_iz >= -q_i, sum q_i <= s3, Delta >= 0)', ok, 'identity + sign argument', 'NO')
Qx = S + 2 * Dl - Dl * (s3 - Dl) / T
ok = Z(sp.simplify(Qx - 2 * s1 * (2 * s1 + s3) / T))
rec('4d', 'Q = S + 2Delta - Delta(s3-Delta)/T = 2 s1 (2 s1 + s3)/T', ok, 'rational identity', 'yes (P5_Q_simplification)')

# =====================================================================================  bound reductions (derived)
Ap = sp.symbols('A_p', positive=True)


def reduce_bound(L, b0, bz, region):
    """From  L A^2/(4pi) <= b0 A - bz int_B n_z  (bz >= 0) and the n_z bathtub, derive mu(B) <= ..."""
    low = Ap ** 2 / (4 * sp.pi) if region == 'H' else Ap ** 2 / (4 * sp.pi) - Ap
    ineq = sp.expand((b0 * Ap - bz * low - L * Ap ** 2 / (4 * sp.pi)) / Ap)     # >= 0, linear in A
    coefA = sp.simplify(ineq.coeff(Ap, 1))
    const = sp.simplify(ineq.coeff(Ap, 0))
    assert Z(sp.expand(ineq - coefA * Ap - const))
    Amax = sp.simplify(-const / coefA)                     # coefA < 0
    mu = Amax / (2 * sp.pi) if region == 'H' else Amax / (4 * sp.pi)
    return sp.simplify(mu), sp.simplify(-coefA)


cases = {
    '4a symH': (S, s3, Dl, 'H', s3 / s1),
    '4a symF': (S, s3, Dl, 'F', (s3 + Dl) / (2 * s1)),
    '4b asymH': (S, 2 * s3, Dl, 'H', 2 * s3 / s1),
    '4c asymF': (S, Dl + 2 * s3, Dl, 'F', (s1 - s2 + s3) / s1),
    '4d pdF': (S - Dl * (s3 - Dl) / T, 2 * s3, 2 * Dl, 'F', (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))),
    '4d pdH': (S - Dl * (s3 - Dl) / T, 2 * s3, 2 * Dl, 'H', 2 * s3 * T / (s1 * (2 * s1 + s3))),
}
BOUNDS = {}
for nm, (L, b0, bz, reg, claimed) in cases.items():
    mu, slope = reduce_bound(L, b0, bz, reg)
    BOUNDS[nm] = claimed
    pos = sp.simplify(slope * 4 * sp.pi)
    ok = Z(sp.simplify(mu - claimed))
    rec('4/6', 'derived bound %s: mu <= %s  (coefficient of A: %s/(4pi) > 0)' % (nm, sp.factor(claimed), sp.factor(pos)),
        ok, 'generic reduction from bathtub + budget', 'final linear solve only (P6_bound_*)')

# =====================================================================================  union bound -> T1..T6
kk, mm = sp.symbols('k m', positive=True)
Tn = {'T1': (mm * BOUNDS['4a symH'], mm * s3 - s1, s1),
      'T2': (kk * BOUNDS['4b asymH'], 2 * kk * s3 - s1, s1),
      'T3': (mm * BOUNDS['4a symF'], mm * (s1 - s2 + s3) - 2 * s1, 2 * s1),
      'T4': (kk * BOUNDS['4c asymF'], kk * (s1 - s2 + s3) - s1, s1),
      'T5': (kk * BOUNDS['4d pdF'], kk * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3), s1 * (2 * s1 + s3)),
      'T6': (kk * BOUNDS['4d pdH'], 2 * kk * s3 * T - s1 * (2 * s1 + s3), s1 * (2 * s1 + s3))}
for nm, (kb, numer, den) in Tn.items():
    ok = Z(sp.simplify((kb - 1) * den - numer))
    rec('5', '%s: (count x bound) - 1 = [%s]/(%s), positive denominator => game needs %s > 0' % (nm, numer, den, numer),
        ok, 'rational identity', 'P6_symH_to_constant1 is a hard-coded True; T2..T6 translation not checked')
# implications
ok = Z(sp.simplify(BOUNDS['4c asymF'] - BOUNDS['4d pdF'] - (s1 - s2 + s3) * Dl / (s1 * (2 * s1 + s3))))
ok = ok and Z(sp.simplify(BOUNDS['4b asymH'] - BOUNDS['4d pdH'] - 2 * s3 * Dl / (s1 * (2 * s1 + s3))))
ok = ok and Z(sp.simplify(mm * BOUNDS['4a symF'] - kk * BOUNDS['4c asymF'] - (mm - 2 * kk) * (s1 - s2 + s3) / (2 * s1)))
ok = ok and Z(sp.simplify(mm * BOUNDS['4a symH'] - kk * BOUNDS['4b asymH'] - (mm - 2 * kk) * s3 / s1))
rec('5', 'implications: asymF-pdF = (s1-s2+s3)Delta/(s1(2s1+s3)) >= 0, asymH-pdH = 2 s3 Delta/(...) >= 0, '
         'm symF - k asymF = (m-2k)(..)/(2s1), m symH - k asymH = (m-2k)s3/s1  => T5=>T4=>T3, T6=>T2=>T1 (2k<=m)', ok,
    'rational identities', 'partly (P5_Q_ge_S_plus_Delta only)')
ok = Z(sp.simplify((kk * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3)).subs(s2, s1 - s3) -
                   (2 * kk * s3 * T - s1 * (2 * s1 + s3)).subs(s2, s1 - s3)))
rec('5', 'on the edge s1-s2 = s3, T5 and T6 coincide; for s1-s2 < s3 (condition (i)) T5 implies T6', ok,
    'substitution', 'no')

# =====================================================================================  Step 6 algebra
sv = sp.symbols('s_', positive=True)
Tq = 2 * sv + s3
thr0 = 1 - sv / Tq                                  # common value at Delta = 0 of 1-S/(2T), 1-s2/T, 1-a(n)
ok = Z(sp.simplify((1 - S / (2 * T)).subs(s2, s1).subs(s1, sv) - thr0)) and \
    Z(sp.simplify((1 - s2 / T).subs(s2, s1).subs(s1, sv) - thr0)) and \
    Z(sp.simplify((1 - an).subs(s2, s1).subs(s1, sv) - thr0))
ok = ok and Z(sp.simplify(2 * thr0 * (1 + tj) - 1 - s3 / Tq - 2 * thr0 * tj))
rec('6', 'at Delta=0 the three asymmetric thresholds coincide (=1-s/T) and tau_i = s3/T + 2 theta t_i >= s3/T > 0', ok,
    'rational identity', 'no')

# =====================================================================================  sharpness: frames E and E'
c_ = sp.symbols('cpsi', real=True)          # n_z
cp, cm = sp.symbols('cp cm', positive=True)  # cp = sqrt((1+n_z)/2), cm = sqrt((1-n_z)/2)
phv = sp.symbols('phi_', real=True)
e_n = sp.Matrix([cp, sp.exp(sp.I * phv) * cm, 0])   # qubit ray with Bloch vector (.., .., n_z), in the top block


def r_raw(v):
    num = sp.expand(sp.expand_complex(sp.Abs((dag(e_n) * v)[0]) ** 2))
    den = sp.expand(sp.expand_complex((dag(v) * v)[0]))
    out = sp.simplify((num / den).subs({cp ** 2: (1 + c_) / 2, cm ** 2: (1 - c_) / 2}))
    return out


Eframe = [sp.Matrix([sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)]), sp.Matrix([sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)]),
          sp.Matrix([0, sp.sqrt(s2), 0])]
ok = Z(sp.simplify((sum((v * dag(v) for v in Eframe), sp.zeros(3)) - sp.diag(s1, s2, s3)).norm() ** 2))
alph = [sp.diag(1 / sp.sqrt(s1), 1 / sp.sqrt(s2), 1 / sp.sqrt(s3)) * v for v in Eframe]
G = sp.Matrix(3, 3, lambda i, j: sp.simplify((dag(alph[i]) * alph[j])[0]))
ok = ok and Z(sp.simplify((G - sp.eye(3)).norm() ** 2))
rec('sharp', 'E resolves D and D^(-1/2) E is an orthonormal basis (filtered frame of a projective measurement)', ok,
    'exact', 'partly (P7_E_resolves_D; orthonormality not checked)')
rEc = [r_raw(v) for v in Eframe]
ok = (not any(x.has(cp) or x.has(cm) or x.has(phv) for x in rEc))
ok = ok and Z(rEc[0] - s1 * (1 + c_) / (2 * (s1 + s3))) and Z(rEc[1] - rEc[0]) and Z(rEc[2] - (1 - c_) / 2)
# bad set at theta = 1/2 on H: rows 1,2 bad iff c <= s3/s1, row 3 bad iff c >= 0
ok = ok and Z(sp.solve(sp.Eq(rEc[0], sp.Rational(1, 2)), c_)[0] - s3 / s1)
ok = ok and Z(sp.solve(sp.Eq(rEc[2], sp.Rational(1, 2)), c_)[0])
# r12 increasing in c (bad below), r3 decreasing (bad above)
ok = ok and (sp.simplify(sp.diff(rEc[0], c_)).is_positive is True) and (sp.simplify(sp.diff(rEc[2], c_)).is_negative is True)
rec('sharp', 'E (raw overlaps): r_1=r_2=s1(1+n_z)/(2(s1+s3)), r_3=(1-n_z)/2; bad set in H = {0<=n_z<=s3/s1}, '
             'mu_H = s3/s1 = bound 4a(H)', ok, 'exact from |e^dag v|^2/|v|^2', 'yes (P7_E_good_sets, via h-formula)')

Ep = [sp.Matrix([sp.sqrt(sv), 0, 0]), sp.Matrix([0, sp.sqrt(sv / 2), sp.sqrt(s3 / 2)]), sp.Matrix([0, sp.sqrt(sv / 2), -sp.sqrt(s3 / 2)])]
ok = Z(sp.simplify((sum((v * dag(v) for v in Ep), sp.zeros(3)) - sp.diag(sv, sv, s3)).norm() ** 2))
alph = [sp.diag(1 / sp.sqrt(sv), 1 / sp.sqrt(sv), 1 / sp.sqrt(s3)) * v for v in Ep]
G = sp.Matrix(3, 3, lambda i, j: sp.simplify((dag(alph[i]) * alph[j])[0]))
ok = ok and Z(sp.simplify((G - sp.eye(3)).norm() ** 2))
rec('sharp', "E' resolves diag(s,s,s3) and is the filtered frame of an orthonormal basis", ok, 'exact',
    "partly (P7_Ep_resolves_D)")
rEp = [r_raw(v) for v in Ep]
ok_dep = not any(x.has(cp) or x.has(cm) or x.has(phv) for x in rEp)
ok = ok and ok_dep and Z(rEp[0] - (1 + c_) / 2) and Z(rEp[1] - sv * (1 - c_) / (2 * (sv + s3))) and Z(rEp[2] - rEp[1])
top = sp.solve(sp.Eq(rEp[0], thr0), c_)[0]
bot = sp.solve(sp.Eq(rEp[1], thr0), c_)[0]
ok = ok and Z(sp.simplify((top - bot) / 2 - s3 / sv))
# band inside [-1,1] iff bot >= -1 iff x^2 + x - 1 <= 0, x = s3/s
xx = sp.symbols('x', positive=True)
ok_in = Z(sp.simplify((bot + 1).subs(s3, xx * sv) * (2 + xx) * sv / sv - 2 * (1 - xx - xx ** 2)))
rec('sharp', "E' at s1=s2=s, theta=1-s/T: bad set {bot<=n_z<=top}, full-sphere measure (top-bot)/2 = s3/s = bound 4c "
             "(= bound 4d at Delta=0)", ok, 'exact from raw overlaps', 'yes (P7_Ep_bad_set)')
rec('sharp', "E' band inside [-1,1] iff (bot+1)(2+x) = 2(1-x-x^2) >= 0, x=s3/s, i.e. x <= (sqrt5-1)/2 (all x)", ok_in,
    'exact, general x', 'partly (P7_Ep_band_inside checks the single point x=1/2)')
ok = Z(sp.simplify(BOUNDS['4d pdF'].subs(s2, s1).subs(s1, sv) - s3 / sv)) and \
    Z(sp.simplify(BOUNDS['4c asymF'].subs(s2, s1).subs(s1, sv) - s3 / sv))
rec('sharp', 'at s1=s2: pdF and asymF bounds both equal s3/s1, so T5 reduces to s1 < k s3 and E\' attains it', ok,
    'substitution', 'no')

# symmetric E' (q split equally) and symmetric E at s1=s2=s (limits section)
uvec = sp.symbols('nu', real=True)            # n.u
tsym = s3 / (2 * sv)
rsym_p = (1 + uvec) / (2 * (1 + tsym))
rsym_m = (1 - uvec) / (2 * (1 + tsym))
ok = Z(sp.solve(sp.Eq(rsym_p, thr0), uvec)[0] - s3 / sv) and Z(sp.solve(sp.Eq(rsym_m, thr0), uvec)[0] + s3 / sv)
ok = ok and Z(sp.solve(sp.Eq(rsym_p, sp.Rational(1, 2)), uvec)[0] - s3 / (2 * sv))
rec('limits', 'symmetric E\' (4 vectors, p=s/2, q=s3/4, directions +-u): bad set {|n.u| <= s3/s} at theta=1-s/T '
              '(measure s3/s); symmetric E at theta=1/2: {|n.u| <= s3/(2s)}', ok, 'exact', 'no (numerical only in track)')

# =====================================================================================  region minima
y, Dv = sp.symbols('y Delta', nonnegative=True)
F = kk * (Dv + y) - (2 + y) / (2 - Dv + y)
T5poly = (kk * (s1 - s2 + s3) * T - s1 * (2 * s1 + s3)).subs({s1: 1, s2: 1 - Dv, s3: y})
ok = Z(sp.simplify(T5poly - F * (2 - Dv + y)))
rec('region', 'T5 at s1=1, s2=1-Delta, s3=y is F(Delta,y)*(2-Delta+y) with F = k(Delta+y)-(2+y)/(2-Delta+y)', ok,
    'identity', 'no (track defines F directly)')
dF = sp.diff(F, Dv)
# on 0 <= Delta <= y <= 1/2: (2+y)/(2-Delta+y)^2 <= (2+y)/4 <= 5/8
g = (2 + y) / (2 - Dv + y) ** 2
ok = Z(dF - (kk - g))
ok = ok and Z(sp.simplify(g.subs(Dv, y) - (2 + y) / 4)) and (sp.simplify(sp.diff(g, Dv)).subs({Dv: 0, y: 0}) > 0)
# g increasing in Delta for Delta < 2+y, so max on [0,y] at Delta=y; (2+y)/4 <= 5/8 for y <= 1/2
dg = sp.simplify(sp.diff(g, Dv))
ok = ok and Z(sp.simplify(dg - 2 * (2 + y) / (2 - Dv + y) ** 3))
rec('region', 'dF/dDelta = k - (2+y)/(2-Delta+y)^2 >= k - (2+y)/4 >= k - 5/8 > 0 on 0<=Delta<=y<=1/2 '
              '(g increasing in Delta: dg = 2(2+y)/(2-Delta+y)^3 > 0)', ok, 'exact',
    'partly (P9_K1_monotone checks only the derivative formula)')
sol = sp.solve(sp.Eq(F.subs(Dv, y), 0), y)
ok = any(Z(v - 2 / (4 * kk - 1)) for v in sol) and Z(sp.simplify(F.subs(Dv, y) - ((4 * kk - 1) * y - 2) / 2))
rec('region', 'F(y,y) = ((4k-1)y - 2)/2, so (i)+T5 => y > 2/(4k-1) (strict; inf attained only in the limit Delta->y)',
    ok, 'exact', 'yes (P9_min_iK1)')
ok = True
for k_ in range(2, 30):
    ok = ok and (Fraction(2, 4 * k_ - 1) < Fraction(1, 2)) and (Fraction(2, 4 * k_ - 1) <= 1 - Fraction(2, 4 * k_ - 1))
rec('region', 'for k>=2 the vertex y=2/(4k-1) < 1/2 satisfies s2 = 1-y >= s3 = y (so the restriction y<=1/2 is harmless)',
    ok, 'exact rational', 'no')
ok = Z(sp.solve(sp.Eq(2 * kk * y, 1), y)[0] - 1 / (2 * kk))
rec('region', '(i)+T4: 1 < k(Delta+y) < 2ky => y > 1/(2k)', ok, 'exact', 'yes (P9_min_iB)')

table = []
okt = True
claimed = {'5x8': ('2/19', '1/26'), '6x7': ('2/23', '1/26'), '7x6': ('2/23', '1/26'), '4x11': ('2/15', '1/30'),
           '4x10': ('2/15', '1/28')}
for X_, Y_ in [(5, 8), (6, 7), (7, 6), (4, 11), (4, 10), (3, 14), (8, 5), (5, 9)]:
    m_, k_ = X_ + Y_, min(X_, Y_)
    new = Fraction(2, 4 * k_ - 1)
    old = Fraction(1, 2 * m_)
    key = '%dx%d' % (X_, Y_)
    if key in claimed:
        okt = okt and str(new) == claimed[key][0] and str(old) == claimed[key][1]
    table.append(dict(shape=key, m=m_, k=k_, new=str(new), new_float=float(new), old=str(old), g3_over_g1=str(new ** 2)))
rec('region', 'shape table (k=min(|X|,|Y|)): 5x8 2/19, 6x7/7x6 2/23, 4x11/4x10 2/15; round one 1/26,1/26,1/30,1/28', okt,
    'exact rational', 'yes (P9_table)')

# minimal g3 at Tr G = 1 (5x8): exact at the vertex, numeric scan over the region elsewhere
yv = Fraction(2, 19)
g3v = yv ** 2 / (1 + (1 - yv) ** 2 + yv ** 2)
old = Fraction(1, 26)
g3o = old ** 2 / (2 + old ** 2)
best = 1.0
N = 1200
for i in range(1, N + 1):
    yy = 2 / 19 + (0.5 - 2 / 19) * i / N
    # smallest admissible Delta for this y: root of F(Delta)=0 on [0, yy) (F increasing), else 0
    f0 = 5 * (0 + yy) - (2 + yy) / (2 + yy)
    if f0 > 0:
        dmin = 0.0
    else:
        lo, hi = 0.0, yy
        for _ in range(80):
            mid = (lo + hi) / 2
            if 5 * (mid + yy) - (2 + yy) / (2 - mid + yy) > 0:
                hi = mid
            else:
                lo = mid
        dmin = hi
    s2v = 1 - dmin
    best = min(best, yy ** 2 / (1 + s2v ** 2 + yy ** 2))
ok = (abs(float(g3o) - 7.39e-4) < 1e-6) and (abs(float(g3v) - 6.116e-3) < 1e-6) and best >= float(g3v) - 1e-12
rec('region', '5x8 minimal g3 at Tr G=1: round one 1/1353 = %.4e (at s1=s2, s3=s1/26); new inf %s = %.4e at the vertex; '
              'numeric scan along the T5 boundary (1200 y-values) finds nothing lower (min %.4e)' %
    (float(g3o), str(g3v), float(g3v), best), ok, 'exact at vertex + numeric-sanity scan', 'no (numerics in track)')

# band frame E' at general spectrum under rule pdF (open-lead numbers 19/160 and 62.5%)
s1_, s2_, s3_ = sp.symbols('S1 S2 S3', positive=True)
T_ = s1_ + s2_ + s3_
th_pd = 1 - (s1_ + s2_ + (s1_ - s2_) * c_) / (2 * T_)
r_top = (1 + c_) / 2
r_bot = s2_ * (1 - c_) / (2 * (s2_ + s3_))
tp = sp.solve(sp.Eq(r_top, th_pd), c_)[0]
bt_ = sp.solve(sp.Eq(r_bot, th_pd), c_)[0]
meas = sp.simplify((tp - bt_) / 2)
m58 = sp.nsimplify(meas.subs({s1_: 19, s2_: 17, s3_: 2}))
m411 = sp.nsimplify(meas.subs({s1_: 15, s2_: 13, s3_: 2}))
ok = (m58 == sp.Rational(19, 160)) and (sp.Rational(19, 160) / sp.Rational(1, 5) == sp.Rational(95, 160)) and \
    (m411 / sp.Rational(1, 4) == sp.Rational(5, 8))
# conjectural vertex: k * meas(1, 1-y, y) = 1
okc = True
for k_, claimed_v in [(5, 0.1633), (4, 0.1943), (6, 0.1407)]:
    roots = sp.solve(sp.Eq(k_ * meas.subs({s1_: 1, s2_: 1 - y, s3_: y}), 1), y)
    formula = sp.Rational(2, 3) * (sp.sqrt((k_ + 1) ** 2 + 3) - (k_ + 1))
    okc = okc and any(abs(float(rt) - float(formula)) < 1e-12 for rt in roots if rt.is_real) and abs(float(formula) - claimed_v) < 1e-4
rec('open-lead', "band frame E' under pdF at (19,17,2): measure 19/160 (= 59.4% of 1/5); at (15,13,2): 62.5% of 1/4; "
                 "k*measure(1,1-y,y)=1 has the root (2/3)(sqrt((k+1)^2+3)-(k+1)) = 0.1633/0.1943/0.1407", ok and okc,
    'exact', 'n/a (conjecture section, numerical in track)')

# =====================================================================================  numeric sanity of identities
random.seed(20261207)
import numpy as np
rng = np.random.default_rng(20261207)
worst = 0.0
for trial in range(300):
    s = np.sort(rng.random(3) + 0.02)[::-1]
    Nout = int(rng.integers(3, 7))
    Mx = rng.normal(size=(Nout, Nout)) + 1j * rng.normal(size=(Nout, Nout))
    Uq, _ = np.linalg.qr(Mx)
    alphas = Uq[:3, :]                 # columns alpha_i, sum alpha alpha^dag = I_3
    Vv = np.diag(np.sqrt(s)) @ np.conj(alphas)   # columns v_i
    Dm = Vv @ Vv.conj().T
    worst = max(worst, np.abs(Dm - np.diag(s)).max())
    wv = Vv[:2, :]
    pv = (np.abs(wv) ** 2).sum(0)
    bv = np.stack([2 * np.real(np.conj(wv[0]) * wv[1]), 2 * np.imag(np.conj(wv[0]) * wv[1]),
                   np.abs(wv[0]) ** 2 - np.abs(wv[1]) ** 2])
    qv = np.abs(Vv[2]) ** 2
    worst = max(worst, abs(pv.sum() - s[0] - s[1]), np.abs(bv.sum(1) - np.array([0, 0, s[0] - s[1]])).max(),
                abs(qv.sum() - s[2]))
    # random direction, direct spinor overlap vs formula, threshold identity
    nvec_ = rng.normal(size=3)
    nvec_ /= np.linalg.norm(nvec_)
    chi = np.arccos(np.clip(nvec_[2], -1, 1)) / 2
    phi_ = np.arctan2(nvec_[1], nvec_[0])
    cvec = np.array([np.cos(chi), np.exp(1j * phi_) * np.sin(chi)])
    ov = np.abs(cvec.conj() @ wv) ** 2
    worst = max(worst, np.abs(ov - (pv + nvec_ @ bv) / 2).max())
    thv_ = rng.random()
    tt = qv / pv
    hh = bv / pv
    dd = 2 * thv_ * (1 + tt) - 1 - nvec_ @ hh
    worst = max(worst, abs((pv * dd).sum() - (2 * thv_ * (s.sum()) - s[0] - s[1] - (s[0] - s[1]) * nvec_[2])))
rec('numeric', '300 random POVM frames (3-6 outcomes): moments, overlap identity via direct spinor product, '
               'budget identity; max abs error %.2e' % worst, worst < 1e-10, 'numeric-sanity (float64)', 'n/a')

summary = dict(n_checks=len(RES), n_pass=sum(r['ok'] for r in RES), n_fail=sum(not r['ok'] for r in RES))
print(summary)
json.dump(dict(summary=summary, checks=RES, table=table), open(OUT, 'w'), indent=1)
