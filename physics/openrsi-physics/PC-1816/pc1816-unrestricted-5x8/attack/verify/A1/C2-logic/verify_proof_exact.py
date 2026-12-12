#!/usr/bin/env python3
"""Independent exact (sympy) audit of the algebraic steps behind condition (ii)
of followup/README.md lines 33-39:  s1 <= 2 m s3  for any pseudo-telepathy game.

Written from scratch (does not import the A1 track's frames.py).  Every check below is
symbolic / exact-rational unless explicitly labelled 'numerical (quadrature)'.

Steps audited (README line numbers in brackets):
  S1 [29] Born rule in the common filtered picture:  <alpha (x) beta|psi> = u_B^dag u_A,
          u_A = D^1/2 conj(alpha), u_B = D^1/2 beta,  D = diag(s1,s2,s3) (amplitudes).
  S2 [29] Both parties' filtered frames resolve the SAME D (exact non-projective complex POVMs).
  S3 [33] Moments: sum p_i = s1+s2, sum p_i h_i = (0,0,s1-s2), sum q_i = s3.
          (p h is a linear function of the 2x2 block w w^dag.)
  S4 [35] Bloch identity |c(n)^dag w|^2 = p (1 + n.h)/2 and the equivalence
          normalized overlap > 1/2  <=>  p n.h > q.
  S5 [35-37] Pointwise bad-set inequality via |x| = 2 x^+ - x.
  S6 [39] Archimedes: n_z ~ U[0,1] on the hemisphere (exact integral); |n.h| ~ U[0,1]
          (antipodal argument, plus numerical quadrature with exact azimuthal arcs).
  S7 [39] Bathtub: E[X 1_E] >= b^2/2 for X ~ U[0,1], P(E)=b (exact layer-cake integral);
          combination (S + s1 - s2) b^2/2 = s1 b^2  =>  b <= 2 r / s1.
  S8 [31,39] Two-vector lemma threshold: sqrt(cd) - sqrt((1-c)(1-d)) > 0 <=> c + d > 1,
          and the lemma itself (exact identity for the inner product decomposition).
  S9 [27] Arithmetic: 1/(2m) for 5x8, 6x7 (m=13) and 4x11 (m=15).
Writes results/proof_exact.json.
"""
import json
import os
import sympy as sp
import numpy as np
from scipy.integrate import quad

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'proof_exact.json')
I = sp.I
res = {}


def is_zero(expr):
    e = sp.simplify(sp.expand(expr))
    return e == 0


# ------------------------------------------------------------------ S1 Born rule
s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
ar = sp.symbols('ar0:3', real=True)
ai = sp.symbols('ai0:3', real=True)
br = sp.symbols('br0:3', real=True)
bi = sp.symbols('bi0:3', real=True)
alpha = sp.Matrix([ar[k] + I * ai[k] for k in range(3)])
beta = sp.Matrix([br[k] + I * bi[k] for k in range(3)])
svec = [s1, s2, s3]
# |psi> = sum_i s_i |i>|i>  as a 9-vector, index 3*i+j
psi = sp.zeros(9, 1)
for k in range(3):
    psi[3 * k + k] = svec[k]
ab = sp.Matrix([alpha[i] * beta[j] for i in range(3) for j in range(3)])   # alpha (x) beta
amp_direct = (ab.H * psi)[0]
Dh = sp.diag(*[sp.sqrt(x) for x in svec])
uA = Dh * alpha.conjugate()
uB = Dh * beta
amp_frame = (uB.H * uA)[0]
res['S1_born_rule_amplitude_identity'] = bool(is_zero(amp_direct - amp_frame))

# ------------------------------------------------------------------ S2 exact POVMs resolve D
def cayley(A):
    """Exact unitary (I - iA)(I + iA)^-1 for Hermitian A with rational entries."""
    n = A.shape[0]
    return (sp.eye(n) - I * A) * (sp.eye(n) + I * A).inv()


A1 = sp.Matrix([[1, sp.Rational(1, 2) + I / 3, 2], [sp.Rational(1, 2) - I / 3, -1, I], [2, -I, sp.Rational(1, 3)]])
A2 = sp.Matrix([[0, 1 - I, sp.Rational(2, 7)], [1 + I, sp.Rational(3, 2), -2 * I], [sp.Rational(2, 7), 2 * I, -1]])
U1, U2 = sp.simplify(cayley(A1)), sp.simplify(cayley(A2))
assert sp.simplify(U1.H * U1 - sp.eye(3)) == sp.zeros(3, 3)
assert sp.simplify(U2.H * U2 - sp.eye(3)) == sp.zeros(3, 3)
# isometry C^3 -> C^6 with Gaussian-rational entries: W = [3/5 U1; 4/5 U2]
W = sp.Matrix.vstack(sp.Rational(3, 5) * U1, sp.Rational(4, 5) * U2)
assert sp.simplify(W.H * W - sp.eye(3)) == sp.zeros(3, 3)
# six rank-one effects alpha_k alpha_k^dag with alpha_k = conj(row_k)^T  (a genuinely
# non-projective complex 6-outcome POVM); sum alpha alpha^dag = W^dag W = I
alphas = [W[k, :].H for k in range(6)]
assert sp.simplify(sum((a * a.H for a in alphas), sp.zeros(3, 3)) - sp.eye(3)) == sp.zeros(3, 3)
D = sp.diag(s1, s2, s3)
FA = [Dh * a.conjugate() for a in alphas]          # Alice's filtered frame
FB = [Dh * a for a in alphas]                      # Bob using the same POVM
resA = sp.simplify(sum((u * u.H for u in FA), sp.zeros(3, 3)) - D)
resB = sp.simplify(sum((u * u.H for u in FB), sp.zeros(3, 3)) - D)
res['S2_alice_frame_resolves_D'] = resA == sp.zeros(3, 3)
res['S2_bob_frame_resolves_D'] = resB == sp.zeros(3, 3)
# Born probabilities for all 36 outcome pairs equal |u_B^dag u_A|^2, exactly
psi_num = psi
ok = True
for ka, a in enumerate(alphas):
    for kb, b in enumerate(alphas):
        EA, EB = a * a.H, b * b.H
        p_born = (psi_num.H * sp.kronecker_product(EA, EB) * psi_num)[0]
        p_frame = sp.Abs((FB[kb].H * FA[ka])[0]) ** 2
        if not is_zero(sp.expand(p_born - sp.expand(((FB[kb].H * FA[ka])[0]) * sp.conjugate((FB[kb].H * FA[ka])[0])))):
            ok = False
res['S2_born_probabilities_36_pairs_exact'] = ok

# ------------------------------------------------------------------ S3 moments
w1r, w1i, w2r, w2i = sp.symbols('w1r w1i w2r w2i', real=True)
w1, w2 = w1r + I * w1i, w2r + I * w2i
M = sp.Matrix([[w1 * sp.conjugate(w1), w1 * sp.conjugate(w2)], [w2 * sp.conjugate(w1), w2 * sp.conjugate(w2)]])
p = sp.expand(w1 * sp.conjugate(w1) + w2 * sp.conjugate(w2))
ph = [sp.expand(2 * sp.re(w1 * sp.conjugate(w2))), sp.expand(2 * sp.im(sp.conjugate(w1) * w2)),
      sp.expand(w1 * sp.conjugate(w1) - w2 * sp.conjugate(w2))]
# linear map L(M) = (2 Re M12, -2 Im M12, M11 - M22), trace = M11 + M22
L = [2 * sp.re(M[0, 1]), -2 * sp.im(M[0, 1]), M[0, 0] - M[1, 1]]
res['S3_ph_is_linear_in_block'] = all(is_zero(ph[k] - L[k]) for k in range(3)) and is_zero(p - (M[0, 0] + M[1, 1]))
# w w^dag = (p/2)(I + h.sigma)  (Bloch convention: e1 <-> +z)
sx = sp.Matrix([[0, 1], [1, 0]]); sy = sp.Matrix([[0, -I], [I, 0]]); sz = sp.Matrix([[1, 0], [0, -1]])
res['S3_block_equals_half_p_I_plus_ph_sigma'] = sp.simplify(
    M - (p * sp.eye(2) + ph[0] * sx + ph[1] * sy + ph[2] * sz) / 2) == sp.zeros(2, 2)
# hence for the block diag(s1,s2): trace s1+s2, Bloch (0,0,s1-s2); check on the exact frame too
def bloch_of(u):
    a, b = u[0], u[1]
    return (sp.expand(a * sp.conjugate(a) + b * sp.conjugate(b)),
            [sp.expand(2 * sp.re(a * sp.conjugate(b))), sp.expand(2 * sp.im(sp.conjugate(a) * b)),
             sp.expand(a * sp.conjugate(a) - b * sp.conjugate(b))],
            sp.expand(u[2] * sp.conjugate(u[2])))


for name, frame in (('alice', FA), ('bob', FB)):
    P = sum(bloch_of(u)[0] for u in frame)
    PH = [sum(bloch_of(u)[1][k] for u in frame) for k in range(3)]
    Q = sum(bloch_of(u)[2] for u in frame)
    res['S3_moments_exact_frame_' + name] = bool(
        is_zero(P - (s1 + s2)) and is_zero(PH[0]) and is_zero(PH[1]) and is_zero(PH[2] - (s1 - s2))
        and is_zero(Q - s3))

# ------------------------------------------------------------------ S4 Bloch identity & equivalence
tau, phi = sp.symbols('tau phi', real=True)        # theta = 2 tau
n = sp.Matrix([sp.sin(2 * tau) * sp.cos(phi), sp.sin(2 * tau) * sp.sin(phi), sp.cos(2 * tau)])
c = sp.Matrix([sp.cos(tau), (sp.cos(phi) + I * sp.sin(phi)) * sp.sin(tau)])
amp = sp.conjugate(c[0]) * w1 + sp.conjugate(c[1]) * w2
lhs = sp.expand(amp * sp.conjugate(amp))
rhs = sp.expand((p + n[0] * ph[0] + n[1] * ph[1] + n[2] * ph[2]) / 2)
diff = sp.simplify(sp.expand_trig(sp.expand(lhs - rhs)))
res['S4_bloch_identity_symbolic'] = diff == 0
# c c^dag = (I + n.sigma)/2
ccd = c * c.H
res['S4_ray_has_bloch_vector_n'] = sp.simplify(sp.expand_trig(sp.expand(
    ccd - (sp.eye(2) + n[0] * sx + n[1] * sy + n[2] * sz) / 2))) == sp.zeros(2, 2)
pp, qq, nh = sp.symbols('p q nh', real=True)
# normalized overlap minus 1/2 = (p n.h - q) / (2 (p + q))  (denominator > 0 for nonzero vectors)
res['S4_equivalence_overlap_gt_half'] = is_zero((pp * (1 + nh) / 2) / (pp + qq) - sp.Rational(1, 2)
                                                - (pp * nh - qq) / (2 * (pp + qq)))

# ------------------------------------------------------------------ S5 pointwise inequality
x = sp.symbols('x', real=True)
res['S5_abs_equals_2pos_minus_x'] = all(
    sp.Abs(v) == 2 * sp.Max(v, 0) - v for v in [sp.Rational(-3, 7), sp.Integer(0), sp.Rational(5, 11)]) and \
    sp.simplify(sp.Piecewise((x, x >= 0), (-x, True)) - (2 * sp.Piecewise((x, x >= 0), (0, True)) - x)) == 0
# On B: (p_i n.h_i)^+ <= q_i for all i  =>  sum (.)^+ <= sum q_i = s3;  then
# sum p_i |n.h_i| = 2 sum (p_i n.h_i)^+ - n.(sum p_i h_i) = 2 sum(.)^+ - (s1-s2) n_z <= 2 s3 - (s1-s2) n_z.

# ------------------------------------------------------------------ S6 Archimedes / hemisphere
t, th = sp.symbols('t theta', positive=True)
# P_H(n_z <= t) = (1/2pi) * int_0^{2pi} int_{acos t}^{pi/2} sin(theta) dtheta dphi   (hemisphere area 2pi)
PH_nz = sp.simplify(sp.integrate(sp.sin(th), (th, sp.acos(t), sp.pi / 2)) * 2 * sp.pi / (2 * sp.pi))
res['S6_archimedes_P(nz<=t)'] = str(PH_nz)
res['S6_archimedes_exact'] = sp.simplify(PH_nz - t) == 0


def P_abs_nh_le_t(alpha_ang, tt):
    """numerical (quadrature): P_H(|n.h| <= t) for h = (sin a, 0, cos a); exact azimuthal arcs."""
    sa, ca = np.sin(alpha_ang), np.cos(alpha_ang)

    def frac(z):
        A = np.sqrt(max(0.0, 1 - z * z)) * sa
        B = z * ca
        if A < 1e-15:
            return 1.0 if abs(B) <= tt else 0.0
        lo = np.clip((-tt - B) / A, -1, 1)
        hi = np.clip((tt - B) / A, -1, 1)
        return (np.arccos(lo) - np.arccos(hi)) / np.pi      # 2*(acos lo - acos hi)/(2 pi)
    val, err = quad(frac, 0.0, 1.0, limit=400, epsabs=1e-13, epsrel=1e-12)
    return val, err


dev = 0.0
rows = []
for a_ang in (0.0, 0.2, 0.7, 1.1, np.pi / 2, 2.0, 3.0):
    for tt in (0.05, 0.25, 0.5, 0.75, 0.95):
        v, e = P_abs_nh_le_t(a_ang, tt)
        dev = max(dev, abs(v - tt))
        rows.append([a_ang, tt, v])
res['S6_abs_nh_uniform_quadrature_max_dev'] = dev
res['S6_abs_nh_note'] = ('exact argument: n -> -n preserves the sphere measure and |n.h|, maps the northern '
                         'hemisphere onto the southern one; the equator is null, so P_H(|n.h|<=t) equals the '
                         'full-sphere value t (Archimedes along h). Quadrature is a numerical cross-check.')

# ------------------------------------------------------------------ S7 bathtub & combination
b = sp.symbols('b', positive=True)
res['S7_bathtub_integral'] = str(sp.integrate(b - t, (t, 0, b)))
res['S7_bathtub_integral_is_b2_over_2'] = sp.simplify(sp.integrate(b - t, (t, 0, b)) - b ** 2 / 2) == 0
# layer cake: E[X 1_E] = int_0^1 P(E, X>t) dt >= int_0^1 max(0, b - t) dt = b^2/2
S, r = s1 + s2, s3
comb = sp.simplify((S + (s1 - s2)) * b ** 2 / 2)
res['S7_combination'] = str(comb)
res['S7_combination_is_s1_b2'] = sp.simplify(comb - s1 * b ** 2) == 0
sol = sp.solve(sp.Eq(s1 * b ** 2, 2 * r * b), b)
res['S7_roots_of_s1_b2_eq_2rb'] = [str(x) for x in sol]
res['S7_coefficients_nonnegative_needed'] = 'p_i >= 0 and s1 - s2 >= 0 (ordering) and northern hemisphere n_z >= 0'

# ------------------------------------------------------------------ S8 two-vector lemma
cc, dd = sp.symbols('c d', positive=True)
res['S8_cd_minus_(1-c)(1-d)_equals_c+d-1'] = sp.expand(cc * dd - (1 - cc) * (1 - dd) - (cc + dd - 1)) == 0
# Lemma: x = sqrt(c) e^{i a} e + sqrt(1-c) x',  y = sqrt(d) e^{i b} e + sqrt(1-d) y', x',y' unit, perp e.
# x^dag y = sqrt(cd) e^{i(b-a)} + sqrt((1-c)(1-d)) <x',y'>, |<x',y'>| <= 1, so
# |x^dag y| >= sqrt(cd) - sqrt((1-c)(1-d)), positive iff c + d > 1.  Numerical spot check of tightness:
rng = np.random.default_rng(5)
worst_gap, tight = np.inf, 0.0
for _ in range(20000):
    e = rng.normal(size=3) + 1j * rng.normal(size=3); e /= np.linalg.norm(e)
    xv = rng.normal(size=3) + 1j * rng.normal(size=3); xv /= np.linalg.norm(xv)
    yv = rng.normal(size=3) + 1j * rng.normal(size=3); yv /= np.linalg.norm(yv)
    cN, dN = abs(np.vdot(e, xv)) ** 2, abs(np.vdot(e, yv)) ** 2
    lb = np.sqrt(cN * dN) - np.sqrt((1 - cN) * (1 - dN))
    worst_gap = min(worst_gap, abs(np.vdot(xv, yv)) - lb)
res['S8_lemma_random_min_slack(numerical, should be >= -1e-12)'] = float(worst_gap)

# ------------------------------------------------------------------ S9 arithmetic
res['S9_bounds'] = {'5x8': str(sp.Rational(1, 2 * (5 + 8))), '6x7': str(sp.Rational(1, 2 * (6 + 7))),
                    '4x11': str(sp.Rational(1, 2 * (4 + 11)))}

res['all_exact_checks_pass'] = all(v is True for k, v in res.items() if isinstance(v, bool))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
json.dump(res, open(OUT, 'w'), indent=1, default=str)
print(json.dumps(res, indent=1, default=str))
