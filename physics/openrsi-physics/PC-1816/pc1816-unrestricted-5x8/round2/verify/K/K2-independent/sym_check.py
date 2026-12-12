"""Independent exact (sympy) re-check of claim K2 (track K, round 2).

Claim: at threshold 1/2 with the common ray e(n) = (c(n), 0), n uniform on the
north hemisphere H, the bad set B of one input (no outcome with normalized
overlap > 1/2) has mu_H(B) <= s3/s1, attained by the filtered basis frame
E = {(sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0)} whose bad set is exactly
{0 <= n_z <= s3/s1}; hence every game has s1 < m s3.

This script was written from my own derivation; it does not import or copy the
track's code.  Each check prints OK/FAIL and the summary goes to
results/sym_check.json.
"""
import json
import os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = {}


def record(name, ok, note):
    OUT[name] = {"ok": bool(ok), "note": note}
    print(("OK   " if ok else "FAIL ") + name + " : " + note, flush=True)


I = sp.I
th, ph = sp.symbols('theta phi', real=True)
a1, b1, a2, b2 = sp.symbols('a1 b1 a2 b2', real=True)
s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)

# Pauli matrices and qubit ray with Bloch vector n(theta, phi)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -I], [I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
nvec = sp.Matrix([sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)])
c = sp.Matrix([sp.cos(th / 2), sp.exp(I * ph) * sp.sin(th / 2)])

# ---- S1: c c^dag = (I + n.sigma)/2 (so c(n) has Bloch vector n)
lhs = c * c.H
rhs = (sp.eye(2) + nvec[0] * sx + nvec[1] * sy + nvec[2] * sz) / 2
record("S1_ray_bloch", sp.simplify(sp.expand_complex(lhs - rhs)) == sp.zeros(2, 2),
       "c(n) c(n)^dag = (I + n.sigma)/2 for c = (cos th/2, e^{i ph} sin th/2)")

# ---- S2: w w^dag = (p I + P.sigma)/2 with P = (2Re(w1 w2*), 2Im(w1* w2), |w1|^2-|w2|^2), |P| = p
w = sp.Matrix([a1 + I * b1, a2 + I * b2])
p = sp.expand(a1**2 + b1**2 + a2**2 + b2**2)
w1, w2 = w[0], w[1]
Px = sp.expand(2 * sp.re(w1 * sp.conjugate(w2)))
Py = sp.expand(2 * sp.im(sp.conjugate(w1) * w2))
Pz = sp.expand((a1**2 + b1**2) - (a2**2 + b2**2))
lhs = w * w.H
rhs = (p * sp.eye(2) + Px * sx + Py * sy + Pz * sz) / 2
ok2 = sp.simplify(sp.expand_complex(lhs - rhs)) == sp.zeros(2, 2)
ok2b = sp.expand(Px**2 + Py**2 + Pz**2 - p**2) == 0
record("S2_vector_bloch", ok2 and ok2b,
       "w w^dag = (p I + P.sigma)/2 and |P|^2 = p^2 (P = p h, h unit Bloch vector of w)")

# ---- S3: overlap identity |c^dag w|^2 = (p + n.P)/2
ov = sp.expand_complex((c.H * w)[0] * sp.conjugate((c.H * w)[0]))
target = (p + nvec[0] * Px + nvec[1] * Py + nvec[2] * Pz) / 2
record("S3_overlap", sp.simplify(sp.expand(sp.expand_trig(ov - target))) == 0,
       "|c(n)^dag w|^2 = (p + n.P)/2")

# ---- S4: moments from sum w_i w_i^dag = diag(s1,s2): by S2 this sum equals
# ((sum p_i) I + (sum P_i).sigma)/2, so comparing Pauli coefficients
Sp, Qx, Qy, Qz = sp.symbols('Sp Qx Qy Qz', real=True)
M = (Sp * sp.eye(2) + Qx * sx + Qy * sy + Qz * sz) / 2
sol = sp.solve(list(M - sp.diag(s1, s2)), [Sp, Qx, Qy, Qz], dict=True)
ok4 = len(sol) == 1 and sp.simplify(sol[0][Sp] - (s1 + s2)) == 0 and sol[0][Qx] == 0 \
    and sol[0][Qy] == 0 and sp.simplify(sol[0][Qz] - (s1 - s2)) == 0
record("S4_moments", ok4, "sum p_i = S = s1+s2, sum P_i = Delta z with Delta = s1-s2 (unique solution)")

# ---- S5: threshold 1/2: r = (p+n.P)/(2(p+q)) <= 1/2  <=>  q - n.P >= 0 (since p+q>0)
pp, qq, nP = sp.symbols('pp qq nP', real=True)
expr = sp.Rational(1, 2) - (pp + nP) / (2 * (pp + qq))
record("S5_threshold", sp.simplify(expr * 2 * (pp + qq) - (qq - nP)) == 0,
       "(1/2 - r)*2(p+q) = q - n.P, so bad (r<=1/2) <=> d := q/p - n.h >= 0 (p>0)")

# ---- S6: slack identity sum p_i d_i = sum q_i - Delta n_z (linear, from S4)
K = 4
ps = sp.symbols('p0:%d' % K, positive=True)
qs = sp.symbols('q0:%d' % K, nonnegative=True)
hs = [sp.Matrix(sp.symbols('h%d_0:3' % i, real=True)) for i in range(K)]
nx, ny, nz = sp.symbols('nx ny nz', real=True)
nn = sp.Matrix([nx, ny, nz])
d = [qs[i] / ps[i] - nn.dot(hs[i]) for i in range(K)]
lhs = sp.expand(sum(ps[i] * d[i] for i in range(K)))
sumPh = sum((ps[i] * hs[i] for i in range(K)), sp.zeros(3, 1))
rhs = sp.expand(sum(qs) - nn.dot(sumPh))
ok6 = sp.simplify(lhs - rhs) == 0
# substituting sum p_i h_i = Delta z gives sum q_i - Delta n_z
record("S6_slack_identity", ok6,
       "sum p_i d_i = sum q_i - n.(sum p_i h_i) = sum q_i - Delta n_z  (<= s3 - Delta n_z)")

# ---- S7: Archimedes: area{a <= n_z <= b} = 2 pi (b - a)
aa, bb = sp.symbols('aa bb', real=True)
t = sp.symbols('t', real=True)
area = sp.integrate(sp.integrate(sp.sin(t), (t, sp.acos(bb), sp.acos(aa))), (ph, 0, 2 * sp.pi))
record("S7_archimedes", sp.simplify(area - 2 * sp.pi * (bb - aa)) == 0,
       "area of zone {a<=n_z<=b} (-1<=a<=b<=1) = 2 pi (b-a); measure on H (area 2pi) = b-a")

# ---- S8: bathtub (layer cake) lower bound value
A, kap, sig, alp = sp.symbols('A kappa sigma alpha', positive=True)
lc = sp.integrate(A - 2 * sp.pi * sig / kap, (sig, 0, kap * A / (2 * sp.pi)))
record("S8_layer_cake", sp.simplify(lc - kap * A**2 / (4 * sp.pi)) == 0,
       "int_0^{kappa A/2pi} (A - 2 pi sigma/kappa) dsigma = kappa A^2/(4 pi)")

# ---- S9: bathtub equality case: on the band {alpha/kappa - A/2pi <= u <= alpha/kappa}
# (u = n.k, dA = 2 pi du) the integral of alpha - kappa u is exactly kappa A^2/(4 pi)
u = sp.symbols('u', real=True)
band = sp.integrate((alp - kap * u) * 2 * sp.pi, (u, alp / kap - A / (2 * sp.pi), alp / kap))
record("S9_bathtub_equality", sp.simplify(band - kap * A**2 / (4 * sp.pi)) == 0,
       "band attains the bathtub bound (it is the unique minimizer up to null sets)")

# ---- S10: final algebra. S A^2/4pi <= s3 A - Delta A^2/4pi  <=> A/(2pi) <= s3/s1 (A>0)
S_, D_ = s1 + s2, s1 - s2
ineq = s3 * A - D_ * A**2 / (4 * sp.pi) - S_ * A**2 / (4 * sp.pi)
# ineq = A*(s3 - s1 A/(2 pi)) -> >= 0 iff A/(2pi) <= s3/s1
record("S10_final_algebra", sp.simplify(ineq - A * (s3 - s1 * A / (2 * sp.pi))) == 0,
       "s3 A - (S+Delta) A^2/(4pi) = A (s3 - s1 A/(2pi)); so mu_H(B) = A/2pi <= s3/s1")

# ---- S11: two-vector lemma: |x^dag y| >= sqrt(ab) - sqrt((1-a)(1-b)) > 0 iff a+b > 1
ta, tb = sp.symbols('ta tb', positive=True)
record("S11_two_vector", sp.expand(ta * tb - (1 - ta) * (1 - tb) - (ta + tb - 1)) == 0,
       "ab - (1-a)(1-b) = a+b-1: overlaps > 1/2 with the common ray give non-orthogonal picks")

# ---- S12: the frame E resolves D and is the filtered frame of an orthonormal basis
Dm = sp.diag(s1, s2, s3)
E = [sp.Matrix([sp.sqrt(s1 / 2), 0, sp.sqrt(s3 / 2)]),
     sp.Matrix([sp.sqrt(s1 / 2), 0, -sp.sqrt(s3 / 2)]),
     sp.Matrix([0, sp.sqrt(s2), 0])]
res = sp.simplify(sum((v * v.H for v in E), sp.zeros(3, 3)) - Dm)
alph = [sp.simplify(sp.diag(1 / sp.sqrt(s1), 1 / sp.sqrt(s2), 1 / sp.sqrt(s3)) * v) for v in E]
gram = sp.simplify(sp.Matrix(3, 3, lambda i, j: (alph[i].H * alph[j])[0]))
record("S12_E_resolves_D", res == sp.zeros(3, 3) and gram == sp.eye(3),
       "sum_i v_i v_i^dag = D for E, and D^{-1/2} v_i (conj) is an orthonormal basis")

# ---- S13: normalized overlaps of E's vectors with e(n), directly from the vectors
rs = []
for v in E:
    wv = sp.Matrix([v[0], v[1]])
    ovl = sp.simplify(sp.expand_complex((c.H * wv)[0] * sp.conjugate((c.H * wv)[0])))
    rs.append(sp.simplify(ovl / (v.H * v)[0]))
zz = sp.symbols('z', real=True)
# expected: r1 = r2 = s1 (1+z) / (2 (s1+s3)),  r3 = (1-z)/2  with z = n_z = cos(theta)
exp1 = s1 * (1 + zz) / (2 * (s1 + s3))
exp3 = (1 - zz) / 2
ok13 = all(sp.simplify(sp.trigsimp(rs[i] - exp1.subs(zz, sp.cos(th)))) == 0 for i in (0, 1)) \
    and sp.simplify(sp.trigsimp(rs[2] - exp3.subs(zz, sp.cos(th)))) == 0
record("S13_E_overlaps", ok13,
       "r_1 = r_2 = s1(1+n_z)/(2(s1+s3)), r_3 = (1-n_z)/2 (computed from the vectors)")

# ---- S14: good/bad conditions of E: r_1 > 1/2 <=> n_z > s3/s1 ; r_3 > 1/2 <=> n_z < 0
g1 = sp.simplify((exp1 - sp.Rational(1, 2)) * 2 * (s1 + s3))   # = s1 n_z - s3
g3 = sp.simplify((exp3 - sp.Rational(1, 2)) * 2)               # = -n_z
ok14 = sp.simplify(g1 - (s1 * zz - s3)) == 0 and sp.simplify(g3 + zz) == 0
record("S14_E_bad_set", ok14,
       "sign(r_1-1/2)=sign(s1 n_z - s3), sign(r_3-1/2)=sign(-n_z): bad set = {0<=n_z<=s3/s1}")

# ---- S15: its measure on H is s3/s1 (Archimedes with a=0, b=s3/s1 <= 1)
record("S15_E_measure", sp.simplify(area.subs({aa: 0, bb: s3 / s1}) / (2 * sp.pi) - s3 / s1) == 0,
       "mu_H({0<=n_z<=s3/s1}) = s3/s1: the per-input bound is attained")

# ---- S16: for E the slack identity is attained with equality (consistency)
# p = (s1/2, s1/2, s2), h = (z, z, -z), q = (s3/2, s3/2, 0)
pE = [s1 / 2, s1 / 2, s2]
qE = [s3 / 2, s3 / 2, 0]
hzE = [1, 1, -1]
dE = [qE[i] / pE[i] - hzE[i] * zz for i in range(3)]
record("S16_E_slack", sp.simplify(sum(pE[i] * dE[i] for i in range(3)) - (s3 - (s1 - s2) * zz)) == 0,
       "for E: sum p_i d_i = s3 - Delta n_z identically")

# ---- S17: for E on its bad set every bathtub is tight: int_B d_i dA = A^2/4pi, int_B n_z = A^2/4pi
cz = s3 / s1
AE = 2 * sp.pi * cz
int_d1 = sp.integrate((cz - zz) * 2 * sp.pi, (zz, 0, cz))
int_d3 = sp.integrate(zz * 2 * sp.pi, (zz, 0, cz))
ok17 = sp.simplify(int_d1 - AE**2 / (4 * sp.pi)) == 0 and sp.simplify(int_d3 - AE**2 / (4 * sp.pi)) == 0
record("S17_E_tight", ok17, "for E all bathtub inequalities in the chain are equalities")

allok = all(v["ok"] for v in OUT.values())
OUT["_all_ok"] = allok
os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
with open(os.path.join(HERE, "results", "sym_check.json"), "w") as f:
    json.dump(OUT, f, indent=1)
print("ALL OK" if allok else "SOME FAILED")
