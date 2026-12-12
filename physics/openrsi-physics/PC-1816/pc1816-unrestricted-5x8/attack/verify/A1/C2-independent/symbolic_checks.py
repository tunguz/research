"""Independent exact (sympy) checks of the algebraic steps behind condition (ii)
    s1 <= 2 m s3   (Schmidt AMPLITUDES s1>=s2>=s3, m = |X|+|Y|).

Written from scratch for the C2 adversarial verification; it does not import the
track's code.  Every check below is an exact polynomial / symbolic identity (no
floating point).  Run:  python symbolic_checks.py
"""
import json
import os
import sympy as sp

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "symbolic.json")
res = {}


def cplx(name):
    x, y = sp.symbols(name + "r " + name + "i", real=True)
    return x + sp.I * y


def is_zero(expr):
    return sp.simplify(sp.expand(expr)) == 0


# ---------------------------------------------------------------- 1. Born rule
# |psi> = sum_i s_i |i>|i>  (s_i amplitudes).  Alice effect alpha alpha^dag,
# Bob effect beta beta^dag.  amplitude <alpha (x) beta | psi>.
s = sp.symbols("s1 s2 s3", positive=True)
alpha = [cplx("a%d" % i) for i in range(3)]
beta = [cplx("b%d" % i) for i in range(3)]
psi = [0] * 9
for i in range(3):
    psi[3 * i + i] = s[i]
amp = sum(sp.conjugate(alpha[j]) * sp.conjugate(beta[k]) * psi[3 * j + k]
          for j in range(3) for k in range(3))
uA = [sp.sqrt(s[i]) * sp.conjugate(alpha[i]) for i in range(3)]   # D^{1/2} conj(alpha)
uB = [sp.sqrt(s[i]) * beta[i] for i in range(3)]                   # D^{1/2} beta
inner = sum(sp.conjugate(uB[i]) * uA[i] for i in range(3))         # uB^dag uA
res["born_rule_uBdag_uA_equals_amplitude"] = is_zero(amp - inner)

# frame identity: D^{1/2} conj(alpha) conj(alpha)^dag D^{1/2} = D^{1/2} conj(alpha alpha^dag) D^{1/2}
ok = True
for i in range(3):
    for j in range(3):
        lhs = uA[i] * sp.conjugate(uA[j])
        rhs = sp.sqrt(s[i]) * sp.sqrt(s[j]) * sp.conjugate(alpha[i] * sp.conjugate(alpha[j]))
        ok = ok and is_zero(lhs - rhs)
for i in range(3):
    for j in range(3):
        lhs = uB[i] * sp.conjugate(uB[j])
        rhs = sp.sqrt(s[i]) * sp.sqrt(s[j]) * beta[i] * sp.conjugate(beta[j])
        ok = ok and is_zero(lhs - rhs)
# => sum over a POVM (sum alpha alpha^dag = I) gives D^{1/2} I D^{1/2} = D on both sides
res["frame_identity_entrywise"] = ok

# ---------------------------------------------------------------- 2. Bloch identity
# c(n) = (C, e^{i phi} S), C = cos(theta/2), S = sin(theta/2);  Bloch vector of c is
# n = (2CS cos phi, 2CS sin phi, C^2 - S^2).  For w in C^2 define p = |w|^2 and
# P = p h = (2 Re(w1^* w2), 2 Im(w1^* w2), |w1|^2 - |w2|^2).
C, S, cf, sf = sp.symbols("C S cf sf", real=True)
w1, w2 = cplx("w1"), cplx("w2")
c1, c2 = C, (cf + sp.I * sf) * S
n = [2 * C * S * cf, 2 * C * S * sf, C ** 2 - S ** 2]
# consistency: Bloch vector of c computed with the same convention equals n (mod relations)
nc = [2 * sp.re(sp.expand(sp.conjugate(c1) * c2)), 2 * sp.im(sp.expand(sp.conjugate(c1) * c2)),
      sp.expand(c1 * sp.conjugate(c1) - c2 * sp.conjugate(c2))]
rels = [C ** 2 + S ** 2 - 1, cf ** 2 + sf ** 2 - 1]
# S^2 + C^2 - 1 and sf^2 + cf^2 - 1 have coprime leading monomials S^2, sf^2 under lex
# with S, sf first, so they form a Groebner basis; remainder 0 <=> identity mod relations.


def reduce0(expr):
    expr = sp.expand(expr)
    others = sorted(expr.free_symbols - {S, sf, C, cf}, key=str)
    _, rem = sp.reduced(expr, rels, S, sf, C, cf, *others, order="lex")
    return sp.expand(rem) == 0


res["bloch_vector_of_c_is_n"] = all(reduce0(nc[k] - n[k]) for k in range(3))
p = sp.expand(w1 * sp.conjugate(w1) + w2 * sp.conjugate(w2))
P = [2 * sp.re(sp.expand(sp.conjugate(w1) * w2)), 2 * sp.im(sp.expand(sp.conjugate(w1) * w2)),
     sp.expand(w1 * sp.conjugate(w1) - w2 * sp.conjugate(w2))]
ov = sp.expand((sp.conjugate(c1) * w1 + sp.conjugate(c2) * w2) *
               sp.conjugate(sp.conjugate(c1) * w1 + sp.conjugate(c2) * w2))
nP = sum(n[k] * P[k] for k in range(3))
res["bloch_overlap_identity |c^dag w|^2 = (p + n.(p h))/2"] = reduce0(ov - (p + nP) / 2)

# ---------------------------------------------------------------- 3. majority equivalence
# e = (c(n), 0), v = (w, v3): 2|e^dag v|^2 - |v|^2 = p n.h - q  (so overlap^2 > 1/2  <=>  p n.h > q)
v3 = cplx("v3")
q = sp.expand(v3 * sp.conjugate(v3))
res["majority_equivalence 2|e^dag v|^2-|v|^2 = p n.h - q"] = reduce0(2 * ov - (p + q) - (nP - q))

# ---------------------------------------------------------------- 4. moment identities
# w w^dag = (1/2)(p I + P.sigma) entrywise; with sum_i w_i w_i^dag = diag(s1, s2) and
# linear independence of I, sx, sy, sz this gives sum p_i = s1+s2, sum p_i h_i = (s1-s2) z.
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
W = sp.Matrix([w1, w2])
lhs = W * W.H
rhs = (p * sp.eye(2) + P[0] * sx + P[1] * sy + P[2] * sz) / 2
res["w_wdag_equals_half(pI+P.sigma)"] = all(is_zero(lhs[i, j] - rhs[i, j]) for i in range(2) for j in range(2))
s1, s2, s3 = s
Dtop = sp.diag(s1, s2)
dec = ((s1 + s2) * sp.eye(2) + (s1 - s2) * sz) / 2
res["diag(s1,s2) = ((s1+s2) I + (s1-s2) sz)/2"] = all(is_zero(Dtop[i, j] - dec[i, j]) for i in range(2) for j in range(2))
# linear independence of {I,sx,sy,sz} (trace-orthogonality)
basis = [sp.eye(2), sx, sy, sz]
gram = sp.Matrix(4, 4, lambda i, j: (basis[i].H * basis[j]).trace())
res["pauli_basis_gram_is_2I"] = gram == 2 * sp.eye(4)

# ---------------------------------------------------------------- 5. positive part
x = sp.symbols("x", real=True)
xp = sp.Symbol("xp", positive=True)
xn = sp.Symbol("xn", negative=True)
res["positive_part (|x|+x)/2 = max(x,0)"] = (sp.simplify((sp.Abs(xp) + xp) / 2 - xp) == 0 and
                                             sp.simplify((sp.Abs(xn) + xn) / 2) == 0 and
                                             (sp.Abs(0) + 0) / 2 == 0)

# ---------------------------------------------------------------- 6. hemisphere marginals
th, ph, t = sp.symbols("theta phi t", real=True)
nvec = sp.Matrix([sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)])
jac = sp.simplify((nvec.diff(th).cross(nvec.diff(ph))).norm())
res["sphere_area_element_is_sin(theta)"] = sp.simplify(jac - sp.Abs(sp.sin(th))) == 0
# with z = cos(theta), dA = dz dphi; hemisphere area 2 pi; P_H(n_z <= t) = (1/2pi) int_0^{2pi} int_0^t dz dphi
z = sp.symbols("z", real=True)
cdf_nz = sp.integrate(sp.integrate(1, (z, 0, t)), (ph, 0, 2 * sp.pi)) / (2 * sp.pi)
res["P_H(n_z<=t) = t"] = sp.simplify(cdf_nz - t) == 0
# |n.h| ~ U[0,1] on H: exact argument (antipodal map preserves measure and |n.h|, equator null,
# full-sphere law of n.h is U[-1,1] by the same Archimedes computation in a rotated frame).
cdf_full = sp.integrate(sp.integrate(1, (z, -t, t)), (ph, 0, 2 * sp.pi)) / (4 * sp.pi)
res["P_S(|n.h|<=t) = t (rotated Archimedes)"] = sp.simplify(cdf_full - t) == 0
res["note_abs_nh_hemisphere"] = ("P_H(|n.h|<=t) = 2*P_S(|n.h|<=t, n in H) = P_S(|n.h|<=t) = t by the "
                                 "antipodal symmetry n->-n (H -> -H); checked numerically by quadrature "
                                 "in hemisphere_and_badset.py")

# ---------------------------------------------------------------- 7. bathtub
b = sp.symbols("b", positive=True)
# layer cake: E[X 1_B] = int_0^1 P(X>u, B) du >= int_0^1 (b - u)^+ du = int_0^b (b-u) du
u = sp.symbols("u", real=True)
res["bathtub int_0^b (b-u) du = b^2/2"] = sp.simplify(sp.integrate(b - u, (u, 0, b)) - b ** 2 / 2) == 0
# attained by B = {X <= b}: int_0^b u du = b^2/2
res["bathtub attained by {X<=b}"] = sp.simplify(sp.integrate(u, (u, 0, b)) - b ** 2 / 2) == 0

# ---------------------------------------------------------------- 8. final algebra
r = s3
lhs_int = (s1 + s2) * b ** 2 / 2 + (s1 - s2) * b ** 2 / 2
res["(s1+s2)b^2/2 + (s1-s2)b^2/2 = s1 b^2"] = sp.simplify(lhs_int - s1 * b ** 2) == 0
sol = sp.solve(sp.Eq(s1 * b ** 2, 2 * r * b), b)
res["roots of s1 b^2 = 2 r b"] = [str(x_) for x_ in sol]
res["thresholds 1/(2m)"] = {"5x8 (m=13)": str(sp.Rational(1, 2 * 13)), "6x7 (m=13)": str(sp.Rational(1, 2 * 13)),
                           "4x11 (m=15)": str(sp.Rational(1, 2 * 15)), "4x10 (m=14)": str(sp.Rational(1, 2 * 14)),
                           "5x9 record (m=14)": str(sp.Rational(1, 2 * 14))}

# ---------------------------------------------------------------- 9. two-vector lemma
cc, dd = sp.symbols("c d", positive=True)
res["cd-(1-c)(1-d) = c+d-1"] = sp.expand(cc * dd - (1 - cc) * (1 - dd) - (cc + dd - 1)) == 0

# ---------------------------------------------------------------- negative controls
# deliberately wrong identities must be rejected by the same machinery
negc = {}
negc["wrong_sign_bloch (p - n.P)/2"] = reduce0(ov - (p - nP) / 2)
negc["wrong_majority 2|e^dag v|^2-|v|^2 = p n.h + q"] = reduce0(2 * ov - (p + q) - (nP + q))
negc["wrong_moment w w^dag = (pI - P.sigma)/2"] = all(
    is_zero(lhs[i, j] - (p * sp.eye(2) - P[0] * sx - P[1] * sy - P[2] * sz)[i, j] / 2) for i in range(2) for j in range(2))
negc["wrong_born (no conj on beta)"] = is_zero(amp - sum(uB[i] * uA[i] for i in range(3)))
negc["wrong_bathtub b^2"] = sp.simplify(sp.integrate(b - u, (u, 0, b)) - b ** 2) == 0
res["negative_controls_all_rejected"] = not any(negc.values())
res["negative_controls"] = negc

print(json.dumps(res, indent=1))
bools = [v for v in res.values() if isinstance(v, bool)]
res["all_boolean_checks_pass"] = all(bools)
res["n_boolean_checks"] = len(bools)
print("ALL PASS:", all(bools), "(%d boolean checks)" % len(bools))
with open(OUT, "w") as f:
    json.dump(res, f, indent=1)
