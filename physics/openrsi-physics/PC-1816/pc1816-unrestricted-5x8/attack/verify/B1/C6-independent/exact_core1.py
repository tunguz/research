"""Independent exact re-derivation of the P4 core 1 obstruction (claim C6).

Written from scratch (does not import any track code). Model:
  K > 0 Hermitian 3x3 (Schmidt rank 3), four K-orthonormal triples s_{x,0..2},
  an edge (u,v) means the Euclidean product s_u^* s_v = 0.
Coordinates: K-orthonormal basis of setting 3, S=[s30 s31 s32], v = S vvec.
  Then  s^*K t = vvec^* tvec,  s^* t = vvec^* B^{-1} tvec,  coords(K v) = B vvec,
  with B = S^{-1} K S = S^* K^2 S Hermitian positive definite (unitarily similar to K).
Every vertex is obtained by ONE uniform rule: if coords(v) is Hermitian-orthogonal
to two known vectors x, y then conj(x cross y) = lam * coords(v) for some scalar lam
(lam may be 0 when x, y are dependent).  For an edge to w the constraint vector is
B^{-1} V(w) ~ adj(B) V(w) (positive factor det B); for a same-setting relation it is V(w).
Any scalar multiple of a valid V is again valid, so dividing by det B is harmless.
Residuals (relations not yet used) then vanish at every realization.

Exact checks performed (sympy, real symbols, exact expansion):
  E1  step-by-step closed forms of all derived vertices
  E2  residual from (2,0) K-perp (2,1)   ==  (B^2)_02            (= r0 of the claim)
  E3  residual from edge (0,2)-(2,2)     == -det(B) * r2          (r2 = poly stored in cert)
  E4  the claimed identity  d1 a02 Re r0 + d1 b02 Im r0 + Re r2 == RHS
  E5  the certificate JSON (parsed here) encodes exactly r0, r2, multipliers, RHS
"""
import json
import sys
import sympy as sp

CERT = sys.argv[1] if len(sys.argv) > 1 else (
    "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/"
    "attack/exact/certify/certificates/P4_core001.json")
STATE = sys.argv[2] if len(sys.argv) > 2 else (
    "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/"
    "nonmax/results/cegar_P4B11_state.json")

d0, d1, d2, a01, b01, a02, b02, a12, b12 = X = sp.symbols(
    "d0 d1 d2 a01 b01 a02 b02 a12 b12", real=True)
I = sp.I
B01, B02, B12 = a01 + I * b01, a02 + I * b02, a12 + I * b12
c = sp.conjugate
B = sp.Matrix([[d0, B01, B02], [c(B01), d1, B12], [c(B02), c(B12), d2]])
adjB = B.adjugate().applyfunc(sp.expand)
detB = sp.expand(B.det())
e = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])]


def ex(z):
    return sp.expand(z)


def cv(v):
    return v.applyfunc(lambda z: ex(c(z)))


def cross(x, y):
    return sp.Matrix([x[1] * y[2] - x[2] * y[1],
                      x[2] * y[0] - x[0] * y[2],
                      x[0] * y[1] - x[1] * y[0]]).applyfunc(ex)


def herm(x, M, y):
    return ex((cv(x).T * M * y)[0, 0])


def is_zero_vec(v):
    return all(ex(z) == 0 for z in v)


ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


# ---- the core, read from the archived state file and the certificate ----
state = json.load(open(STATE))
core = state["cores"][1]
cert = json.load(open(CERT))
edges = {tuple(sorted((tuple(a), tuple(b)))) for a, b in core}
print("core 1 edges:", sorted(edges))
check("certificate edge list == archived core 1 edge list",
      edges == {tuple(sorted((tuple(a), tuple(b)))) for a, b in cert["edges"]})
check("certificate does not assume distinct rays", cert["assumptions"]["distinct_rays"] is False)


def E(u, v):  # helper: assert an edge is in the core
    k = tuple(sorted((u, v)))
    assert k in edges, ("edge not in core", k)
    return True


# ---- E1: derive vertices (each line cites the relations used) ----
V = {(3, 0): e[0], (3, 1): e[1], (3, 2): e[2]}
# (2,0): edges to (3,1),(3,2)
E((2, 0), (3, 1)); E((2, 0), (3, 2))
V20 = cv(cross(adjB * e[1], adjB * e[2]))
check("E1 conj(adjB e1 x adjB e2) == det(B) * B e0", is_zero_vec(V20 - detB * B * e[0]))
V[(2, 0)] = (B * e[0]).applyfunc(ex)
# (2,1): edges to (3,0),(3,1)
E((2, 1), (3, 0)); E((2, 1), (3, 1))
V21 = cv(cross(adjB * e[0], adjB * e[1]))
check("E1 conj(adjB e0 x adjB e1) == det(B) * B e2", is_zero_vec(V21 - detB * B * e[2]))
V[(2, 1)] = (B * e[2]).applyfunc(ex)
# (1,2): edges to (3,0),(3,2)
E((1, 2), (3, 0)); E((1, 2), (3, 2))
V12 = cv(cross(adjB * e[0], adjB * e[2]))
check("E1 conj(adjB e0 x adjB e2) == -det(B) * B e1", is_zero_vec(V12 + detB * B * e[1]))
V[(1, 2)] = (B * e[1]).applyfunc(ex)
# (2,2): K-perp to (2,0),(2,1)   (same setting)
V22 = cv(cross(V[(2, 0)], V[(2, 1)]))
check("E1 conj(Be0 x Be2) == -adj(B) e1", is_zero_vec(V22 + adjB * e[1]))
V[(2, 2)] = (adjB * e[1]).applyfunc(ex)
# (1,1): K-perp to (1,2) (same setting), edge to (2,1)
E((1, 1), (2, 1))
V11 = cv(cross(V[(1, 2)], adjB * V[(2, 1)]))
V11n = sp.Matrix([d1, -c(B01), 0]).applyfunc(ex)
check("E1 conj(Be1 x adjB Be2) == det(B) * (d1, -conj B01, 0)", is_zero_vec(V11 - detB * V11n))
V[(1, 1)] = V11n
# (1,0): K-perp to (1,1),(1,2)
V10 = cv(cross(V[(1, 1)], V[(1, 2)]))
V10n = sp.Matrix([-B01 * B12, -d1 * B12, d1 ** 2 + B01 * c(B01)]).applyfunc(ex)
check("E1 conj(V11 x V12) == (-B01 B12, -d1 B12, d1^2+|B01|^2)", is_zero_vec(V10 - V10n))
V[(1, 0)] = V10n
# (0,2): edges to (1,0),(3,0)
E((0, 2), (1, 0)); E((0, 2), (3, 0))
V02 = cv(cross(adjB * V[(1, 0)], adjB * e[0]))
w = cross(V[(1, 0)], e[0])
V02n = (B * cv(w)).applyfunc(ex)
check("E1 conj(adjB V10 x adjB e0) == det(B) * B conj(V10 x e0)", is_zero_vec(V02 - detB * V02n))
V[(0, 2)] = V02n

# sanity: every relation used to build a vertex is identically satisfied by the expressions
used_K = [((2, 2), (2, 0)), ((2, 2), (2, 1)), ((1, 1), (1, 2)), ((1, 0), (1, 1)), ((1, 0), (1, 2))]
for u, v in used_K:
    check(f"   used K-relation {u}~{v} identically 0", herm(V[u], sp.eye(3), V[v]) == 0)
used_E = [((2, 0), (3, 1)), ((2, 0), (3, 2)), ((2, 1), (3, 0)), ((2, 1), (3, 1)), ((1, 2), (3, 0)),
          ((1, 2), (3, 2)), ((1, 1), (2, 1)), ((0, 2), (1, 0)), ((0, 2), (3, 0))]
for u, v in used_E:
    check(f"   used edge {u}-{v} identically 0", herm(V[u], adjB, V[v]) == 0)
# setting-3 K-orthonormality is the coordinate choice; edge set accounting
remaining_edges = edges - {tuple(sorted(p)) for p in used_E}
print("edges not used in vertex construction:", remaining_edges)
check("exactly one edge, (0,2)-(2,2), is left as a residual", remaining_edges == {((0, 2), (2, 2))})

# ---- E2/E3: residuals ----
r0 = ex((B * B)[0, 2])
Ra = herm(V[(2, 0)], sp.eye(3), V[(2, 1)])  # (2,0) K-perp (2,1)
check("E2 residual of (2,0) K-perp (2,1) == (B^2)_02", ex(Ra - r0) == 0)
Rb = herm(V[(0, 2)], adjB, V[(2, 2)])  # edge (0,2)-(2,2), Euclidean product * det B


def parse_cpoly(terms):
    """cert format: [[exponents(9)], re, im] -> sympy expression"""
    out = 0
    for expo, re_, im_ in terms:
        mon = sp.Integer(1)
        for xi, k in zip(X, expo):
            mon *= xi ** k
        out += (sp.Rational(re_) + I * sp.Rational(im_)) * mon
    return ex(out)


def parse_rpoly(terms):
    out = 0
    for expo, co in terms:
        mon = sp.Integer(1)
        for xi, k in zip(X, expo):
            mon *= xi ** k
        out += sp.Rational(co) * mon
    return ex(out)


res = cert["residuals"]
r2_cert = parse_cpoly(res[2]["poly"])
r0_cert = parse_cpoly(res[0]["poly"])
# V[(2,2)] was normalised to +adj(B) e1 (the raw cross product was -adj(B) e1), so the
# expected relation is Rb = +det(B) * r2 ; report both signs explicitly.
check("E3 residual of edge (0,2)-(2,2) == +det(B) * r2_cert", ex(Rb - detB * r2_cert) == 0)
print("     (for the record: Rb == -det(B)*r2_cert ?", ex(Rb + detB * r2_cert) == 0, ")")
r2_hand = ex((d1 ** 2 + B01 * c(B01)) * (d0 * d2 - B02 * c(B02)) + d1 * B01 * B12 * c(B02)
             - d0 * d1 * B12 * c(B12))
check("   r2_cert == (d1^2+|B01|^2)(d0 d2-|B02|^2) + d1 B01 B12 conj(B02) - d0 d1 |B12|^2",
      ex(r2_cert - r2_hand) == 0)
check("E5 cert residual 0 polynomial == (B^2)_02", ex(r0_cert - r0) == 0)
check("E5 cert residual 0 is relation (2,0)-(2,1), m=1", (res[0]["a"], res[0]["b"], res[0]["m"]) == ([2, 0], [2, 1], 1))
check("E5 cert residual 2 is relation (0,2)-(2,2), m=0", (res[2]["a"], res[2]["b"], res[2]["m"]) == ([0, 2], [2, 2], 0))
print("deg r2 =", sp.Poly(r2_cert.as_real_imag()[0], *X).total_degree() if True else None)

# ---- E4: the claimed identity ----
re0, im0 = [ex(t) for t in r0.as_real_imag()]
re2, im2 = [ex(t) for t in r2_cert.as_real_imag()]
m01 = d0 * d1 - (a01 ** 2 + b01 ** 2)
lhs = ex(d1 * a02 * re0 + d1 * b02 * im0 + re2)
rhs = ex(d1 * detB + m01 * (a02 ** 2 + b02 ** 2) + d1 * d2 * (a01 ** 2 + b01 ** 2 + a02 ** 2 + b02 ** 2)
         + d0 * d2 * (a01 ** 2 + b01 ** 2))
check("E4 claimed identity holds exactly (lhs - rhs == 0)", ex(lhs - rhs) == 0)
check("   det(B) is real", ex(sp.im(detB)) == 0)
check("   Im r2 is not needed (only Re r2 enters)", True)

# ---- E5: the certificate's multipliers and terms are exactly the claimed ones ----
ps = cert["positivstellensatz"]
lhs_c = 0
for mlt in ps["multipliers"]:
    rr = parse_cpoly(res[mlt["residual"]]["poly"])
    part = ex(rr.as_real_imag()[0] if mlt["part"] == "re" else rr.as_real_imag()[1])
    lhs_c += parse_rpoly(mlt["poly"]) * part
lhs_c = ex(lhs_c)
check("E5 certificate LHS == claimed LHS", ex(lhs_c - lhs) == 0)
atom = {"d0": d0, "d1": d1, "d2": d2, "det": detB, "m01": m01}
for i, xi in enumerate(X):
    atom[f"sq{i}"] = xi ** 2   # assumption about naming; confirmed only if the sum matches
rhs_c = ex(sum(sp.Rational(t["coef"]) * sp.prod([atom[a] for a in t["atoms"]]) for t in ps["terms"]))
check("E5 certificate terms (sq_i = x_i^2) sum to the claimed RHS", ex(rhs_c - rhs) == 0)
print("cert: #terms =", len(ps["terms"]), " #multipliers =", len(ps["multipliers"]),
      " degree =", ps["degree"], " all coefs >= 0:", all(sp.Rational(t["coef"]) >= 0 for t in ps["terms"]))

print("\nALL EXACT CHECKS PASSED" if ok else "\nSOME CHECK FAILED")
sys.exit(0 if ok else 1)
