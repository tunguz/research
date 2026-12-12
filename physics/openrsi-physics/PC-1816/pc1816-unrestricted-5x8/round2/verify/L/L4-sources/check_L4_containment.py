"""
Adversarial check of claim L4 (track L, PC-1816 round 2).

Claim: the project's condition (i) s1 < s2 + s3 (arbitrary finite POVMs, d = 3)
strictly contains the 'no pseudo-telepathy' content of
  - Scarani, PRA 77, 042112 (2008), arXiv:0712.2307: (|00>+|11>+g|22>)/sqrt(2+g^2)
    has nonzero local content for g > 2 (von Neumann measurements);
  - Renner et al., arXiv:2604.26605v1, Sec. VI, Result 3 (projective):
    lambda0 > (d-1)^2 lambda1, Result 4 (POVM): lambda0 > (d^2-1)^2 lambda1,
    lambda = Schmidt WEIGHTS, |psi> = sum sqrt(lambda_i)|ii>, lambda0 >= lambda1 >= ...
    (Thm 4 = Eq. (33) in Sec. VI = Eq. (65) in App. G).

Parts
  A (exact, sympy): translation of the source thresholds into amplitudes,
    the containment implication, a strictness witness, area fractions.
  B (exact + numerical): Scarani's local part P_L (each party outputs the basis
    vector with the largest overlap with |2>) works exactly for g > 2:
    analytic floor (g-2)/3 on the amplitude, attained at g = 2 by an explicit
    tied pair (so the numerically found threshold 'g >~ 2' of Scarani's Eq. (14)
    is exactly 2 for his construction); random Haar bases respect the floor.
  C (numerical): Renner Thm 4 / Eq. (33) as read, on random rank-one POVMs.

Run: OMP_NUM_THREADS=1 python check_L4_containment.py  (single process)
"""
import json
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import numpy as np
import sympy as sp

OUT = os.path.dirname(os.path.abspath(__file__))
res = {}


def log(*a):
    print(*a)
    sys.stdout.flush()


# ---------------------------------------------------------------- Part A
log("=== Part A (exact, sympy) ===")
g = sp.symbols("g", positive=True)
lam0 = g**2 / (2 + g**2)
lam1 = 1 / (2 + g**2)
d = 3
kP = (d - 1) ** 2          # Result 3 factor
kG = (d**2 - 1) ** 2       # Result 4 factor
assert kP == 4 and kG == 64

# Scarani family thresholds in Renner's language
POS = sp.Interval.open(0, sp.oo)
solA1 = sp.solve_univariate_inequality(lam0 > sp.Rational(2, 3), g, relational=False, domain=POS)
solA2 = sp.solve_univariate_inequality(lam0 > kP * lam1, g, relational=False, domain=POS)
solA3 = sp.solve_univariate_inequality(lam0 > kG * lam1, g, relational=False, domain=POS)
# (i) boundary on the line s2 = s3: amplitudes (g, 1, 1) (g >= 1): s1 = s2 + s3  <=> g = 2
solA4 = sp.solve(sp.Eq(g, 1 + 1), g)
log("lambda0 > 2/3 on Scarani family:", solA1)
log("lambda0 > 4 lambda1 (Result 3, d=3):", solA2)
log("lambda0 > 64 lambda1 (Result 4, d=3):", solA3)
log("(i) boundary s1 = s2 + s3 on (g,1,1):", solA4)
assert solA1 == sp.Interval.open(2, sp.oo)
assert solA2 == sp.Interval.open(2, sp.oo)
assert solA3 == sp.Interval.open(8, sp.oo)
assert solA4 == [2]
# lambda0 + (d-1) lambda1 = 1 with equal tail <=> condition lambda0 > (d-1)/d (Renner's remark)
l0 = sp.symbols("l0", positive=True)
cond = sp.solve_univariate_inequality(l0 > kP * (1 - l0) / (d - 1), l0, relational=False, domain=sp.Interval.Lopen(0, 1))
log("equal-tail Result 3 condition in d=3:", cond)
assert cond == sp.Interval.Lopen(sp.Rational(2, 3), 1)

# Amplitude translation: lambda0 > k lambda1 <=> s1 > sqrt(k) s2 (weights = amplitudes^2)
s1, s2, s3 = sp.symbols("s1 s2 s3", nonnegative=True)
assert sp.sqrt(kP) == 2 and sp.sqrt(kG) == 8

# Containment: s1 > 2 s2 and s2 >= s3  =>  s1 - (s2 + s3) = (s1 - 2 s2) + (s2 - s3) > 0
expr = sp.expand((s1 - 2 * s2) + (s2 - s3) - (s1 - s2 - s3))
assert expr == 0
log("identity s1-s2-s3 = (s1-2 s2)+(s2-s3): OK  => {s1>2 s2} and {s1>8 s2} lie in {s1>s2+s3}")

# Strictness witness (exact rationals, unnormalized amplitudes; normalization irrelevant)
w = (sp.Integer(15), sp.Integer(10), sp.Integer(4))
viol_i = w[0] >= w[1] + w[2]
in_R3 = w[0] > 2 * w[1]
in_R4 = w[0] > 8 * w[1]
on_line = w[1] == w[2]
log("witness s ~ (15,10,4): violates (i):", viol_i, " in Result-3 region:", in_R3,
    " in Result-4 region:", in_R4, " on Scarani line s2=s3:", on_line)
assert viol_i and not in_R3 and not in_R4 and not on_line
# Endpoint on the line: s ~ (2,1,1) (= D = diag(4,1,1)/6 in weights) is excluded by (i) (tie case),
# not covered by Scarani (g > 2) nor Result 3 (strict) nor Result 4.
e = (sp.Integer(2), 1, 1)
assert e[0] >= e[1] + e[2] and not (e[0] > 2 * e[1])
log("endpoint s ~ (2,1,1): excluded by (i) only (Scarani/Result 3 need g > 2)")

# Area fractions in amplitude-ratio coordinates x = s2/s1, y = s3/s1, 0 <= y <= x <= 1 (area 1/2)
x, y = sp.symbols("x y", nonnegative=True)
tri = sp.Rational(1, 2)
area_i = sp.integrate(sp.integrate(1, (y, 0, x)), (x, 0, sp.Rational(1, 2))) + \
    sp.integrate(sp.integrate(1, (y, 0, 1 - x)), (x, sp.Rational(1, 2), 1))
area_R3 = sp.integrate(sp.integrate(1, (y, 0, x)), (x, 0, sp.Rational(1, 2)))
area_R4 = sp.integrate(sp.integrate(1, (y, 0, x)), (x, 0, sp.Rational(1, 8)))
fr = {"(i)_violation": area_i / tri, "Renner_Result3": area_R3 / tri,
      "Renner_Result4": area_R4 / tri}
log("area fractions (exclusion regions):", {k: str(v) for k, v in fr.items()})
assert fr["(i)_violation"] == sp.Rational(1, 2)
assert fr["Renner_Result3"] == sp.Rational(1, 4)
assert fr["Renner_Result4"] == sp.Rational(1, 64)
res["partA_exact"] = {
    "scarani_lambda0_gt_2_3": "g > 2",
    "result3_d3_on_scarani_line": "g > 2 (lambda0 > 4 lambda1)",
    "result4_d3_on_scarani_line": "g > 8 (lambda0 > 64 lambda1)",
    "condition_i_boundary_on_line": "g = 2 (excluded by (i) as well)",
    "amplitude_translation": "Result 3: s1 > 2 s2; Result 4: s1 > 8 s2",
    "containment_identity": "s1-s2-s3 = (s1-2 s2)+(s2-s3)",
    "strictness_witness": "s ~ (15,10,4): violates (i), outside Results 3-4 and off the Scarani line",
    "area_fractions": {k: str(v) for k, v in fr.items()},
}

# ---------------------------------------------------------------- Part B
log("=== Part B (Scarani construction threshold) ===")
# Floor: for |x2|^2 >= 1/3, |y2|^2 >= 1/3 (unit vectors),
# |g x2 y2 + x0 y0 + x1 y1| >= g|x2||y2| - sqrt(1-|x2|^2) sqrt(1-|y2|^2) >= (g-2)/3,
# since f(p,q) = g sqrt(pq) - sqrt((1-p)(1-q)) is increasing in p and q.
p, q = sp.symbols("p q", positive=True)
f = g * sp.sqrt(p) * sp.sqrt(q) - sp.sqrt(1 - p) * sp.sqrt(1 - q)   # p, q in (0, 1)
assert sp.simplify(f.subs({p: sp.Rational(1, 3), q: sp.Rational(1, 3)}) - (g - 2) / 3) == 0
dfp = sp.diff(f, p)
# dfp = g sqrt(q)/(2 sqrt(p)) + sqrt(1-q)/(2 sqrt(1-p)) > 0 on (0,1)^2 for g > 0
assert sp.simplify(dfp - (g * sp.sqrt(q) / (2 * sp.sqrt(p)) + sp.sqrt(1 - q) / (2 * sp.sqrt(1 - p)))) == 0
# Attainment at the floor: Alice u = (1,1,1)/sqrt3 (Fourier column, tied), Bob v = (-1,-1,1)/sqrt3
u = sp.Matrix([1, 1, 1]) / sp.sqrt(3)
v = sp.Matrix([-1, -1, 1]) / sp.sqrt(3)
amp = sp.simplify(sum(sv * u[k] * v[k] for k, sv in enumerate([1, 1, g])))
log("tied pair amplitude (unnormalized state):", amp)
assert sp.simplify(amp - (g - 2) / 3) == 0
# both are maximal-|<.|2>|^2 members of complete bases (Fourier basis F and diag(-1,-1,1) F: all ties 1/3)
om = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2   # exp(2 pi i/3), algebraic form
F = sp.Matrix(3, 3, lambda i, j: sp.expand(om ** (i * j))) / sp.sqrt(3)
Gm = (F.H * F - sp.eye(3)).applyfunc(lambda z: sp.expand(sp.expand_complex(z)))
assert Gm == sp.zeros(3, 3), Gm
assert all(sp.expand(sp.expand_complex(F[2, j] * sp.conjugate(F[2, j]))) == sp.Rational(1, 3) for j in range(3))
assert F[:, 0] == u   # Alice's tied vector is the first Fourier column
DB = sp.diag(-1, -1, 1) * F
assert DB[:, 0] == v  # Bob's tied vector is the first column of diag(-1,-1,1) F
log("floor (g-2)/3 exact and attained (tie case) -> construction threshold exactly g = 2")

rng = np.random.default_rng(20261207)


def haar(n):
    z = (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))) / np.sqrt(2)
    qm, r = np.linalg.qr(z)
    return qm * (np.diag(r) / np.abs(np.diag(r)))


worst = {}
for gv in [2.0, 2.05, 2.5, 3.0, 5.0]:
    sv = np.array([1.0, 1.0, gv]) / np.sqrt(2 + gv**2)
    floor = max(0.0, (gv - 2) / 3) ** 2 / (2 + gv**2)
    mn = np.inf
    for _ in range(20000):
        U, V = haar(3), haar(3)
        i = int(np.argmax(np.abs(U[2, :]) ** 2))
        j = int(np.argmax(np.abs(V[2, :]) ** 2))
        a = np.sum(sv * np.conj(U[:, i]) * np.conj(V[:, j]))
        mn = min(mn, abs(a) ** 2)
    worst[str(gv)] = {"min_P_selected_pair_haar_20000": mn, "analytic_floor": floor,
                      "ok": bool(mn >= floor - 1e-12)}
    log(f"g={gv}: min P over 20000 Haar pairs = {mn:.3e}, floor = {floor:.3e}")
    assert mn >= floor - 1e-12
res["partB"] = {
    "label": "exact floor + attainment (sympy); numerical Haar sampling",
    "floor_amplitude": "(g-2)/3 (unnormalized), attained by u=(1,1,1)/sqrt3, v=(-1,-1,1)/sqrt3 in tied bases",
    "equals_renner_eq35_at_d3": "(sqrt(l0)-2 sqrt(l1))/3 = (g-2)/(3 sqrt(2+g^2))",
    "haar_checks": worst,
}

# ---------------------------------------------------------------- Part C
log("=== Part C (Renner Thm 4 / Eq. (33) as read, random rank-one POVMs) ===")


def rank_one_povm(m, dim=3):
    """rows of an m x dim isometry W (W^dag W = I): vectors |A_l> = conj row; sum |A_l><A_l| = I."""
    z = (rng.standard_normal((m, dim)) + 1j * rng.standard_normal((m, dim))) / np.sqrt(2)
    qm, _ = np.linalg.qr(z)  # m x dim with orthonormal columns
    return qm  # rows are the (unnormalized) vectors


viol = 0
tight = np.inf
ntest = 0
for mA in [3, 4, 6, 9]:
    for mB in [3, 4, 6, 9]:
        for _ in range(3000):
            lam = np.sort(rng.dirichlet(np.ones(3)))[::-1]
            if rng.random() < 0.5:   # bias toward states where the bound is nontrivial
                lam = np.sort(rng.dirichlet([20, 1, 1]))[::-1]
            sq = np.sqrt(lam)
            WA, WB = rank_one_povm(mA), rank_one_povm(mB)
            assert np.allclose(WA.conj().T @ WA, np.eye(3)) and np.allclose(WB.conj().T @ WB, np.eye(3))
            ia = int(np.argmax(np.abs(WA[:, 0]) ** 2))
            ib = int(np.argmax(np.abs(WB[:, 0]) ** 2))
            amp = abs(np.sum(sq * WA[ia, :] * WB[ib, :]))
            bound = (sq[0] - sq[1] * np.sqrt((mA - 1) * (mB - 1))) / np.sqrt(mA * mB)
            ntest += 1
            if amp < bound - 1e-12:
                viol += 1
            if bound > 0:
                tight = min(tight, amp / bound)
log(f"Eq. (33) tests: {ntest}, violations: {viol}, min amp/bound (bound>0): {tight:.4f}")
assert viol == 0
res["partC"] = {"label": "numerical", "tests": ntest, "violations": viol,
                "min_ratio_amp_over_bound_when_positive": float(tight),
                "selection": "outcome with max |<0|A>|^2 on each side (local choice)"}

with open(os.path.join(OUT, "check_L4_containment.json"), "w") as fh:
    json.dump(res, fh, indent=1, default=str)
log("ALL CHECKS PASSED")
