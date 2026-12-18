"""Exact checks for four_analytic.md and an optional floating-point comparison."""

import argparse
from collections import defaultdict
from itertools import combinations
from math import comb, prod

from sympy import Poly, Rational as Q, diff, symbols


def positive(label, poly, left=0, right=1, open_left=False):
    """Check on left <= x < right and y > 0 by x=(left+right*u)/(1+u)."""
    n = int(poly.degree(0))
    terms = defaultdict(int)
    for (i, j), c in poly.terms():
        for k in range(i + 1):
            d = c * comb(i, k) * left ** (i - k) * right**k
            if d:
                for m in range(n - i + 1):
                    terms[k + m, j] += d * comb(n - i, m)
    bad = {key: v for key, v in terms.items() if v < 0}
    if bad or not any(v > 0 and (open_left or i == 0) for (i, j), v in terms.items()):
        raise ArithmeticError(label, bad)
    print(f"{label}: {sum(1 for v in terms.values() if v > 0)} positive coefficients")


def matching_identities():
    """Check conservation, cap evaluation and the nodal ODE in four_patch.md."""
    G, A, r, u, v = state = symbols("G A r u v")
    field = (A, r*A/2+u, 6*G-2-r**2/2, r*u-G*v, 10*u-3*r*v/2)

    def ds(expr):
        return sum(diff(expr, w)*z for w, z in zip(state, field)).expand()

    def zero(expr):
        if expr.expand() != 0:
            raise ArithmeticError(expr)

    # Work polynomially, clearing all denominators before division.
    B = 2*G**2*(1-G) + G*(r*A+u) - A**2
    U = G*ds(B) - A*B
    T = G*ds(U) - 2*A*U + r*G*U/2
    K = Poly(B*T-U**2+B**3-2*G**3*B**2, *state).exquo(
        Poly(G**3, *state)).as_expr()
    zero(ds(K))
    zero(K - K.subs({A: -A, r: -r, v: -v}))
    a, d, e, t, p, D = symbols("a d e t p D")
    # t here is 1/r. Polynomiality rules out all negative powers.
    cap = Poly(K.subs({A: a*t, r: 1/t, u: d*t**2, v: -e*t**3}), t)
    zero(cap.eval(0).subs({a: p-2*G*(1-G), d: D-2*(1-G)*(p-G)}) - 2*G*p*D)
    zero(ds(ds(v)) + r*ds(v)/2 + (ds(r)/4 + r**2/16
         + 35*G/2 - Q(5, 2) - 35*r**2/16)*v)
    print("PASS angular integral, cap formula, orientation and nodal equation")


def exact():
    matching_identities()
    # In the variance estimate replace q inside I J_0/(I+J_0) by L u(1-u).
    u = symbols("u")
    shape = u*(1-u)
    mass = (shape**2).integrate(u)
    total = mass.subs(u, 1)
    product = shape**3 * (10+15*shape+36*shape**2)/30
    if (mass*(total-mass) - product*total).expand() != 0:
        raise ArithmeticError("variance polynomial")
    for length, bound in [(Q(3, 5), 1), (Q(137, 200), 5)]:
        ratio = Q(8, 9)*length**2*(2*length-1)/(1-length)**3
        if ratio > bound or (bound == 5 and ratio == 5):
            raise ArithmeticError("length bound")
        print(f"length {length}, variance bound {ratio}")

    x, y = symbols("x y")
    h = (1 + x) / 2
    c = [-Q(1, 2), 1 - 3*h, 3*h - 2, 1, 1 - 3*h/2, 3*h/2 - Q(1, 2)]
    d = [2 * diff(z, x) for z in c]

    def poly(z):
        return Poly(z, x, y, domain="QQ")

    X, Y, L = map(poly, [x, y, y + 3*h - 1])
    f = [L + poly(z) for z in c]
    w = prod(f)
    v = [w.exquo(z) for z in f]
    p = L * sum(v) - 6*w
    r = sum(a*b for a, b in zip(d, v))
    upper = L*r + (3 + Q(3, 2)*Y)*p
    positive("P_L", p)
    # B/L = -r/p has sharp length-independent upper and lower bounds.
    positive("decreasing logarithmic response, x > 0",
             r.diff(y)*p - r*p.diff(y), open_left=True)
    if (6*p+(1+3*X)*r).eval(y, 0).as_expr() != 0:
        raise ArithmeticError("small-y endpoint")
    if (p.degree(y) != 4 or r.degree(y) != 4 or
            (6*X*p+(1+3*X**2)*r).degree(y) >= 4):
        raise ArithmeticError("large-y endpoint")
    positive("upper", L*r + (3 + 2*Y)*p)
    positive("extreme lower", -upper, left=Q(3, 5))
    positive("extreme upper", upper + (1-X)*Y*p)
    positive("extreme radial", L*w - p*Y, left=Q(3, 5))

    # A fixed-K/(ah) path through a maximum bends above the Kerr level curve.
    N = sum((a*p + (b-L)*r).exquo(b)**2 for a, b in zip(d, f))
    positive("fixed ratio curvature", L*w.exquo(Y)*N - (Q(2, 3) + 3*(1-X))*p**3)

    # Hessian of the full comparison, in (L,h) coordinates.
    A = L**2 * sum(z*z for z in v) - 6*w**2
    B = sum(a*b**2 for a, b in zip(d, v))
    C = sum((a*b)**2 for a, b in zip(d, v))
    D = L**2 * sum(
        ((d[i]-d[j])*w.exquo(f[i]*f[j]))**2 for i, j in combinations(range(6), 2)
    ) - 6*C
    H = (1-X**2)**2
    J = 8*(1+X**2)

    def power_minors(beta, power):
        # Scale the coframe by L and 1-x^2 and clear w^2 before
        # subtracting the rank-one term from exponentiation.
        t = r*(1-X**2)-4*X*beta*w
        off = B*L*(1-X**2) - power*p*t
        top = A-power*p**2
        determinant = top*(C*H+beta*J*w**2-power*t**2)-off**2
        return top, determinant.exquo(w**2)

    for beta in (Q(1, 4), Q(2)):
        positive(f"cube root determinant, beta={beta}", power_minors(beta, Q(1, 3))[1])

    for beta in (Q(7, 10), Q(71, 100)):
        for name, minor in zip(("leading entry", "determinant"), power_minors(beta, Q(1, 2))):
            label = f"square root {name}, beta={beta}"
            cut1, cut2 = Q(3, 50), Q(3, 10)
            positive(label+" outer", minor, cut2)
            positive(label+" middle", minor, cut1, cut2)
            # In the central strip use y_new = L - 3/5 > 0.
            shifted = sum(v*X**i*(Y+Q(1, 10)-Q(3, 2)*X)**j
                          for (i, j), v in minor.terms())
            positive(label+" central", shifted, 0, cut1)
    positive("curvature determinant", L**2 * (D*H + Q(1, 8)*J*A) - C*H - Q(1, 8)*J*w**2)


def survey():
    import numpy as np
    from scipy.linalg import qr
    import hessian_census as hc

    dt = np.eye(6)[4]

    def derivatives(row):
        for _ in range(4):
            E, J, *_ = hc.proj(row)
            ds = E @ J[:, 5] / (J[:, 5] @ J[:, 5])
            if abs(ds) < 1e-12:
                break
            row[5] -= ds
        E, J, _, _, (length, h, count), (dl, dh) = hc.proj(row)
        if h < 0.5:
            h = 1-h
            dh = -dh
        x, y = 2*h-1, length+1-3*h
        tau = dt + x*dh/(h*(1-h))
        tangents = hc.tangent(J)
        B = np.vstack([tau, dh]) @ tangents
        a, b = np.linalg.solve(B.T, tangents.T @ dl)
        # Cross-check the linear solve by keeping four independent matching rows.
        M = J[qr(J.T, pivoting=True)[2][:4]]
        a2, b2 = np.linalg.solve(np.vstack([M, tau, dh]).T, dl)[4:]
        return count, x, y, a, b, a2, b2, max(abs(E)), np.linalg.cond(B)

    data = np.array([derivatives(row) for _, n, _, row in hc.rows() if n == 4])
    if not np.isfinite(data).all() or not (data[:, 0] == 4).all():
        raise ArithmeticError("invalid numerical survey")
    _, x, y, a, b, a2, b2, errors, cond = data.T
    print(f"Floating point only, {len(data)} rows, max matching residual {max(errors):.3g}")
    print(f"max chart condition {max(cond):.3g}, max discrepancies "
          f"{max(abs(a-a2)):.3g}, {max(abs(b-b2)):.3g}")
    for label, u, v in (("SVD", a, b), ("QR", a2, b2)):
        above = v > 3 + 2*y
        below = v < 3*x
        inside = ~above & ~below
        margins = np.maximum.reduce([-u, 3*x-v, v-(3+2*y)])
        print(f"{label}: below {sum(below)}, above {sum(above)}, "
              f"inside {sum(inside)}, inside and rising {sum(inside & (u>0))}, "
              f"min violation {min(margins):.9g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survey", action="store_true", help="also sample the order-four census")
    args = parser.parse_args()
    exact()
    if args.survey:
        survey()
