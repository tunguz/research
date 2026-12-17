"""Symbolic checks for hessian_vertex.md. No numerical ODE input is used."""

import sympy as sp

R = sp.Rational


def zero(expr):
    assert sp.factor(sp.cancel(expr)) == 0, expr


def first_law():
    M, eps, r, a, left, right, dm, dp = sp.symbols(
        "M eps r a left right dm dp", positive=True
    )
    K = 8 * M**3 * (1 - M) ** 2 * (1 - 2 * M)
    zd = -2 * sp.log(8 * M**3 * (1 - M))
    zero((zd.diff(M) / K.diff(M)).subs(M, R(1, 2)) - 16)
    k = eps**2 * (1 - r**2) / 4
    V = lambda f: eps * f.diff(eps) - r * f.diff(r)
    LL = dm * sp.log(eps * (1 - r)) + dp * sp.log(eps * (1 + r))
    P = dm * (1 + r) + dp * (1 - r)
    zero(V(eps * r))
    zero(V(k) * (1 - r**2) - 2 * k)
    zero(V(LL) * (1 - r**2) - P)
    ell = (1 - r**2) * R(3, 4) * (
        a * (V(LL) + left) + (1 - a) * (2 * V(sp.log(k)) + right)
    ) - 1
    zero(
        ell - 2 + 3 * a - R(3, 4) * (a * P + (1 - r**2) * (a * left + (1 - a) * right))
    )
    zero(
        ell.subs({left: 0, right: 16 * V(k)})
        - 2
        + 3 * a
        - R(3, 4) * a * P
        - 24 * k * (1 - a)
    )

    # Differentiate the actual same-slope comparison at the corner.
    K0 = sp.Symbol("K0")
    L = 2 - 3 * a + R(3, 4) * a * P + 24 * K0
    m, q = (2 * L - 1) / (6 * L), (2 * a - 1) / (2 * L)
    ka = 8 * m * (m * m - q * q) * (1 - 2 * m) * ((1 - m) ** 2 - q * q)
    corner = {a: 0, K0: 0}
    zero(ka.subs(corner))
    zero(ka.diff(K0).subs(corner) - 1)
    zero(ka.diff(a).subs(corner) - P / 32)
    print("PASS endpoint derivative, first law and two leading Kerr terms")


def maximum():
    c, B, w = sp.symbols("gamma B w", positive=True)
    r = sp.Symbol("rho", real=True)
    b = (3 + r) / (16 * B * sp.sqrt(1 - r**2))
    u = sp.Symbol("u", real=True)
    f = R(2, 3) * ((2 - c) * u - c * sp.log(sp.exp(u) + b))
    fstar = -R(1, 3)
    b0 = b.subs(r, fstar)
    w0 = (2 - c) * b0 / (2 * (c - 1))
    at = {r: fstar, w: w0}

    def value(expr):
        return expr.subs(sp.exp(u), w).subs(at)

    zero(b0 - sp.sqrt(2) / (8 * B))
    zero(value(f.diff(u)))
    zero(value(f.diff(r)))
    zero(value(f.diff(u, r)))
    zero(value(f.diff(u, 2)) + 4 * (c - 1) * (2 - c) / (3 * c))
    zero(value(f.diff(r, 2)) + R(27, 16) * (c - 1))
    assert sp.simplify(w0.subs(c, sp.sqrt(2)) - 1 / (8 * B)) == 0
    assert sp.simplify((1 + b0 / w0).subs(c, sp.sqrt(2)) - 1 - sp.sqrt(2)) == 0
    t = sp.Symbol("t", positive=True)
    da, dl = t / B, 6 * t**2 * (1 - r**2) + 3 * t * (r - 1) / (4 * B)
    jac = sp.Matrix([da, dl]).jacobian([t, r]).det()
    zero(jac.subs(r, fstar) - (4 * t * t + 3 * t / (4 * B)) / B)
    zero(
        (2 * w / sp.sqrt(1 - r * r)).subs({r: fstar, w: 1 / (8 * B)})
        - 3 / (8 * sp.sqrt(2) * B)
    )
    print(
        "PASS critical point, both negative eigenvalues, regular slope chart and scales"
    )


def classification():
    c, R0, r = sp.symbols("gamma R rho")
    ratio = (2 - c) / (2 * (c - 1))
    zero((2 - c * (2 * R0 + 1) / (R0 + 1)).subs(R0, ratio))
    for P, target in ((1 + r, 1), (2 + 2 * r, 1), (3 + r, (1 + 3 * r) / (3 + r))):
        wp = (1 - r * r) * P.diff(r) / P
        zero(r + wp - target)
        zero(
            (-2 * r - c * (-2 * r * R0 + wp) / (R0 + 1) + c * target / (R0 + 1)).subs(
                R0, ratio
            )
        )
    print("PASS three angular residuals")


if __name__ == "__main__":
    first_law()
    maximum()
    classification()
