"""Exact first-variation bounds for the radial curvature integral in bend_radial.md."""

from fractions import Fraction as Q
from math import comb, isqrt
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

R = 10**9


def up(x):
    return Q(-((-x.numerator * R) // x.denominator), R)


def root(x):
    return Q(1 + isqrt((x.numerator * R**2) // x.denominator), R)


@lru_cache(maxsize=None)
def moment(k, j, x):
    return up(
        sum(comb(j, i) * (-x) ** i / (k + j + i + 1) for i in range(j + 1))
        / (1 - x) ** (j + 1)
    )


def bound(g, G, h, d, steps=48):
    # g <= G(0) <= G. The less sharp choices of constants are intentional.
    S = Q(7, 25)
    r = h / steps
    ap = max(Q(0), Q(1, 2) - 2 * g * (1 - g))
    am = max(Q(0), 2 * G * (1 - G) - max(Q(31, 128), g + Q(1, 40)))
    a = max(ap, am)
    theta = 1 - 3 * max(Q(0), min(Q(1, 3), g - am * h - S * h * h / 2))

    def Gmax(x):
        return up(G + ap * x + S * x * x / 2)

    assert 0 <= theta <= 1 and h <= Q(2, 5)
    assert 1 + max(0, 6 * Gmax(h) - 2) * h <= 2 * (1 - theta * h)
    W0 = up(S * 10 / 3)
    H = up(G * d / 2)
    H1 = up(min(1, Q(61, 100) + d) + d * G * (1 - 2 * g))
    B = up(d * root(1 + 4 * (1 - g) ** 2 + G**2 * (Q(3, 2) - 2 * g) ** 2))
    l = lp = wc = I = IV = J = 0
    for i in range(1, steps + 1):
        x = i * r
        gm = Gmax(x)
        m = moment(0, 2, theta * x)
        w = up(10 * S * m)
        wp = up(max(6, 28 * gm - 6) * w * moment(0, 3, theta * x))

        # Affine positive map from an assumed bound b on delta Y
        # to its Volterra majorant at the right endpoint.
        def local(b):
            hh = H + r * H1 + r * r * b / 2
            ll = l + r * lp + 3 * r * r * hh
            pp = lp + 6 * r * hh
            f = 10 * b + ll * wp + 3 * pp * w
            c = m * f
            return B + r * (gm * c + w * hh), hh, ll, pp, f, c

        beta = local(Q(0))[0]
        slope = local(Q(1))[0] - beta
        assert 0 <= slope < 1
        newB = up(beta / (1 - slope))
        test, hh, ll, pp, f, c = local(newB)
        assert test <= newB and newB >= B
        H, H1, l, lp, B = up(hh), up(H1 + r * newB), up(ll), pp, newB
        # lp integrates the nondecreasing step bound hh with no rounding.
        newJ = up(lp / x * (f / (2 * (1 - theta * x)) + 3 * c))
        assert newJ >= J
        J = newJ
        I += up(r * H * c)
        wc += up(r * gm * m)
        IV += up(r * gm * x * J * moment(1, 2, theta * x))
    zp = d * root(1 + 4 * (1 - g) ** 2)
    zg = root((2 / g) ** 2 + (2 - 4 * g) ** 2 + 4)
    zq = zp * a + 2 * S
    zQ = zg * a + zp * S + G * W0 + zq * 2
    A = 1 + h * zp + h * h * zg / 2 + h**3 * zq + h**4 * zQ / 4
    C = w * h**3 / 6
    D = 10 + 3 * w * h**3 + wp * h**4 / 4
    vcoef = h * (1 - theta * h) * m
    Jcoef = h * h * J * (1 - theta * h) * moment(1, 2, theta * h)
    margin = 1 - C - D * wc
    assert margin > 0
    axis = (Q(1, 2) + G**2 * root(Q(2))) * d * d + 2 * G * d
    return up(axis + 2 * (I + IV) * A / margin), up(
        2 * ((I + IV) * D * vcoef / margin + Jcoef)
    )


# (h, angular bound on the tangent's component perpendicular to e) -> (A, B).
INITIAL = {
    (Q(1, 4), Q(1, 4)): (1, 1),
    (Q(1, 4), Q(3, 4)): (4, 3),
    (Q(2, 5), Q(1, 4)): (12, 8),
    (Q(2, 5), Q(3, 4)): (43, 26),
}


def transfer_vector(V, T, Rcut, Edot):
    """The seven coefficients in the cut pairing, in the order of §4."""
    n, z, h, dn, dz, dh, k = map(Q, V)
    t, r, e = map(Q, (T, Rcut, Edot))
    if min(t, r) <= 0:
        raise ValueError("Expected positive cut time and R")
    return (
        dz + 6 * e * h,
        -z / t,
        dn,
        -n / t,
        -6 * (r * dh + e * n),
        6 * r * h / t,
        -k,
    )


def support_residual(bounds, center, error=None):
    """Left side of (8) using bend_tail.budget and one combined vector.

    Supply the center and absolute componentwise errors of the entire
    vector in parentheses, for a single sign and a chosen admissible r.
    Use rational numbers or decimal strings for exact comparisons.
    """
    radii = tuple(map(Q, (*bounds[2:], bounds.I_tail)))
    c = tuple(map(Q, center))
    err = (Q(0),) * 7 if error is None else tuple(map(Q, error))
    if (
        len(c) != 7
        or len(err) != 7
        or len(radii) != 7
        or min(*radii, *err, bounds.B_tail) < 0
    ):
        raise ValueError("Expected seven coordinates and nonnegative errors")
    return (
        Q(bounds.B_tail)
        + c[0]
        + err[0]
        + sum(a * (abs(b) + e) for a, b, e in zip(radii, c, err))
    )


def coordinates():
    import sympy as s

    g, p, Y, W, r, q = s.symbols("g p Y W r q", positive=True)
    y = s.Matrix([g, p, Y, W, r, q])
    f = s.Matrix([p, Y, g * W, (-10 * Y - 3 * q * W) / r, q, 6 * g - 2])

    def dx(a):
        return sum(a.diff(v) * F for v, F in zip(y, f))

    P = q * p + r * Y - r * p * p / g + 2 * g * (1 - g)
    L = P / g
    ep = L * p / g
    up = L * (2 * p / g + dx(P) / P)
    R = r / L
    rp = s.factor(L * dx(R))
    K = s.factor(g**2 * P * (rp * up - 3 * R * ep**2 - 6 * g * L + 4 * L - L**2))
    for a in [
        dx(K),
        L * dx(rp) - (6 * g * L - 4 * L + 2 * L**2 - K / (g**2 * P)),
        L * dx(up) + 3 * ep**2,
        L * dx(R * ep) - (2 * g * L - 2 * L + L**2),
    ]:
        assert s.factor(a) == 0
    # Full six-dimensional adjoint, including the singular weight z_W / r.
    zg, zp, zy, v, zr, zq = s.symbols("zg zp zy v zr zq")
    z = s.Matrix([zg, zp, zy, r * v, zr, zq])
    rhs = -f.jacobian(y).T * z
    jac = s.Matrix(
        [
            -W * zy - 6 * zq,
            -zg,
            10 * v - zp,
            3 * q * v - g * zy,
            f[3] * v,
            3 * W * v - zr,
        ]
    )
    assert (rhs - jac).applyfunc(s.factor) == s.zeros(6, 1)
    H, Hp, B, C, l, lp = s.symbols("H Hp B C l lp")
    u = s.Matrix([H, Hp, B, C, l, lp])
    cp = (f.jacobian(y) * u)[3]
    H2 = sum(zi * (u.T * s.hessian(fi, y) * u)[0] for zi, fi in zip(z, f))
    assert s.factor(H2 - 2 * zy * H * C + 2 * v * (l * cp + 3 * lp * C)) == 0
    # Axis pullback (4), and its contraction with the axis Hessian.
    P, D, a, b, c, n0, n1, n2 = s.symbols("P D a b c n0 n1 n2")
    ax = s.Matrix([g, P - 2 * g * (1 - g), D - 2 * (1 - g) * (P - g)])
    J = ax.jacobian([g, P, D]) * s.diag(g / 2, 1, 1)
    z0 = s.Matrix(
        [
            2 * n0 / g + (2 - 4 * g) * n1 + (2 - 8 * g + 8 * g * g - 2 * P) * n2,
            n1 + 2 * (1 - g) * n2,
            n2,
        ]
    )
    assert (J.T * z0 - s.Matrix([n0, n1, n2])).applyfunc(s.factor) == s.zeros(3, 1)
    line = s.Matrix([a, b, c])
    f1 = J * line
    f2 = f1.jacobian([g, P, D]) * s.diag(g / 2, 1, 1) * line
    assert (
        s.factor(
            z0.dot(f2)
            - n0 * a * a / 2
            - g * g * (z0[1] - z0[2]) * a * a
            - 2 * g * n2 * a * b
        )
        == 0
    )
    print("PASS coordinate, adjoint, forcing and axis identities", flush=True)


def homogeneous():
    import sympy as s

    g, P, D, m, x, p, r = s.symbols("g P D m x p r")
    pi = P**2 / g**2 + (6 - 4 / g) * P + 2 * D / g
    L = 2 * (1 - m)
    base = {g: m, P: m * L, D: m * L * (1 - 2 * m)}
    grad = s.Matrix([g * pi.diff(g) / 2, pi.diff(P), pi.diff(D)])
    n = s.Matrix([L * (4 * m - 1), 2, 2 / m])
    assert (grad.subs(base) - n).applyfunc(s.cancel) == s.zeros(3, 1)
    xi = s.Matrix([x, p, -m * p - m * (1 - m) * (4 * m - 1) * x])
    assert s.expand(n.dot(xi)) == 0
    Hess = grad.jacobian([g, P, D]) * s.diag(g / 2, 1, 1)
    q = xi.dot(Hess.subs(base) * xi)
    z = x + p / (m * L)
    upper = 6 * L * (6 - 8 * m) * (x / 2 - L * z / (6 - 8 * m)) ** 2
    for f in (
        s.Rational(11, 2) / m * xi.dot(xi) - q,
        s.Rational(9, 5) / m * xi.dot(xi) + q - upper,
    ):
        A = s.hessian(s.cancel(f), (x, p)) / 2
        for minor in (A[1, 1], A.det()):
            v = s.cancel(minor.subs(m, (2 + 3 * r) / (6 + 6 * r)))
            for poly in s.fraction(v):
                assert min(s.Poly(poly, r).all_coeffs()) > 0
    print("PASS homogeneous family -11/4 < k < 9/10", flush=True)


def verify():
    import bend_tail

    coordinates()
    homogeneous()
    assert 1 < Q(61, 100) ** 2 * (1 + 4 * (1 - Q(86, 256)) ** 2)
    assert Q(7, 256) < Q(31, 1024) and Q(171, 512) < Q(86, 256)
    assert transfer_vector([1, 2, 3, 4, 5, 6, 7], 2, 1, 1) == (
        23,
        -1,
        4,
        -Q(1, 2),
        -42,
        9,
        -7,
    )
    empty = bend_tail.budget(2, "1/160", "19/10", 0, 0, 0, 0, 0)
    assert support_residual(empty, [-2] * 7, ["1/2"] * 7) == -Q(3, 2)
    for (h, d), (A, B) in INITIAL.items():
        vals = [bound(Q(i, 256), Q(i + 1, 256), h, d) for i in range(7, 86)]
        m, n = map(max, zip(*vals))
        assert m < A and n < B
        print("PASS h", h, "d", d, "maxima", m, n, "bounds", A, B, flush=True)


if __name__ == "__main__":
    verify()
