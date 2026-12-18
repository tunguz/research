"""Exact identities and polynomial inequalities for jacobi_sign.md."""

from sympy import (
    Poly,
    Rational as Q,
    binomial,
    cancel,
    diff,
    expand,
    factorial,
    simplify,
    sqrt,
    symbols,
)


if not __debug__:
    raise RuntimeError("Enable assertions.")


r, y = symbols("r y")


def positive_on_open_square(f):
    """Nonnegative tensor Bernstein coefficients, at least one strictly positive."""
    poly = Poly(cancel(f), r, y)
    n, m = poly.degree_list()
    coeffs = [
        sum(
            c * binomial(i, a) * binomial(j, b) / (binomial(n, a) * binomial(m, b))
            for (a, b), c in poly.terms()
            if a <= i and b <= j
        )
        for i in range(n + 1)
        for j in range(m + 1)
    ]
    assert min(coeffs) >= 0 and max(coeffs) > 0


def comparison():
    alpha = Q(4, 25)
    x = Q(175, 16) * r
    assert x.subs(r, 1) == Q(7, 4) / alpha
    T = 1 + Q(4, 5) * x / 6 + (Q(4, 5) * x) ** 2 / 120
    f = cancel((1 - 16 * alpha + 4 * alpha**2 * x) * T**2 + Q(35, 4) * (T**2 - 1) / x)
    positive_on_open_square(f)
    assert f.subs(r, 0) > 0 and f.subs(r, 1) > 0
    elow = sum(1 / factorial(i) for i in range(6))
    assert (Q(175, 64) / elow) ** 7 < Q(26, 25) ** 4
    b, d, z, H = symbols("b d z H", positive=True)
    M = b * z**2 + d**2 + d * H
    H2 = z**4 + 2 * b * z**2 + d**2

    def reduce(v):
        return Poly(cancel(v).as_numer_denom()[0], H).rem(Poly(H**2 - H2, H)).is_zero

    # Logarithmic derivatives of the two explicit weights f, with z'=-H.
    logM_s = (-H * diff(M, z) - 2 * z * (z * z + b) * diff(M, H)) / M
    assert reduce(-H / z - logM_s / 4 + (H + d) / (2 * z))
    assert reduce(logM_s / 4 + (H - d) / (2 * z))
    assert reduce((H + d) ** 2 - z**4 - 2 * M)
    assert reduce(
        4 * (1 + d / H) / (H + d)
        - (diff(M, d) + diff(M, H) * d / H) / M
        - (2 - z**4 / M) / H
    )
    delta = 25 - 16 * b**2 + 12 * d**2
    numer = 5 * (325 - 270 * b - 264 * b**2 + 128 * b**3 + (198 - 144 * b) * d**2)
    assert (
        expand(
            65 * delta
            - numer
            - 1350 * b
            - 280 * b**2
            + 640 * b**3
            + (210 - 720 * b) * d**2
        )
        == 0
    )
    assert 1350 - 640 * Q(2, 5) ** 2 - 210 * Q(2, 5) > 0
    # Even and odd envelope bounds at s=2, including the maximum of Y.
    common = 65 * Q(26, 25)
    assert (common * Q(21, 20) / 2) ** 4 < 40**4 * Q(13, 20)
    assert common**4 * Q(21, 20) ** 2 * Q(13, 20) < 65**4
    assert (Q(8, 45) * 40) ** 2 < 2 * Q(21, 4) ** 2
    assert (Q(8, 45) * 65) ** 2 < 2 * Q(17, 2) ** 2
    print("PASS Gaussian comparison, projected weight identities and both cubic bounds")


def slopes():
    u, v = symbols("u v")
    L, R = 1 - 2 * u - v, 1 - u - 2 * v
    b = (L + R) / 2
    D = 3 * (u * v + (u + v) * (1 - u - v)) - 2 * u * v * (1 - u - v)
    p = (u + v) * (1 - v)
    j = 2 * (1 - u) * v * (1 - u - v)
    K = 4 * (u + v) * u * v * (1 - u - v) * (1 - u) * (1 - v)
    assert expand(K - 2 * u * p * j) == 0
    assert expand(p - 2 * u * (1 - u) - L * (v - u)) == 0
    assert expand(j - 2 * (1 - u) * (p - u)) == 0
    assert expand(K.diff(v) - 4 * u * (1 - u) * R * (u + 2 * v * (1 - u - v))) == 0
    for sign, h, B in (
        (1, p, v * (1 - u**2 - v)),
        (-1, v * (1 - u - v), (1 - u) * (3 * u + 2 * v) * (1 - v)),
    ):
        A = sign * u * (1 - u) * R
        assert expand((A * K.diff(u) + B * K.diff(v)) * h - K * D * R) == 0
        if sign < 0:
            assert (
                expand(2 * A + B - (1 - u) * (2 * u**2 + u * v + u + 2 * v * (1 - v)))
                == 0
            )
        penalty = (1 - u) * (
            Q(21, 4) * (v * b - u * R) if sign > 0 else Q(17, 2) * (v * b + u * R)
        )
        polys = [
            3 * (A + B) - 2 * b * penalty,
            R * (2 * A + B) + L * (A + 2 * B) - 2 * L * R * penalty,
        ]
        a = Q(1, 5) + Q(2, 15) * r
        z = Q(2, 5) + r / 10
        small, large = (1 - y) * a, (1 - y) * a + y * z
        for i, poly in enumerate(polys):
            positive_on_open_square(poly.subs({u: small, v: large}))
            if sign < 0:
                positive_on_open_square(poly.subs({u: large, v: small}))
                # The common diagonal is interior to the physical domain.
                positive_on_open_square(poly.subs({u: a, v: a}))
    print("PASS jet algebra, effective slope bounds on both tilt triangles")


def residue():
    x, k, a, c, t = symbols("x k a c t", positive=True)
    # x is the remaining proper distance, z the volume distance.
    q = k * x / 2
    z = k * x**2 / 4
    Z = q ** Q(7, 2) * a
    dZ = q ** Q(7, 2) * (-2 * t / sqrt(3)) * z ** (-3)
    assert simplify(-Z.diff(x) * dZ + Z * dZ.diff(x) - 2 * sqrt(3) * k**4 * a * t) == 0
    assert simplify(Q(7, 2) * Q(5, 2) - Q(35, 4)) == 0
    print("PASS irregular cap Wronskian including the inward scale")


if __name__ == "__main__":
    comparison()
    slopes()
    residue()
