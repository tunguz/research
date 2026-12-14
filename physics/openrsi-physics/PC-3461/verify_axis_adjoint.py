"""Exact identities and bounds for AXIS_ADJOINT.md. Requires SymPy."""

import sympy as s

R = s.Rational
Q, Qx, G, F, Y, W = s.symbols("Q Qx G F Y W")
variables = [Q, Qx, G, F, Y, W]
field = [Qx, 6 * G - 2, F, Y, G * W, (-3 * Qx * W - 10 * Y) / Q]


def dx(f):
    return s.cancel(sum(f.diff(x) * v for x, v in zip(variables, field)))


def zero(f):
    value = s.cancel(f)
    if value != 0:
        raise ValueError(value)


def check():
    # Derive the linear adjoint and its axis jets from the scalar equations.
    b = 2 * G**2 * (1 - G) + Q * (G * Y - F**2) + Qx * G * F
    db, ddb = dx(b), dx(dx(b))
    zero(db - (2 * G * F + 2 * Qx * G * Y + Q * (G**2 * W - F * Y)))
    zero(G * ddb - F * db + Y * b)
    zero(dx(ddb) + W * b)

    g, P, D, sigma = s.symbols("g P D sigma")
    axis = {Q: 0, Qx: 1, G: g, F: P - 2 * g * (1 - g), Y: D - 2 * (1 - g) * (P - g)}
    rho = g * P + g * D + P * D
    u, v, w = g * P / rho, g * D / rho, P * D / rho
    jets = [
        u,
        2 * ((2 * g - 1) * u + v),
        w - 4 * (1 - g) * v + 2 * u * (P + (1 - g) * (1 - 4 * g)),
    ]
    for raw, normalized in zip([b, db, ddb], jets):
        zero(raw.subs(axis) - rho * normalized)
    zero(u + v + w - 1)
    for k in [u * v / g, u * w / P, v * w / D]:
        zero(k * rho**2 - g * P * D)

    def variation(f):
        return s.cancel(
            g * sigma * f.diff(g)
            + P * (1 - 2 * sigma) * f.diff(P)
            + D * (sigma - 1) * f.diff(D)
        )

    zero(variation(g * P * D))
    zero(variation(g**2 * P) - g**2 * P)
    mu = (1 - sigma) * u + (2 * sigma - 1) * v - sigma * w
    zero(variation(rho) - mu * rho)
    for z, rate in [(u, 1 - sigma), (v, 2 * sigma - 1), (w, -sigma)]:
        zero(variation(z) - (rate - mu) * z)

    # Factor the two coordinate changes without ever dividing by a small
    # radial variable in the resulting normalized formulas.
    eps, lam = s.symbols("eps lam")
    for other, large, rate, weights in [
        (P, D, 1 - 2 * sigma, [eps * lam * (1 - lam), lam * D, (1 - lam) * D]),
        (D, P, sigma - 1, [lam * P, eps * lam * (1 - lam), (1 - lam) * P]),
    ]:
        change = {g: eps * lam, other: eps * (1 - lam)}
        for z, value in zip([u, v, w], weights):
            zero((rho * z).subs(change) - eps * value)
        zero(rho.subs(change) - eps * (large + eps * lam * (1 - lam)))
        zero((g * P * D).subs(change) - eps**2 * lam * (1 - lam) * large)
        zero(variation(g + other).subs(change) - eps * (lam * sigma + (1 - lam) * rate))
        zero(variation(g / (g + other)).subs(change) - lam * (1 - lam) * (sigma - rate))

    # Bounds for the quadratic and the Volterra remainder at stable cuts.
    zero((1 - g) * (1 - 4 * g) + R(9, 16) - 4 * (g - R(5, 8)) ** 2)
    zero(2 * g * (1 - g) - R(1, 2) + 2 * (g - R(1, 2)) ** 2)
    for h, lower, upper in [(R(1, 4), R(1, 4), 2), (R(1, 8), R(7, 10), R(3, 2))]:
        lo, hi = 1 - 2 * h - h**2, 1 + 2 * h + R(15, 4) * h**2
        assert 0 < lo <= 1 - h <= 1 <= hi
        m = (R(10, 3) + 10 * h) * R(11, 2)
        theta = m * h**3 / 6
        assert 0 < theta < 1
        assert lo - hi * theta / (1 - theta) >= lower
        assert hi / (1 - theta) <= upper

    x, y = s.symbols("x y")
    c = s.integrate((x - y) * (1 - 10 * y / 3 - 5 * y**2), (y, 0, x))
    zero(c - x**2 * (R(1, 2) - 5 * x / 9 - 5 * x**2 / 12))
    assert (c / x**2).subs(x, R(1, 4)) >= R(1, 3)

    # Signs near the two vertices. The logarithmic comparison uses
    # exp(3/2)>4 by four positive Taylor terms and log(9/8)>1/9.
    assert R(11, 4) / 128**2 < R(1, 10) ** 3
    assert R(4, 81) * 128**2 / R(11, 4) > 3**5
    assert R(8, 5) / (3 + R(1, 9)) > R(51, 100)
    assert (3 - R(1, 9)) / (3 * (3 + R(1, 9))) / 2 > R(1, 7)
    assert sum(R(3, 2) ** i / s.factorial(i) for i in range(4)) > 4
    assert R(1, 7) > R(2, 15)
    assert R(1, 18) > R(1, 20)
    assert R(9, 16) * 2 == R(9, 8)

    assert R(1, 7) - R(2, 15) == R(1, 105)
    assert 2 * R(18, 35) - 1 == R(1, 35)
    assert R(1, 8) / (R(1, 4) ** 2 * R(9, 16)) < 4
    assert 4 * 128**2 > 3**4
    zero(
        (sigma + lam - 1) / (2 * sigma - 1)
        - R(1, 2)
        - (lam - R(1, 2)) / (2 * sigma - 1)
    )

    # Tail denominators at degree N+4, where W is retained through N.
    n = s.symbols("n")
    product = (n + 2) * (n + 3) * (n + 4)
    zero((n + 4) / product - 1 / ((n + 2) * (n + 3)))
    zero((n + 4) * (n + 3) / product - 1 / (n + 2))
    print("PASS adjoint, jets, normalizations, variations, cut bounds and tail factors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
