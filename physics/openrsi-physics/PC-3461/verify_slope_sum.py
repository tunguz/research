"""Check SLOPE_SUM.md, GAP_OSCILLATIONS.md and CIRCLE_BOUND.md with SymPy."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def zero(value):
    assert sp.cancel(value) == 0, value


def check_affine():
    m, s, z = sp.symbols("m s z", positive=True)
    s0 = 3 * m - 1
    M = (2 - s) / 6
    K = 8 * m**3 * (1 - 2 * m) * (1 - m) ** 2
    P = 8 * M * (M**2 - s * s * z / 4) * (1 - 2 * M) * ((1 - M) ** 2 - s * s * z / 4)
    zero(P.subs(z, 1) - K.subs(m, (1 + s) / 3))
    zero(P.diff(s).subs({z: 1, s: s0}) - K.diff(m) / 3)
    zero(P.diff(z) + 2 * s**2 * M * (1 - 2 * M) * (M**2 + (1 - M) ** 2 - s**2 * z / 2))
    zero(
        -4 * P.diff(z).subs({z: 1, s: s0}) / K
        - s0**2 * (3 - 4 * m) / (2 * m * (1 - m) * (1 - 2 * m))
    )
    Ud = 2 * sp.log((1 - 2 * m) * (1 - m))
    zero(Ud.diff(m) * K / K.diff(m) - sp.Rational(2, 3) * (1 + 1 / s0))
    # The derivative of pi * gamma / omega is negative in
    # log K coordinates, since K decreases with m on (1/3, 1/2).
    k2 = (25 - 35 * m) / (4 * s0)
    zero(k2.diff(m) + 10 / s0**2)
    zero(K.diff(m) + 8 * m**2 * (m - 1) * (3 * m - 1) * (4 * m - 3))
    # Verify the affine double-end coordinates, including the stationary cut.
    x, c, g = sp.symbols("x c g")
    Q = x + (3 * g - 1) * x**2 + c * x**3
    double = {x: 1 / s0, g: 1 - 2 * m, c: s0**2}
    zero(Q.subs(double))
    zero(Q.diff(x).subs(double))
    zero(Q.diff(x, 2).subs(double) - 2 * s0)
    zero(Q.diff(c).subs(double) - 1 / s0**3)
    zero((g + c * x).subs(double) - m)


def check_weighted_flux():
    X, Y, b = sp.symbols("EL ER b")
    h = Y / (X + Y)
    left = X * (Y + b * (X + Y))
    right = Y * (X - b * (X + Y))
    zero(h * left + (1 - h) * right - X * Y)
    k, kt, r, N = sp.symbols("k kt r N", positive=True)
    d = sp.pi / k
    dt = d.diff(k) * kt
    eta = r / (N * d)
    # At fixed r the normalized difference phase changes by -r*kt/N.
    zero(-dt - b * r * kt / (N * k) + dt * (1 - eta * b))
    # Check the reciprocal inversion sign.
    s0, v, t = sp.symbols("s0 v t")
    s = 1 / (1 / s0 + sp.Rational(3, 2) * v * t)
    zero(sp.diff(s0 - s, t).subs(t, 0) - sp.Rational(3, 2) * s0**2 * v)


def check_periodic_factor():
    rho, sn, cs, D = sp.symbols("rho sn cs D")
    b = rho * sn
    # The two contributions to dXi/dx with x=2t, each divided by k.
    pos = D / (2 * (1 - b))
    neg = D / (2 * (1 + b))
    ux = D / (1 - b**2)
    zero(pos + neg - ux)
    zero((pos - neg) / ux - b)
    logF = b - rho * cs / ((1 - b) * ux)
    zero(logF - rho * sn * (D - cs / sn - rho * cs) / D)
    # A multiple transition root has exp(v)=(y-F)/a and y=F-F'.
    F, F1, a, y = sp.symbols("F F1 a y")
    zero(F1 + a * (y - F) / a - (y - (F - F1)))


def check_discriminant_orders():
    # CIRCLE_BOUND.md. Extract the y-leading coefficient and then its u-order.
    u, h, y = sp.symbols("u h y")
    e, f = sp.symbols("e f", integer=True)
    zero(2 * e * f - (e - 1) * f - (f - 1) * e - e - f)

    def orders(phi):
        disc = sp.Poly(sp.discriminant(phi - y, h), y, u)
        return min(disc.monoms())

    assert orders(h**2 - u) == (0, 1)
    assert orders(h**2 + u**2) == (0, 2)
    assert orders((h**2 - u) ** 2) == (2, 2)
    assert orders((h - u) ** 2 * (h + u) ** 3) == (3, 5)
    p, q = h**2 - u, h - u
    result = sp.discriminant(p, h) ** 2 * sp.resultant(p, q, h) ** 3
    assert orders(p**2 * q) == (2, min(sp.Poly(result, u).monoms())[0]) == (2, 5)


if __name__ == "__main__":
    check_affine()
    check_weighted_flux()
    check_periodic_factor()
    check_discriminant_orders()
    print(
        "PASS affine limit, weighted flux, fixed-r phase correction, periodic factor and local discriminants."
    )
