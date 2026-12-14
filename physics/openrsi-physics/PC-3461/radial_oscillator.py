"""Exact algebra checks for RADIAL_OSCILLATOR.md. Run using SymPy."""

import sympy as s

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def zero(expr):
    assert s.simplify(expr) == 0, expr


def check_initial_data():
    b, t, a, c, m = s.symbols("b t a c m")
    g = s.exp(c - b**2 * t / 3) / 3
    product = s.Rational(8, 9) * s.exp(-a)
    L = s.Rational(32, 27) * s.exp(-3 * c) / product
    J = product / L
    zero(g**3 * L**2 * J - s.Rational(32, 729) * s.exp(-(b**2) * t))
    zero(g**3 * L - s.Rational(4, 81) * s.exp(a - b**2 * t))
    bwarp = (1 - b) / 3
    Uref = 2 * bwarp**3 * (1 - bwarp)
    zero(s.diff(s.log(s.Rational(4, 81) / Uref), b).subs(b, 0) - s.Rational(5, 2))
    zero(s.diff(-s.log(1 - b), b).subs(b, 0) - 1)
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    upper = K.subs(m, (1 + b) / 3)
    zero(upper.subs(b, 0) - s.Rational(32, 729))
    zero(s.diff(upper, b).subs(b, 0))
    zero(-s.diff(s.log(upper), b, 2).subs(b, 0) / 2 - s.Rational(15, 4))
    print("PASS scaled ray equations and leading angular expansion")


def check_oscillator():
    # z=sqrt(D), x'=z, d_i = d^i D / dx^i.
    z, d1, d2, d3, k, t = s.symbols("z d1 d2 d3 k t")
    flow = {z: d1 / 2, d1: d2 * z, d2: d3 * z, d3: -k / z**2}

    def diff(f):
        return sum(s.diff(f, x) * v for x, v in flow.items())

    q = d2 / 2
    integral = d1 * d3 - d2**2 / 2 - 2 * k / z
    zero(diff(integral))
    zero(diff(diff(q)) - q**2 / 2 - integral / 4)
    zero(diff(diff(z)) - q * z)
    zero(diff(diff(q)) * z - diff(q) * diff(z) + k / 2)
    zero(
        (q**2 / 2 + integral / 4 - (q**2 - 4 * t / 15) / 2).subs(
            d1, (-8 * t / 15 + d2**2 / 2 + 2 * k / z) / d3
        )
    )
    B, j = s.symbols("B j")
    zero((k / (2 * j)).subs(k, 16 * B**2 * j / s.pi) - 8 * B**2 / s.pi)
    print("PASS oscillator, Jacobi equation and left derivative")


def check_comparison():
    t1, t2, q1, q2, z1, z2 = s.symbols("t1 t2 q1 q2 z1 z2")

    def f(q, t):
        return (q**2 - 4 * t / 15) / 2

    u = q2 - q1
    zero(
        z2 * (f(q2, t2) - f(q1, t1))
        - q2 * z2 * u
        + z2 * (u**2 / 2 + 2 * (t2 - t1) / 15)
    )
    zero(q2 * z2 * z1 - q1 * z1 * z2 - u * z1 * z2)
    h, v, dq, dz = s.symbols("h v dq dz")

    def linearize(expr):
        return s.diff(
            expr.subs({q2: q1 + h * dq, z2: z1 + h * dz, t2: t1 + h * v}), h
        ).subs(h, 0)

    zero(linearize(f(q2, t2)) - q1 * dq + 2 * v / 15)
    zero(linearize(q2 * z2) * z1 - q1 * z1 * dz - dq * z1**2)
    print("PASS strict comparison and variation identities")


def check_tilt_and_dilation():
    y, z = s.symbols("y z")
    zero(3 - (1 + 3 * z) * y / (1 + z * y) - (3 - y) / (1 + z * y))
    mu, nu, C = s.symbols("mu nu C")
    root = s.sqrt(1 + 2 * mu / 15)
    value = mu * root + C * nu**2
    radial = (2 * mu + 5) * s.diff(value, mu) + 3 * nu * s.diff(value, nu) / 2
    zero(radial - 3 * value - 5 / root)
    print("PASS affine tilt and anisotropic dilation orientation")


if __name__ == "__main__":
    check_initial_data()
    check_oscillator()
    check_comparison()
    check_tilt_and_dilation()
