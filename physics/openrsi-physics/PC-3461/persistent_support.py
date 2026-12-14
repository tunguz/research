"""Algebra in PERSISTENT_SUPPORT.md. Requires SymPy and assertions."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check(value):
    assert sp.expand(value) == 0, value


def action_check():
    Q, R, u, y, G, L, J = sp.symbols("Q R u y G L J")
    a, r, U, p, h, s = sp.symbols("a r U p h s")  # corrected field
    A, B, V, P, H, S, t = sp.symbols("A B V P H S t")  # first field
    f, g, w, b, z, c = sp.symbols("f g w b z c")  # acceleration
    x, m = sp.symbols("x m")
    # Keep the three exponentials unexpanded until differentiation.
    q = Q + m * a + x * A
    k = R + m * r + x * B
    u1, y1 = u + m * p + x * P, y + m * s + x * S
    gs, ls, js = U / 2 + h, -U / 2 - 3 * h, -U / 2 + 3 * h
    gv, lv, jv = V / 2 + H, -V / 2 - 3 * H, t - V / 2 + 3 * H
    action = k * u1 - q * (u1**2 / 4 + 3 * y1**2) - 4
    for weight, v, star in [(6 * G, gv, gs), (L, lv, ls), (J, jv, js)]:
        action += weight * sp.exp(x * v + m * star)
    kinetic = a * (P**2 / 2 + 6 * S**2) + 2 * A * (p * P / 2 + 6 * s * S)
    check(
        sp.diff(action, x, x, m).subs({m: 0, x: 0})
        - (6 * G * gs * gv**2 + L * ls * lv**2 + J * js * jv**2 - kinetic)
    )

    def pairing(q, k, p1, s1, arg):
        a0, v0, h0 = arg
        return p1 * a0 + (k - q * p1 / 2) * v0 - 6 * q * s1 * h0

    boundary = pairing(
        q + x**2 * f / 2,
        k + x**2 * g / 2,
        u1 + x**2 * b / 2,
        y1 + x**2 * c / 2,
        (a, U, h),
    )
    rhs = sp.diff(boundary, x, x).subs({x: 0, m: 0})
    rhs -= sp.diff(pairing(q, k, u1, y1, (f, w, z)), m).subs({x: 0, m: 0})
    W = a * b - f * p + (g - (f * u + Q * b) / 2) * U
    W -= (r - (a * u + Q * p) / 2) * w
    W += 6 * (a * y + Q * s) * z - 6 * (f * y + Q * c) * h
    check(rhs - W + U * A * P + 12 * h * A * S)
    print("PASS cubic and polarized acceleration boundary terms")


def axis_check():
    G, L, J, B, a, u, h, t = sp.symbols("G L J B a u h t")
    D = 6 * G + L + J - 4
    y = -(6 * G - 3 * L + 3 * J) / 6
    R1 = 6 * G - 2
    U1 = 6 * G * (u / 2 + h) + L * (-u / 2 - 3 * h) + J * (t - u / 2 + 3 * h)
    W0 = -a * U1 - (B - a * R1 + a * D / 2) * u - 6 * a * y * h
    check(W0 + B * u + a * J * t)
    primitive = -a * (D / 2 - y) - 2 * (B - a * R1) / 3
    check(W0 - primitive * t + B * u + 2 * (a - B) * t / 3)
    print("PASS both Jacobi moments and translation correction")


def asymptotic_check():
    q, c, g, z, s = sp.symbols("q c g z s")
    scale = q * z
    dlog = -c / (4 * g * z**2)
    dx = q * c / (4 * g**2 * z)
    check(g * z * sp.diff(dx, z) - scale * dlog)
    C = 2 * scale**2 * dlog - 2 * g * scale * dx
    check(C + q**2 * c / g)
    check(C * s / q + q * c * s / g)
    print("PASS fixed-volume fast coefficient and normal factor")


if __name__ == "__main__":
    action_check()
    axis_check()
    asymptotic_check()
