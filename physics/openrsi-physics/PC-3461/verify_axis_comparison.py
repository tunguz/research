"""Verify the transport and algebra in AXIS_COMPARISON.md."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check():
    k, p, H, R, G, L, J = sp.symbols("k p H R G L J")
    V = 6 * G + L + J - 4
    energy = 4 * R * p - 2 * (p * p + p * H + H * H) / 3
    h = H + k * p
    a = (1 - k + k * k) / 3
    c = (1 - 2 * k) / 3
    hdot = 1 - L + J / 2 + k * V / 2 - R * h
    Vdot = 2 * G * (p - H) + L * H - J * (p + H)
    phi_u = 2 * (1 + k) * G - k * L + (k - 1) * J

    def zero(expr):
        assert sp.expand(expr) == 0, expr

    # Divide every weighted expression by exp(c*s).
    zero(
        c * phi_u
        - 2 * (1 + k) * G / 3
        - k * L
        - (k - 1) * J
        - (-4 * k * (1 + k) * G - 2 * k * (2 - k) * L + 2 * (1 - k * k) * J) / 3
    )
    B = V + 2 * h * h / 3
    zero(energy + 2 * h * h / 3 - 2 * p * (2 * R - c * h - a * p))
    Bdot = c * h * B + Vdot + 4 * h * hdot / 3
    zero(Bdot - p * phi_u + 2 * h * h * (2 * R - c * h) / 3)
    zero(
        3 * p * (Bdot - p * phi_u)
        + h * h * (energy + 2 * h * h / 3)
        + 2 * a * p * p * h * h
    )
    g, P, t = sp.symbols("log_G log_P t")
    s = P - g + k * (2 * g + P)
    for value, sign, x, exponent in [
        (0, 1, P - g, sp.Rational(1, 3)),
        (1, -1, -g - 2 * P, sp.Rational(1, 3)),
        (-1, 1, -3 * g, 1),
        (2, -1, -3 * (g + P), 1),
    ]:
        # For k=1 the formula for X is J/K before the constant rescaling.
        zero(sign * s.subs(k, value) - x)
        zero(c.subs(k, value) * sign - exponent)
    for func, opt_g, result, peak in [
        (
            G**3 * t**2 * (4 - t - 6 * G),
            (4 - t) / 8,
            t * t * (4 - t) ** 4 / 2048,
            sp.Rational(4, 3),
        ),
        (
            G**3 * t * (4 - t - 6 * G) ** 2,
            (4 - t) / 10,
            16 * t * (4 - t) ** 5 / 10**5,
            sp.Rational(2, 3),
        ),
    ]:
        zero(func.diff(G).subs(G, opt_g))
        zero(func.subs(G, opt_g) - result)
        zero(result.diff(t).subs(t, peak))
        zero(result.subs(t, peak) - sp.Rational(32, 729))


if __name__ == "__main__":
    check()
    print("PASS mixed derivatives, transport equation, directions and angular bounds.")
