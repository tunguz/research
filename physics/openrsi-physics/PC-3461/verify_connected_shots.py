"""Symbolic identities used in CONNECTED_SHOTS.md. Run without -O."""

from sympy import Rational, diff, factor, sqrt, symbols

if not __debug__:
    raise RuntimeError("Do not disable assertions")


def check_identities():
    x, r, d = symbols("x R d", real=True)
    q, g, ell = symbols("Q G L", positive=True)
    jets = {
        x: 1,
        q: r,
        r: 6 * g - 2,
        d: 1 - ell,
        g: g * ((r - x) / 3 - d) / q,
        ell: 2 * d * ell / q,
    }

    def derivative(f):
        return sum(diff(f, v) * slope for v, slope in jets.items())

    y = 1 / sqrt(ell)
    e = g * sqrt(ell)
    z = q * (ell - 1) + r * d + d**2
    energy = 6 * q * g - 3 * q - (r - x) * (2 * r + x) / 3 + z
    assert factor(derivative(z) - 6 * g * d) == 0
    assert factor(q**2 * derivative(derivative(y)) / y - z) == 0
    assert factor(3 * q**2 * derivative(derivative(e)) / e + z - energy) == 0
    axis_x = x / sqrt(2 * q)
    axis_r = r / (2 * sqrt(2 * q))
    assert factor(sqrt(q / 2) * derivative(axis_x) + axis_r * axis_x - Rational(1, 2)) == 0
    early_time = 2 * 140 * Rational(1, 4) + 2 * 5
    assert (early_time / 2) ** 2 * 5 < 90**2
    # Chord integral in coordinate u on a unit segment.
    u, m, M = symbols("u m M", positive=True)
    chord = (1 - u) * m + u * M
    primitive = u / (m * chord)
    assert factor(diff(primitive, u) - 1 / chord**2) == 0
    assert primitive.subs(u, 0) == 0 and primitive.subs(u, 1) == 1 / (m * M)


if __name__ == "__main__":
    check_identities()
    print("PASS relative flux, second derivatives, crossing time and chord integral.")
