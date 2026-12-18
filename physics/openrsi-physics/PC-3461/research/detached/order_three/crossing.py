"""Exact algebra for the travel-time refinement of the first crossing bound."""

import sympy as sp

Q = sp.Rational


def zero(expr):
    assert sp.cancel(expr) == 0


def constants():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")

    p, r, a, z, t, b = sp.symbols("p r a z t b", real=True)
    D = (16 + p) / 32
    zero(12 * D - 4 - (2 + 3 * p / 8))
    assert 12 * Q(3, 5) - 4 == Q(16, 5) < 4
    # V0 >= max(4,p). Then 2+3p/8 <= 7V0/8.
    assert Q(1, 2) + Q(3, 8) == Q(7, 8) < 1

    energy = r * (a + z) - a**2 + a * z - z**2
    zero(energy - (r**2 - 3 * (a - r) ** 2 / 4 - (z - (r + a) / 2) ** 2))
    zero(energy - (r * (a + z) - 3 * a**2 / 4 - (z - a / 2) ** 2))
    diff = (5 * b / 3) ** 2 - (4 * b**2 + 16) / 3
    zero(diff - (13 * (b**2 - 4) + 4) / 9)
    assert diff.subs(b, 2) > 0 and (Q(8, 3) * 2) ** 2 > Q(16, 3)

    u = sp.symbols("u", positive=True)
    loggap = sp.log(u) - 2 * (u - 1) / (u + 1)
    zero(loggap.subs(u, 1))
    zero(sp.diff(loggap, u) - (u - 1) ** 2 / (u * (u + 1) ** 2))
    zero(energy.subs(a, t - z) - (r * t - t**2 + 3 * z * t - 3 * z**2))
    zero(b**2 / 4 - t * (b - t) - (b / 2 - t) ** 2)

    theta, g, gamma, V, M = sp.symbols("theta g gamma V M", positive=True)
    rho = 3 * (theta - g) / (4 * (theta + g))
    zero(8 * rho / 3 - 2 * (theta - g) / (theta + g))
    zero(gamma / (b - gamma / b) - gamma * b / (b**2 - gamma))
    zero(1 - 1 / (1 + u / 2) - u / (2 + u))
    zero(sp.diff(u / (2 + u), u) - 2 / (2 + u) ** 2)

    N = 6 * gamma * (theta - g)
    E = (V - gamma) * (11 * theta + 5 * g)
    zero(2 * gamma * rho / ((V - gamma) * (2 + rho)) - N / E)
    zero(M / (1 + N / E) - M * E / (E + N))
    # N/E decreases with g,V and increases with gamma in the second case.
    zero(
        sp.diff(N / E, g)
        + 96 * gamma * theta / ((V - gamma) * (11 * theta + 5 * g) ** 2)
    )
    zero(sp.diff(N / E, V) + N / (E * (V - gamma)))
    zero(
        sp.diff(N / E, gamma)
        - 6 * V * (theta - g) / ((V - gamma) ** 2 * (11 * theta + 5 * g))
    )
    print("PASS crossing travel time, energy identities and interval monotonicity")

    k = Q(1, 128)
    h = Q(1, 16)
    assert k / 2 == h**2 and h == 8 * k
    B = max(Q(3, 5), D.subs(p, 4))
    ell = h / B**2
    bound = min(B, max(Q(3, 5) - ell / 5, D.subs(p, 4) - ell / 8))
    assert (B, ell, bound) == (Q(5, 8), Q(4, 25), Q(121, 200))
    trial = Q(57, 100)
    lower = 8 * trial - 4 + ell
    assert trial > Q(1, 2) > Q(1, 5) and 0 < 4 * lower < 4
    value = (M * E / (E + N)).subs(
        {g: Q(1, 5), theta: trial, V: 4, gamma: lower, M: bound}
    )
    assert value == Q(3606647, 6361000) < trial < bound
    print("PASS conditional sample bound from 121/200 to 57/100")


if __name__ == "__main__":
    constants()
