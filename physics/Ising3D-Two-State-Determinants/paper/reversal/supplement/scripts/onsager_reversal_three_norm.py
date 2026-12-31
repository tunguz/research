"""Check all seven exceptional reductions at three via the multiplicative constant term.

Use pressure only through order 24. The auxiliary determinants require order 72.
"""

from fractions import Fraction
from math import comb

from flint import fmpz_mpoly_ctx

from scripts.pressure import PRESSURE
from scripts.onsager_reversal_geometric_three import EXCEPTIONAL as GEOMETRIC


EXCEPTIONAL = (
    (0, 0, 1, 0, 0, 0, 1, 0),
    (0, 0, 1, 0, 0, 0, 2, 0),
    (2, 0, 1, 1, 1, 1, 1, 1),
    (0, 1, 1, 0, 0, 0, 2, 1),
    (0, 2, 1, 0, 2, 2, 2, 0),
    (2, 2, 1, 2, 2, 0, 0, 0),
    (1, 2, 1, 0, 2, 1, 1, 0),
)


def lift(point):
    # Tensor identity evaluated in the integers at arbitrary lifts.
    a, b, r, d, e, g, h, i = point
    c = 2 * r
    f = 2 * r * r
    alpha = a - c
    beta = d + f - a * c + h
    rho = a - b
    delta = d + e - a * b + g
    theta = g - i
    xi = beta + d - f - alpha * b + theta
    ring = fmpz_mpoly_ctx.get(("x", "y", "z", "X"))
    x, y, z, X = ring.gens()
    D = 1 + (2 * beta - alpha**2) * X + beta**2 * X**2

    def H(Z):
        return (
            1
            + (a * a - 2 * d) * X
            + beta * (2 * d + 2 * f - beta + 8 * e) * X**2
            - (a + (beta * c + alpha * (d + f + 4 * e)) * X) * Z
            + (d + 2 * e) * Z**2
        )

    def F(Z):
        return (
            1
            + (a * a - 2 * d - 2 * theta) * X
            + beta * (4 * delta - 2 * xi + beta) * X**2
            - (rho + (beta * rho + alpha * (2 * delta - xi)) * X) * Z
            + delta * Z**2
        )

    return F(x) * F(y) * F(z) + sum(
        (H(u) - F(u)) * F(v) * F(w) - e * D * (u - v) ** 2 * F(w)
        for u, v, w in ((x, y, z), (y, z, x), (z, x, y))
    )


def exponentiate(ghosts, limit):
    # ghosts[n] = n[t^n]log(series)
    values = [1]
    for n in range(1, limit + 1):
        value, remainder = divmod(sum(v * values[n - j] for j, v in ghosts.items() if j <= n), n)
        if remainder:
            raise ArithmeticError(("failed division", n))
        values.append(value)
    return {j: v % 3 for j, v in enumerate(values) if j > 0 and v % 3}


def residues(point, limit=72):
    # Put Z_j=t S_j, X=t^2 in the tensor lift. Keep the S_j as indeterminates.
    ring = fmpz_mpoly_ctx.get(("x", "y", "z"))
    rows = {m: {} for m in range(13)}
    for (a, b, c, d), v in lift(point).to_dict().items():
        rows[int(a + b + c + 2 * d)][int(a), int(b), int(c)] = int(v) % 3
    if rows.pop(0) != {(0, 0, 0): 1}:
        raise ArithmeticError("bad constant coefficient")
    P = {m: ring.from_dict(p) for m, p in rows.items()}
    # G=tP'/P. Its spatial constant term gives the norm ghosts.
    G = {}
    ghosts = {}
    for m in range(1, limit + 1):
        G[m] = m * P.get(m, ring.constant(0)) - sum(p * G[m - j] for j, p in P.items() if j < m)
        if m > 12:
            del G[m - 12]
        if m % 2:
            continue
        ct = sum(
            int(v) * comb(x, x // 2) * comb(y, y // 2) * comb(z, z // 2)
            for (x, y, z), v in G[m].to_dict().items()
            if x % 2 == y % 2 == z % 2 == 0
        )
        ghosts[m] = ct
    return exponentiate(ghosts, limit)


def verify():
    expected = {
        (a, b, 1, (h * h - e * e - e - 1) % 3, e, g, h, (b * b + e) % 3)
        for a, b, e, g, h in GEOMETRIC
    }
    if set(EXCEPTIONAL) != expected:
        raise ArithmeticError("exceptional charts disagree")
    target = {}
    for n in range(4, 25, 2):
        h = Fraction(n * PRESSURE[n // 2])
        if h.denominator != 1:
            raise ArithmeticError("nonintegral target ghost")
        target[n] = h.numerator
    if exponentiate(target, 24) != {6: 1, 12: 1, 24: 2}:
        raise ArithmeticError("unexpected target")
    arrays = [residues(p) for p in EXCEPTIONAL]
    checks = [tuple(row.get(k, 0) for k in (18, 36, 54, 72)) for row in arrays]
    if any(any(k % 18 != 0 for k in row) for row in arrays):
        raise ArithmeticError("unexpected support")
    if checks != [(2, 2, 1, 1)] * 3 + [(1, 0, 2, 2), (0, 0, 1, 2), (0, 2, 0, 0), (1, 0, 0, 2)]:
        raise ArithmeticError(checks)
    return checks


if __name__ == "__main__":
    print(verify())
