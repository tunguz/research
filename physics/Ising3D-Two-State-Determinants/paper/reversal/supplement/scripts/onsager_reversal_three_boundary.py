"""Finite ghost equations on the second repeated-eigenvalue boundary at three."""

from fractions import Fraction
from math import comb, lcm

from flint import fmpz_mpoly_ctx

from scripts.pressure import PRESSURE

ring = fmpz_mpoly_ctx.get(("R", "D", "C"))
R, D, C = ring.gens()
zero = ring.constant(0)


def ghost(m, stop):
    """Compute x*d log N(P_m)/dx on integer lifts via powers of the logarithm.

    z_j denotes the unscaled phase sum. The monomial x^(1/2)*z_j
    also carries sqrt(R), which we restore after taking the phase average.
    """
    aux = fmpz_mpoly_ctx.get(("R", "D", "C", "a", "b", "c"))
    r, d, c, *w = aux.gens()
    f = [1 + r + d + c - q for q in w[:m]]

    def product(items):
        p = aux.constant(1)
        for expr in items:
            p *= expr
        return p

    p = product(f) - c * sum(product(f[:j] + f[j + 1 :]) for j in range(m))
    s = lcm(*range(1, 2 * stop + 1))
    logs = [zero] * (stop + 1)
    power = aux.constant(-1)
    for k in range(1, 2 * stop + 1):
        power = aux.from_dict(
            {
                u: v
                for u, v in (power * (1 - p)).to_dict().items()
                if sum(u) + sum(u[:3]) <= 2 * stop
            }
        )
        for u, v in power.to_dict().items():
            if any(j % 2 for j in u[3:]):
                continue
            n = sum(u[:3]) + sum(u[3:]) // 2
            term = n * (s // k) * v
            for j in u[3:]:
                term *= comb(j, j // 2)
            logs[n] += ring.from_dict({(n - u[1] - u[2], u[1], u[2]): term})
    assert all(t // s * s == t for t in logs)
    return [t // s for t in logs]


def verify():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    a, b, h = (ghost(m, 6) for m in (3, 2, 1))
    expected = [
        0,
        0,
        D * C + C**2,
        C**3,
        -R * D * C**2 + R * C**3 - D**3 * C + D * C**3,
        R * D**4,
        -(C**3) * (R**3 + D**3 + C**3),
    ]
    for n in range(1, 7):
        f = (
            a[n]
            + 6 * (b[n].compose(R, zero, C + D) - b[n])
            + 12 * (h[n].compose(R, -D, C) + h[n] - 2 * h[n].compose(R, zero, C))
        )
        assert f // 3 * 3 == f
        if n == 5:
            f = f.compose(R, D, zero)
        assert all(v % 3 == 0 for v in (f // 3 - expected[n]).to_dict().values())
        assert Fraction(n * PRESSURE[n], 3) % 3 == [0, 0, 2, 1, 1, 0, 1][n]
    print("Verified the second boundary ghost equations over three")


if __name__ == "__main__":
    verify()
