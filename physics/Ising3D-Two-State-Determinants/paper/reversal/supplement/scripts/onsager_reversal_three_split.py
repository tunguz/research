"""Rank-defect branches in the repeated root chart at three."""

import sympy as sp
from flint import fmpz_mpoly_ctx

from scripts.onsager_reversal import row_trace
from scripts.pressure import target


def check_split():
    v = sp.symbols("v1:4")
    k, y, t, h, f = sp.symbols("k Y T h f")
    S, N = sum(v), sum(1 / x for x in v)
    S2 = sum(v[j] * v[j - 1] for j in range(3))
    N2 = sum(1 / (v[j] * v[j - 1]) for j in range(3))
    E = k * (k - 1) / 2
    H = [h + k * y * x + (k - 1) * y * t / x for x in v]
    for branch in (0, 1):
        F = [f + 3 * y * (k * x if branch == 0 else (k - 1) * t / x) / 2 for x in v]
        R = sp.prod(F)
        for j in range(3):
            R += (H[j] - F[j]) * F[j - 1] * F[j - 2]
            R -= E * y**2 * t * (v[j] - v[j - 1]) ** 2 * F[j - 2] / (v[j] * v[j - 1])
        if branch == 0:
            split = (f**2 + k * y * f * S + 3 * k**2 * y**2 * S2 / 4) * (
                3 * h - 2 * f + (k - 1) * y * t * N
            )
        else:
            split = (3 * h - 2 * f + k * y * S) * (
                f**2 + (k - 1) * y * t * f * N + 3 * (k - 1) ** 2 * y**2 * t**2 * N2 / 4
            )
        assert sp.expand(R - split) == 0


def verify():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check_split()
    ring = fmpz_mpoly_ctx.get(("k", "r", "l"))
    K, R, L = ring.gens()
    k = K + 1
    rows = row_trace(14)
    x, u, v = sp.symbols("K R L")
    expected = {
        2: -(x**2) + u * v + v**2,
        3: v**3,
        4: -(x**4) - u**4 - u**3 * v,
        5: -(x**4) * (u + v) + x**2 * (u**3 + v**3) + (u + v) * (u**4 - v**4),
        7: x**6 * (u + v) - x**4 * (u**3 + v**3),
    }
    for j in (0, 1):
        # Evaluate the trace polynomials with all blocks multiplied by 2.
        twice_B = 3 * k - 1 if j else 2 - 3 * k
        p = K * (1 - k * R)
        twice_q = K * (3 * j - 2 + k * R)
        D = R * (1 + p)
        args = (
            2 * (1 + R),
            R * twice_B,
            R - 1,
            4 * D,
            2 * R**2 * k * K,
            2 * R * (R * twice_B + twice_q),
            2 * (R**2 - 1 + 2 * R - 2 * D),
            2 * R * (L + R * twice_B),
        )
        for n, expr in expected.items():
            value = rows[2 * n].compose(*args)
            f = value // (2 * R**n)
            assert (2 * R**n) * f == value
            assert all(sum(m) >= n for m in f.to_dict())
            homogeneous = sum(
                int(c) * x**a * u**b * v**d
                for (a, b, d), c in f.to_dict().items()
                if a + b + d == n
            )
            assert sp.Poly(homogeneous - expr, x, u, v, modulus=3).is_zero
    z = target()
    assert [z[n - 2] % 3 for n in expected] == [1, 2, 2, 0, 2]
    for y in (0, 1):
        eqs = [
            expr - z[n - 2] * y ** (n - 2) * expected[2] for n, expr in expected.items() if n > 2
        ]
        gb = sp.groebner(eqs, x, u, v, modulus=3, order="grevlex")
        assert all(gb.reduce(t**8)[1] == 0 for t in (x, u, v))
    print("Both split branches excluded over three through order 14")


if __name__ == "__main__":
    verify()
