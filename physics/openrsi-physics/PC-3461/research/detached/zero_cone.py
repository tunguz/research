"""Exact matrix inequalities for zero_cone.md, using rational arithmetic."""

from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# The matrix below represents 100 times the quadratic form in the proof.
C = (
    (-1110, -453, -494, -695, 632),
    (-453, -1110, -251, -1110, 605),
    (-494, -251, 318, -1110, 199),
    (-695, -1110, -1110, -1110, -1110),
    (632, 605, 199, -1110, 673),
)
B0, A0, U0, G0 = map(F, ("2.25", ".24", ".18", ".60"))
V0 = 3 * U0
HULL = ((B0, G0), (B0, (B0**2 + 4) / 12), (F("2.82"), 1), (4, 1), (4, G0))


def transpose(m):
    return tuple(zip(*m))


def mul(m, n):
    return tuple(tuple(sum(a*b for a, b in zip(row, col)) for col in transpose(n))
                 for row in m)


def positive(m):
    """Symmetric elimination in the given order. All pivots must be positive."""
    assert m == transpose(m)
    assert all(isinstance(e, (int, F)) for row in m for e in row)
    m = [list(map(F, row)) for row in m]
    for k, row in enumerate(m):
        assert row[k] > 0, (k, row[k])
        for i in range(k+1, len(m)):
            for j in range(k+1, len(m)):
                m[i][j] -= m[i][k] * row[j] / row[k]


def check_flow():
    count = 0
    for (b, g), a, u, v in product(HULL, (0, A0), (0, U0), (0, V0)):
        b, g, a, u, v = map(F, (b, g, a, u, v))
        jac = ((0, 1, 0, 0, 0),
               (0, -b/2, -a/2, 1, 0),
               (-6, 0, b, 0, 0),
               (v, 0, -u, -b, g),
               (0, 0, 3*v/2, -10, 3*b/2))
        t = mul(C, jac)
        positive(tuple(tuple(t[i][j] + t[j][i] - F(3, 5)*b*C[i][j]
                             for j in range(5)) for i in range(5)))
        count += 1
    assert count == 40
    print("PASS  40 strict flow inequalities")


def check_terminal():
    count = 0
    assert C[4][4] > 0
    for k, sign, i in product((F(3, 4), 1), (-1, 1), range(3)):
        last = [0, 0, k]
        last[i] += sign * 3*U0 * (1, F(1, 2), F(4, 5))[i]
        lift = ((1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1), tuple(last))
        gram = mul(transpose(lift), mul(C, lift))
        positive(tuple(tuple(-v for v in row) for row in gram))
        count += 1
    assert count == 12
    print("PASS  12 strict right-cap inequalities")


def check_flow_bounds():
    assert B0**2 > 5 and B0 < F("2.82") and F("2.82")**2 < 8
    assert 12*B0/(B0**2+4) < 3
    assert U0 < B0*A0/2
    assert 4*A0 < 2 and 16*U0 < 3
    print("PASS  barriers and endpoint cut bounds")


if __name__ == "__main__":
    check_flow_bounds()
    check_flow()
    check_terminal()
