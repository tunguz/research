"""Exact exclusion of order-five competitors in the outer chart annulus.

See FIVE_GLOBAL.md and FIVE_ENLARGED.md for the enlarged analytic chart.
"""

from fractions import Fraction as Q

from five_path import b, curvature, rho
from five_enlarged import R, RHO, K
from odd_extend_jets import upper_sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def exclude(rows):
    assert rho == Q(".012")
    assert len(rows) == 31
    assert b == Q(5, 104)
    outer = RHO
    assert outer == Q(".037") and R == Q(".045") and K == 120
    x, y = upper_sqrt(3), upper_sqrt(17)
    assert rows[0][1] == rows[1][1] == 0 and 0 < rows[0][0] * y < Q(".158")
    assert 17 * rows[1][0] < -Q("16.2") and 3 * rows[1][2] < -Q("4.4")
    assert max(-34 * rows[1][0], -6 * rows[1][2]) + Q(".733") < 35
    terms = [
        sum(abs(c) * x**i * y ** (k - i) for i, c in enumerate(row))
        for k, row in enumerate(rows, start=1)
    ]
    # Apply Schwarz's lemma to the remainder after degree 31 on each line.
    tail = K * R**2 + sum(t * R**k for k, t in enumerate(terms, start=1))
    assert tail < Q(".3")
    errors = sum(t * outer**k for k, t in enumerate(terms[2:], start=3))
    assert errors < Q(".00006")
    gain = Q(".158") ** 2 / (4 * Q("11.8"))
    for r in (rho, outer):
        # The bound is concave in r^2, so its minimum is at an endpoint.
        assert Q("4.4") * r**2 - gain - errors - tail * (r / R) ** 32 > Q(".00001")
    print("PASS order 5 angular exclusion on .012 <= radius <= .037")
    print("PASS log(K/K5) < -1e-5 b^2 throughout this annulus")


if __name__ == "__main__":
    exclude(curvature())
