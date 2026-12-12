"""Check trace-one spectral neighbourhoods by exact cubic inequalities."""
from fractions import Fraction as F
from math import prod

BASE = (5, 6, 10)
TOTAL = sum(BASE)
DET = prod(BASE)


def extreme(i, sign, radius):
    """Cube of the extremal determinant-normalized eigenvalue.

    Moving weight into coordinate i strictly increases its normalized
    value. Once it reaches its bound, transfer the mass from or to the
    smaller of the other coordinates to extremize their product.
    """
    d = TOTAL*radius
    if not (0 < 2*d < min(b-a for a, b in zip(BASE, BASE[1:]))):
        raise ArithmeticError("ordering not guaranteed")
    x = list(BASE)
    j = min(k for k in range(3) if k != i)
    x[i] += sign*d
    x[j] -= sign*d
    return DET*x[i]**3/prod(x)


def check(denominator, eps):
    for i, center in enumerate(BASE):
        for sign in (-1, 1):
            bound = (center + sign*eps)**3
            value = extreme(i, sign, F(1, denominator))
            if sign*(value-bound) > 0:
                raise ArithmeticError(("spectral inclusion failed", i, sign, denominator))
    # An exact boundary point for the next larger reciprocal radius
    # already leaves the normalized box. This says nothing about a game.
    if extreme(2, 1, F(1, denominator-1)) <= (BASE[2]+eps)**3:
        raise ArithmeticError("expected outside point missing")
    print(f"PASS all six trace-one extrema at radius 1/{denominator}, "
          f"inside determinant-{DET} radius {eps}")


if __name__ == "__main__":
    check(1402, F(1, 50))
    check(562, F(1, 20))
