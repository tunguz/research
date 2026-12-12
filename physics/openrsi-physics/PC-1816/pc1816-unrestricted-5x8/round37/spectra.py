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


def verify_bands():
    from chart import EPS, E1, R0, R1, T0, T1
    from low import verify as low
    from main import verify as middle
    from strong.supports import require

    require(EPS == F(1, 20) and DET == 300 and TOTAL == 21, "spectral units")
    lower = min(T0/5, R0/4)
    upper = max(T1/5, R1/4)
    for start, end, module in ((0, F(1,4), low), (F(1,4), F(3,5), middle)):
        t, T, s = module.BAND
        require(0 <= t <= lower*start and upper*end <= T < R0/2,
                "gap enclosure or monotonicity")
        require(end/4 <= s, "top weight")
        h, g, d = (F(j, 1000) for j in module.DOMAIN)
        require(T*(T1-T) <= min(h,g)**2 and E1+T <= 2*d, "outer domain")
        print(f"PASS k in [{start}, {end}], t in [{t}, {T}], s <= {s}, domain {module.DOMAIN}")


if __name__ == "__main__":
    check(562, F(1,20))
    verify_bands()
