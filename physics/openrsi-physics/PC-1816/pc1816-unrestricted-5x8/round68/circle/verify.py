"""Rational verification of the intervals and counting bounds in PROOF.md."""
from fractions import Fraction as F
from math import factorial

# Right endpoint in ten-thousandths, arc widths in hundredths of a degree.
# Zero omits a test. The two lists permit different robustness margins.
CASES = [
    (5, 8000, [
        (463, 0, 7201),
        (1570, 9050, 5441),
        (10000, 9900, 0),
    ]),
    (6, 22000, [
        (328, 0, 7501),
        (1207, 9075, 5960),
        (1484, 9682, 5564),
        (1597, 9875, 5407),
        (1650, 9957, 5334),
        (1676, 9996, 5298),
        (10000, 10015, 0),
    ]),
]


def atan_partial(n, k):
    return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(k+1))


# Machin's identity, with upper and lower alternating partial sums.
PI_HI = F(355, 113)
assert 16*atan_partial(5, 6) - 4*atan_partial(239, 1) < PI_HI


def cos_lower(degrees):
    assert 0 < degrees <= 80
    z = (degrees * PI_HI / 180)**2
    c = sum((-z)**i / factorial(2*i) for i in range(8))
    assert 0 < c < 1
    return c


def positive(poly, lo, hi):
    # The cleared differences are cubics or lower. Recover their Bernstein
    # coefficients on the whole interval by interpolation at 0,1/3,2/3,1.
    a, b, c, d = [poly(lo+(hi-lo)*i/3) for i in range(4)]
    u = 27*b - 8*a - d
    v = 27*c - a - 8*d
    assert min(a, 2*u-v, 2*v-u, d) > 0


def check(m, denom, rows):
    target = F((denom+1)**2, 2*(denom-1)**2)
    lo = F(0)
    for end, ia, ib in rows:
        hi, A, B = F(end, 10000), F(ia, 100), F(ib, 100)
        assert lo < hi <= 1
        if A:
            assert 90 <= A < 120
            c = cos_lower(A/2)

            def arc(g):
                u = 1-g
                return ((2*g*g+u*u-2*target)*(g+u*(1+c)**2)
                        + g*u*u*(1+2*c)**2)

            positive(arc, lo, hi)
            x = 120/(120-A)
        if B:
            assert 0 < B < 90
            c = cos_lower(B)
            positive(lambda g: 2*g*g+(1-g)**2*(1+c*c)-2*target, lo, hi)
            y = 90/(90-B)
        if not A:
            assert B and y > m
        elif not B:
            assert x > m
        else:
            z = y if B >= 60 else (180-3*(60-B)*m)/B
            assert x+z > F(7*m, 6)
        lo = hi
    assert lo == 1
    print(f"{m} inputs, relative radius 1/{denom}, {len(rows)} intervals OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    for case in CASES:
        check(*case)
