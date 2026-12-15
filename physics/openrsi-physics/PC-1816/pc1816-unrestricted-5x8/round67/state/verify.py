"""Rational upper bounds for the maximum over words and for the marginal purity."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")

# m, purity ceiling / 10^4, first tilt, last tilt, lower/upper eigenvalue
# and Schmidt amplitude ratio comparisons (last three in units of 10^-4).
ROWS = (
    (5, 4551, 7, 17, 484, 6183, 3156),
    (6, 4731, 13, 30, 280, 6386, 2388),
    (7, 4822, 22, 48, 183, 6484, 1922),
    (8, 4874, 32, 69, 128, 6539, 1608),
)


def initial(m):
    return (m-1)**2 + 1 - Q(m*m, 3)


def mean(m, g, s):
    return m*(1-g) + m*(m+2*s)*(g-Q(1, 3))


def charge(g, s, t):
    return ((s+1)**2 - 2*t*s)*(g-Q(1, 3)) + t*t/6 - 4*t/3


def step(bound, g, old, s, t):
    d = s-old
    assert s > old >= 0 and t > 1+d
    # F(s) <= F(old) + 2d b, and 2(t-1)b <= F(s) + charge.
    return bound + d*(bound + charge(g, s, t))/(t-1-d)


def choices(m, g, start, stop):
    """Find rational tangent parameters. No precision assumption is required."""
    prev, f = Q(0), initial(m)
    for i in range(81):
        s = start + Q(i*(stop-start), 80)
        t0 = 1+s-prev
        disc = 6*(f+charge(g, s, t0))
        v = isqrt(10**8*disc.numerator//disc.denominator)
        t = t0+Q(v, 10**4)
        yield s, t
        f = step(f, g, prev, s, t)
        prev = s


def replay(m, g, start, stop):
    # Track the affine expressions by evaluation at g and g+1.
    zero, one = initial(m), initial(m)
    prev = Q(0)
    for s, t in choices(m, g, start, stop):
        zero = step(zero, g, prev, s, t)
        one = step(one, g+1, prev, s, t)
        prev = s
    gap = zero-mean(m, g, prev)
    slope = one-mean(m, g+1, prev)-gap
    assert prev == stop and slope < 0 and gap < 0
    # The final gap is nonnegative at the actual purity.
    return g-gap/slope


def dual(m, parameters):
    """Eliminate the maximizing-word variables backwards, without step()."""
    # Start with the last maximum minus the independent average.
    end = parameters[-1][0]
    constant = -Q(2*m, 3)
    slope = -m*(m-1+2*end)  # coefficient of a = g - 1/3
    coeff = Q(1)
    for j in reversed(range(len(parameters))):
        s, t = parameters[j]
        old = parameters[j-1][0] if j else Q(0)
        # Combine F(s) with multiples of the two nonnegative slacks
        # ||X+(s+1)D||² + t²/6 - 2t*(2/3 + s*a + b),
        # F(old) - ||X||² - 2*old*b.
        z = coeff*(s-old)/(t-1-s+old)
        w = coeff+z
        assert min(z, w) > 0
        assert coeff + z - w == 0
        assert coeff*s + z*(s+1-t) - w*old == 0
        constant += z*(t*t/6 - Q(4,3)*t)
        slope += z*((s+1)**2 - 2*s*t)
        coeff = w
    constant += coeff*((m-1)**2+1-Q(m*m, 3))
    assert slope < 0
    return Q(1, 3)-constant/slope


def eigen_test(g, low, high, ratio):
    assert 0 < low < Q(1, 3) < high < 1
    for x in (low, high):
        assert x*x+(1-x)**2/2 > g
    r = ratio**2
    assert 0 < r < 1 and (1+r*r) > 2*g*(1+r+r*r)


def main():
    for m, cap, start, stop, low, high, ratio in ROWS:
        g = Q(cap, 10000)
        cut = replay(m, g, start, stop)
        assert dual(m, list(choices(m, g, start, stop))) == cut
        assert Q(1, 3) < cut < g < Q(1, 2)
        eigen_test(g, Q(low, 10000), Q(high, 10000), Q(ratio, 10000))
        assert Q(ratio, 10000) > Q(2, 4*m-1)
        assert Q(low, 10000) > Q(2, 16*m*m-16*m+7)
        print(f"PASS m={m}, 81 comparisons, purity < {g}, "
              f"eigenvalues in ({low},{high})/10000, amplitude ratio > {ratio}/10000")


if __name__ == "__main__":
    main()
