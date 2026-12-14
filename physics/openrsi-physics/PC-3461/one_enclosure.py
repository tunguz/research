"""Rational enclosure of the unique upper-disk peak at order one."""

from fractions import Fraction
from flint import fmpq, fmpq_poly
from one_disk import line, b, seed, R, rho

if not __debug__:
    raise RuntimeError("Enable assertions.")


def q(x):
    return fmpq(x.numerator, x.denominator)


def excess(degree):
    """Strict bounds on C1/K1 - 1, by evaluation on the symmetry axis."""
    if degree < 2:
        raise ValueError("Use degree at least two.")
    series = line(0, degree)[0]
    poly = fmpq_poly([series[i] for i in range(degree + 1)])
    assert poly[0] == 0 and poly[1] > 0 and poly[2] < 0
    first = poly.derivative()
    left, right = fmpq(0), 3 * q(rho)
    for _ in range(30 + 5 * degree):
        t = (left + right) / 2
        if first(t) > 0:
            left = t
        else:
            right = t
    y = (left + right) / 2
    r = 3 * q(R)
    a = y / r
    assert 0 < a < 1
    valerr = 10**6 * a ** (degree + 1) / (1 - a)
    deriverr = 10**6 * a**degree * (degree + 1 - degree * a) / (r * (1 - a) ** 2)
    correction = fmpq(9, 14) * (abs(first(y)) + deriverr) ** 2
    val = poly(y)
    return b * b * (val - valerr), b * b * (val + valerr + correction)


def log_gain(degree):
    lo, hi = excess(degree)
    # The independent shooting bracket applies even at low degrees.
    lo = max(lo, q(Fraction(".03849163513575257036639")) / seed - 1)
    hi = min(hi, q(Fraction(".03849163513575257036641")) / seed - 1)
    assert 0 < lo < hi < fmpq(1, 1000)

    def alternating(t, n):
        # Re-enclose with a small binary denominator before exponentiation.
        p = 2 ** (40 + 5 * degree)
        u = fmpq(int(t * p) + (n % 2), p)
        assert 0 < u < 1
        v = sum((-1) ** (i + 1) * u**i / i for i in range(1, n + 1))
        return fmpq(int(v * p) + n % 2, p)

    return alternating(lo, 2 * degree), alternating(hi, 2 * degree - 1)


if __name__ == "__main__":
    from flint import arb, ctx

    ctx.prec = 220
    for degree in (36, 50, 64):
        lo, hi = excess(degree)
        peak = arb(seed) * (1 + arb(lo).union(arb(hi)))
        print(degree, peak.str(55), flush=True)
    lo, hi = log_gain(64)
    gain = arb(lo).union(arb(hi))
    print("Log gain", gain.str(45))
    print("Scaled", (gain * 4**9).str(40))
