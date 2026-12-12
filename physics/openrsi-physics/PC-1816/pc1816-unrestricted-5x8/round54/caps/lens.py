"""Rational outward bounds for two antipodal cap pairs on S^2."""

from functools import lru_cache
from math import isqrt

# s and lens bounds are returned in units 1/D and 1/F, respectively.
D = 2**96 * 5**10
F = 10**18
S = 10**38


def up(n, d):
    """Ceiling division for d>0."""
    return -(-n // d)


def atan(z, upper):
    """One-sided bound on S atan(z/S), for an integer z>=0."""
    assert z >= 0
    for _ in range(3):
        h = isqrt(S * S + z * z)
        z = up(z * S, S + h) if upper else z * S // (S + h + 1)
    assert 0 <= z <= S // 5
    # Alternating series for reduced argument. Keep both bounds on each power.
    lo = hi = z
    ans = 0
    for n in range(25 if upper else 26):
        m = 2 * n + 1
        if n % 2:
            ans -= lo // m if upper else up(hi, m)
        else:
            ans += up(hi, m) if upper else lo // m
        lo = lo * z * z // (S * S)
        hi = up(hi * z * z, S * S)
    return 8 * ans


PI_LO = 4 * atan(S, False)
PI_HI = 4 * atan(S, True)
ROOT2_LO = isqrt(2 * S * S)
Q0_LO = (2 * S - ROOT2_LO - 1) * F // (2 * S)


@lru_cache(None)
def lens(s):
    """Upper bound on F f(s/D) for the reference threshold 1/sqrt(2)."""
    assert 0 <= s <= D
    if s == 0:
        return 0
    if s == D:
        return up((2 * S - ROOT2_LO) * F, 2 * S)
    c = isqrt(s * S * S // D)
    if c + 1 >= S:
        return lens(D)
    y_hi = isqrt(S * S * (c + 1) // (S - c - 1)) + 1
    y2_lo = isqrt(2 * S * S * c // (S - c))
    numer = 2 * S * atan(y_hi, True) - ROOT2_LO * atan(y2_lo, False)
    assert numer >= 0
    return up(F * numer, S * PI_LO)


def tangent(k):
    """Majorize the tangent to f at squared cosine (k/100000)^2."""
    assert 0 < k <= 60000
    n = 100000
    s, rem = divmod(k * k * D, n * n)
    assert rem == 0
    r = isqrt(S * S * k * (n - k))
    t = F * S * S * n * n
    slope_lo = t // (2 * PI_HI * (n + k) * (r + 1))
    slope_hi = up(t, 2 * PI_LO * (n + k) * r)
    return slope_hi, lens(s) * D - slope_lo * s


TANGENTS = [
    tangent(k)
    for k in (7, 40, 200, 1000, 3000, 7000, 12000, 20000, 33000, 46000, 60000)
]


def high(s):
    """Upper bound using p <= 7/24 - 99/100 (q0 - f)."""
    assert 100 * s > 42 * D
    return up(700 * F - 24 * 99 * (Q0_LO - lens(s)), 2400)


@lru_cache(None)
def envelopes(l, r):
    """Lines p*F*D <= m*F*s + z expressed as integers (m*F,z).
    Here s in [l,r] is the integer-scaled squared overlap.
    """
    assert 0 <= l < r <= D
    fr = lens(r)
    lines = [(0, fr * D)]
    if 100 * l > 42 * D:
        fl = high(l)
        m = up((high(r) - fl) * D, r - l)
        lines.append((m, fl * D - m * l))
    else:
        lines.extend((m, max(z, fr * D - m * r)) for m, z in TANGENTS)
    return lines
