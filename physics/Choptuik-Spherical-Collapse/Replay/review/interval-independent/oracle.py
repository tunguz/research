"""Pure integer reference. No production code, floats, GMP, or ball library."""
from math import factorial

SIGN = 1 << 63
INF = 2047 << 52
ONE = 1 << 1074  # all binary64 real values expressed in units of 2^-1074


def value(word):
    exponent, mantissa = divmod(word & (SIGN - 1), 1 << 52)
    if exponent == 2047:
        raise ValueError("nonfinite word")
    if exponent:
        mantissa = (mantissa + (1 << 52)) << (exponent-1)
    return -mantissa if word & SIGN else mantissa


def rounded(n, d=1, up=False):
    """Directed rounding of (n/d) subnormal units. Both zeros encoded as +0."""
    if not d:
        raise ZeroDivisionError
    if d < 0:
        n, d = -n, -d
    if n < 0:
        w = rounded(-n, d, not up)
        return SIGN | w if w else 0
    q = n // d
    shift = max(0, q.bit_length()-53)
    m = q >> shift
    return min(INF - 1 + int(up), (shift << 52) + m + int(up and n != (m << shift)*d))


def bounds(a, b, d=1):
    return rounded(a, d), rounded(b, d, True)


def exp_bounds(n, d, bits):
    """Integer enclosure of 2^bits exp(n/d), for |n/d| <= 16."""
    if d <= 0 or abs(n) > 16*d:
        raise ValueError("bad exp range")
    s = 1 << bits
    if not n:
        return s, s
    p, q = abs(n), d << 8
    lo = hi = u = v = s
    j = 0
    # Terms of exp(|x|/256). Tail from j+1 <= 2 / (16^(j+1) (j+1)!).
    fact = 1
    while 2*s > fact*(j+1) << (4*(j+1)):
        j += 1
        fact *= j
        u = u*p//(j*q)
        v = -((-v*p)//(j*q))
        lo += u
        hi += v
    hi += 1
    for _ in range(8):
        lo, hi = lo*lo//s, -((-hi*hi)//s)
    if n < 0:
        lo, hi = s*s//hi, -((-s*s)//lo)
    return lo, hi


def tails():
    # Use only integer inequalities. An upper factor of 2 on exp(z) follows
    # by comparison with sum z^j <= 16/15 on [0, 1/16].
    return {
        "escape_deg8": 2 << 53 < 16**9*factorial(9),
        "trapping_step_deg12": 2 << 104 < 256**13*factorial(13),
        "trapping_cell_deg5": 2 << 56 < 256**6*factorial(6),
        "trapping_log_deg49": 18 << 80 < 8*51*3**51,
    }
