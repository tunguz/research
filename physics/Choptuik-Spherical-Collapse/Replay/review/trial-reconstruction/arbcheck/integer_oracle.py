"""Rational and integer reference for the differential tests. No FLINT imports."""
from functools import lru_cache
from math import factorial, isqrt

S = 1 << 800


class Box:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        if type(lo) is not int or type(hi) is not int or lo > hi:
            raise ValueError("invalid grid interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        ends = a*c, a*d, b*c, b*d
        return Box(min(ends) // S, -(-max(ends) // S))

    def div(self, n):
        if type(n) is not int or n <= 0:
            raise ValueError("positive integer required")
        return Box(self.lo // n, -(-self.hi // n))

    def scale(self, n):
        if n < 0:
            return (-self).scale(-n)
        return Box(self.lo*n, self.hi*n)

    def square_root(self):
        l, h = isqrt(S*self.lo), isqrt(S*self.hi)
        return Box(l, h + (h*h != S*self.hi))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("need positive divisor")
        return self * Box(S*S // other.hi, -(-S*S // other.lo))

    def size(self):
        return max(-self.lo, self.hi)


def rational(n, d=1):
    return Box(n*S, n*S).div(d)


ZERO, ONE, ERR = rational(0), rational(1), Box(-1, 1)


def _atan_inv(k):
    # Alternating series, with a symmetric enclosure by the first omitted term.
    s, q, j = ZERO, k, 0
    while (2*j+1)*q <= S:
        s = s + rational((-1)**j, (2*j+1)*q)
        q *= k*k
        j += 1
    return s + ERR


PI = _atan_inv(5).scale(16) - _atan_inv(239).scale(4)


def cmul(a, b, c, d):
    return a*c - b*d, a*d + b*c


def _exponential(z, imaginary):
    if z.size() == 0:
        return ONE, ZERO
    k = 0
    while z.size() > S//2:
        z = z.div(2)
        k += 1
    a, b = ONE, ZERO
    n = 136
    if 2*S >= factorial(n+1) << (n+1):
        raise ArithmeticError("insufficient degree")
    for j in range(n, 0, -1):
        if imaginary:
            a, b = ONE - (b*z).div(j), (a*z).div(j)
        else:
            a = ONE + (a*z).div(j)
    a = a + ERR
    if imaginary:
        b = b + ERR
    for _ in range(k):
        a, b = cmul(a, b, a, b)
    return a, b


def cis(z):
    return _exponential(z, True)


def exp(z):
    return _exponential(z, False)[0]


def log(z):
    if z.lo == z.hi == S:
        return ZERO
    if z.lo < S//2 or z.hi > 2*S:
        raise ValueError("log argument outside [1/2,2]")
    t = (z - ONE)/(z + ONE)
    w = t*t
    # The omitted exponent 541 has tail <= 9/4 * 3**-541.
    if 9*S >= 4*3**541:
        raise ArithmeticError("insufficient degree")
    a = ZERO
    for odd in range(539, 0, -2):
        a = w*a + rational(1, odd)
    return (a*t).scale(2) + ERR


def powers(z, count):
    c, s = cis(z)
    u, v = ONE, ZERO
    for _ in range(count):
        yield u, v
        u, v = cmul(u, v, c, s)


@lru_cache(maxsize=12)
def circle(n):
    """Cosine and sine at j*pi/n, exactly filling the four cardinal axes."""
    if n <= 0 or n % 2:
        raise ValueError("need positive even n")
    first = list(powers(PI.div(n), n//2))
    if n % 6 == 0:
        first[n//6] = first[n//6][0], rational(1, 2)
        first[n//3] = rational(1, 2), first[n//3][1]
    out = list(first)
    for _ in range(3):
        first = [(-v, u) for u, v in first]
        out.extend(first)
    return tuple(out)


def radial_weights(numerator, denominator, count):
    """Scaled T_j(a/d) with off-zero multiplicity, common denominator d^(count-1)."""
    a, d = numerator, denominator
    if count < 2 or not 0 < d or abs(a) > d:
        raise ValueError("invalid Chebyshev parameters")
    unit = d**(count-1)
    weights = [unit]
    t, u = 1, a
    divisor = unit
    for _ in range(1, count):
        divisor //= d
        weights.append(2*u*divisor)
        t, u = u, 2*a*u - d*d*t
    return weights, unit
