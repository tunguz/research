"""Rational endpoint bounds. No floating point or external libraries."""
from fractions import Fraction as Q
from math import isqrt

S = 1 << 256


def require(ok, name):
    if not ok:
        raise ValueError(name)


def floor(x):
    return Q((x*S)//1, S)


def ceil(x):
    return -floor(-x)


def sqrt_hi(x):
    require(x >= 0, 'negative radicand')
    n = isqrt((x*S*S)//1)
    return Q(n + (n*n < x*S*S), S)


def exp(x):
    """Enclose exp(x) on the range used in this proof."""
    x = Q(x)
    require(abs(x) <= 16, 'exp argument')
    if x < 0:
        lo, hi = exp(-x)
        return floor(1/hi), ceil(1/lo)
    steps = 0
    while 2*x > 1:
        x /= 2
        steps += 1
    term = partial = Q(1)
    for k in range(1, 65):
        term *= x / k
        partial += term
    lo = floor(partial)
    hi = ceil(partial+2*term*x/65)
    for _ in range(steps):
        lo = floor(lo*lo)
        hi = ceil(hi*hi)
    return lo, hi


def log_part(x):
    """atanh series at (x-1)/(x+1) in [0,1/3]."""
    x = Q(x)
    require(1 <= x <= 2, 'reduced log')
    z = (x-1)/(x+1)
    term = z
    partial = Q(0)
    for j in range(96):
        partial += term/(2*j+1)
        term *= z*z
    return floor(2*partial), ceil(2*(partial+term/193/(1-z*z)))


def log(x):
    x = Q(x)
    require(1 <= x < 256, 'log argument')
    power = 0
    while x > 2:
        x /= 2
        power += 1
    return tuple(a+power*b for a,b in zip(log_part(x),log_part(2),strict=True))


def turn():
    """Machin's identity for 2 pi."""
    def atan_inv(k):
        partial = sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(64))
        return partial, partial + Q(1,129*k**129)
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    return floor(32*a-8*d), ceil(32*b-8*c)


def decimal(q, places=32, upper=True):
    """Directed decimal conversion, also valid for negative rationals."""
    scale = 10**places
    n = -((-q*scale)//1) if upper else (q*scale)//1
    a,b = divmod(abs(n),scale)
    return ('-' if n<0 else '')+str(a)+'.'+str(b).zfill(places)
