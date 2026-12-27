"""Chebyshev enclosures on [0,1]. All stored coefficients and errors in 2^-320."""
from decimal import Decimal, Inexact, Rounded, localcontext
from fractions import Fraction
from functools import cached_property
from itertools import zip_longest
from math import comb

S = 1 << 320
N = 1024
ZERO = (0,)*4


def require(test, what):
    if not test:
        raise ValueError(what)


def up(x, y=S):
    return -(-x // y)


def near(x, y=S):
    return (x + (y >> 1)) // y


def deriv(a):
    d, tail = [0]*(len(a)-1), [0, 0]
    for j in range(len(a)-1, 0, -1):
        tail[j % 2] += j*a[j]
        d[j-1] = (2 if j == 1 else 4)*tail[j % 2]
    return d or [0]


def mass(a):
    return sum(map(abs, a))


def encode(a, width):
    # Coefficients of 2*z^deg(a)*a((z+1/z)/2), low digit first.
    base = 10**width
    sign = -1 if a[-1] < 0 else 1
    digits = []
    carry = 0
    for c in (*reversed(a[1:]), 2*a[0], *a[1:]):
        carry, digit = divmod(c*sign + carry, base)
        digits.append(str(digit).zfill(width))
    require(carry == 0, 'packing overflow')
    return Decimal(''.join(reversed(digits))), sign


def candidate(a, b):
    """Full Chebyshev product. Result has factors 4 (constant), 2 (others)."""
    if len(a) > len(b):
        a, b = b, a
    if len(a) <= 3:
        out = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] += x*y
                out[abs(i-j)] += x*y
        out[0] *= 2
        return out
    # Every signed convolution coefficient has modulus < half the radix.
    width = len(str(8*(2*len(a)-1)*max(map(abs, a))*max(map(abs, b))))
    n = len(a)+len(b)-1
    with localcontext() as ctx:
        ctx.prec = 2*n*width + 10
        ctx.Emax = max(ctx.Emax, ctx.prec+10)
        ctx.traps[Inexact] = ctx.traps[Rounded] = True
        x, sx = encode(a, width)
        y, sy = encode(b, width) if b is not a else (x, sx)
        prod = str(x*y)
    require(prod.isdigit() and len(prod) <= (2*n-1)*width, 'decimal product')
    prod = prod.zfill((2*n-1)*width)
    # Symmetry lets us stop after decoding the constant.
    carry, base = 0, 10**width
    out = []
    for k in range(len(prod), len(prod)-n*width, -width):
        digit = int(prod[k-width:k]) + carry
        carry = int(2*digit >= base)
        out.append(sx*sy*(digit-carry*base))
    return out[::-1]


def confirm(a, b, c):
    """Exact, injective polynomial identity test in a second (binary) radix."""
    require(len(c) == len(a)+len(b)-1, 'convolution length')
    # Each input encodes twice its Laurent series. The product and the
    # reconstructed coefficient vector have absolute mass at most H.
    H = 4*mass(a)*mass(b)
    require(2*mass(c)-abs(c[0]) <= H, 'convolution mass')
    width = (2*max(H, 2*mass(a), 2*mass(b), 1)).bit_length()//8+1
    offset = 1 << (8*width-1)

    def value(row, center_factor):
        v = [*row[:0:-1], row[0]*center_factor, *row[1:]]
        words = b''.join((x+offset).to_bytes(width, 'little') for x in v)
        bias = offset.to_bytes(width, 'little')*len(v)
        return int.from_bytes(words, 'little')-int.from_bytes(bias, 'little')

    require(value(a, 2)*value(b, 2) == value(c, 1), 'convolution identity')


def convolution(a, b):
    out = candidate(a, b)
    confirm(a, b, out)
    return out


class Model:
    def __init__(self, a, e=ZERO):
        require(0 < len(e) <= 4 and min(e) >= 0 and len(a) > 0, 'invalid radii')
        if len(a) > N+1:
            cost = mass(a[N+1:])
            e = [v+cost*(2*(len(a)-1)**2)**j for j, v in enumerate(e)]
        a = list(a[:N+1])
        while len(a) > 1 and not a[-1]:
            a.pop()
        self.a, self.e = tuple(a), tuple(e)

    @cached_property
    def norms(self):
        a = self.a
        bounds = [mass(a)]
        for _ in self.e[1:]:
            a = deriv(a)
            bounds.append(mass(a))
        return bounds

    def cap(self, j=0):
        return self.norms[j]+self.e[j]

    def exact_center(self, orders=4):
        return Model(self.a, ZERO[:orders])

    def dx(self):
        return Model(deriv(self.a), self.e[1:])

    def at(self, side):
        require(side in (0, 1), 'endpoint required')
        return scalar(sum(self.a) - (0 if side else 2*sum(self.a[1::2])), self.e[0])

    def __neg__(self):
        return Model([-x for x in self.a], self.e)

    def __add__(self, other):
        if isinstance(other, int):
            other = scalar(other*S)
        return Model([x+y for x, y in zip_longest(self.a, other.a, fillvalue=0)],
                     [x+y for x, y in zip(self.e, other.e)])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Model([other*x for x in self.a], [abs(other)*x for x in self.e])
        c = convolution(self.a, other.a)
        c[0] = near(c[0], 4*S)
        for j in range(1, len(c)):
            c[j] = near(c[j], 2*S)
        e = []
        for k in range(min(len(self.e), len(other.e))):
            loss = sum(comb(k, j)*(self.cap(j)*other.e[k-j] +
                                    self.e[j]*other.norms[k-j]) for j in range(k+1))
            e.append(up(loss)+len(c)*(2*(len(c)-1)**2)**k)
        return Model(c, e)

    __rmul__ = __mul__

    def primitive(self, side=0):
        """From zero to x (side 0) or x to one (side 1)."""
        require(side in (0, 1), 'endpoint required')
        sign = 1-2*side
        a = [2*self.a[0], *self.a[1:], 0, 0]
        q = [0]+[near(sign*(a[j-1]-a[j+1]), 4*j)
                 for j in range(1, min(N, len(self.a))+1)]
        q[0] = -sum(q) + (0 if side else 2*sum(q[1::2]))
        residual = Model(deriv(q))-sign*self
        e = [residual.cap()] + [residual.cap(k) for k in range(min(3, len(self.e)))]
        return Model(q, e)

    def hardy(self, p):
        require(p >= 0, 'Hardy index')
        q, r = [0]*len(self.a), [0]*len(self.a)
        tail = 0
        for j in range(len(q)-1, -1, -1):
            t = (-1)**j
            target = self.a[j] - (2 if j else 1)*t*tail
            q[j] = near(target, p+1+j)
            r[j] = target-(p+1+j)*q[j]
            tail += t*j*q[j]
        norms = Model(r).norms
        return Model(q, [up(x+norms[j], p+1+j) for j, x in enumerate(self.e)])

    def inv(self):
        """Validated positive reciprocal via a Neumann defect."""
        u0 = self.at(0)
        require(u0.a[0] > u0.e[0], 'positive reference for reciprocal')
        u = self.exact_center(1)
        q = Model([near(S*S, self.cap())], (0,))
        for _ in range(20):
            r = 1-u*q
            if r.cap() < S//10**70:
                break
            q = (q*(1+r)).exact_center(1)
        q = q.exact_center()
        r = 1-self*q
        require(r.cap() < S, 'reciprocal residual')
        upper = up(S*q.cap(), S-r.cap())
        e = []
        for k in range(len(self.e)):
            rhs = S*r.cap(k)+sum(comb(k,j)*self.cap(j)*e[k-j] for j in range(1,k+1))
            e.append(up(rhs*upper, S*S))
        return Model(q.a, e)

    def exp_integral(self, side):
        """Requires the *true* input to vanish at side. Certify by ODE defect."""
        require(abs(self.at(side).a[0]) <= self.e[0], 'exp initial value')
        t = Model([near(x, 1 << 16) for x in self.a], (0,))
        q = Model([S], (0,))
        for j in range(22, 0, -1):
            q = 1+Model([near(x, j) for x in (t*q).a], (0,))
        for _ in range(16):
            q = (q*q).exact_center(1)
        q = q.exact_center()
        du = self.dx()
        r = q.dx() - du*q
        osc = up(2*(mass(self.a[1:])+self.e[0]))
        e = [3**osc*((q.at(side)-1).cap()+r.cap())]
        for k in range(len(du.e)):
            e.append(r.cap(k)+up(sum(comb(k,j)*du.cap(j)*e[k-j] for j in range(k+1))))
        return Model(q.a, e)


def scalar(c, radius=0):
    return Model([c], (radius, 0, 0, 0))


def interval(l, h):
    require(l <= h, 'reversed endpoints')
    lo, hi = (S*l).__floor__(), (S*h).__ceil__()
    m = (lo+hi)//2
    return scalar(m, hi-m)


def exp_positive(u):
    """Scalar e^u for 0 <= u <= 8, by monotonicity."""
    def ends(x):
        require(0 <= x <= 8, 'scalar exponential domain')
        term = total = Fraction(1)
        for j in range(1, 105):
            term *= x/(16*j)
            total += term
        return total**16, (total+2*term)**16

    require(len(u.a) == 1, 'scalar required')
    return interval(ends(Fraction(u.a[0]-u.e[0], S))[0],
                    ends(Fraction(u.a[0]+u.e[0], S))[1])


def minus_log(u):
    def ends(x):
        require(0 < x <= 1, 'log domain')
        z = (1-x)/(1+x)
        # Horner with fixed-point directed rounding for atanh.
        l = h = 0
        w = z*z
        for j in range(119, -1, -1):
            l = (w*l + Fraction(2*S, 2*j+1)).__floor__()
            h = (w*h + Fraction(2*S, 2*j+1)).__ceil__()
        return l*z/S, h*z/S+2*z**241/(241*(1-w))

    require(len(u.a) == 1, 'scalar required')
    return interval(ends(Fraction(u.a[0]+u.e[0], S))[0],
                    ends(Fraction(u.a[0]-u.e[0], S))[1])


def from_ratio(a, d):
    require(d > 0, 'denominator')
    return Model([near(x*S, d) for x in a],
                 [len(a)*(2*(len(a)-1)**2)**k for k in range(4)])
