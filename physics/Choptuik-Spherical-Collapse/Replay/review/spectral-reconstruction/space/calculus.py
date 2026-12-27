"""Integer Chebyshev models. All derivative errors are absolute, on [0,1]."""
from math import comb
from flint import fmpz_poly, acb, ctx

BITS = 224
S = 1 << BITS
DEG = 256


def up(n, d=S):
    if d <= 0:
        raise ValueError("nonpositive divisor")
    return -(-n // d)


def mass(a, k):
    if k == 0:
        return sum(map(abs, a))
    return sum(abs(v) * (2*j*j)**k for j, v in enumerate(a))


def deriv(a):
    out = [0] * (len(a)-1)
    r = [0, 0]
    for i in range(len(a)-1, 0, -1):
        r[i % 2] += i*a[i]
        out[i-1] = (2 if i == 1 else 4)*r[i % 2]
    return out or [0]


def end(a, side):
    return sum(a) if side else sum(a[::2])-sum(a[1::2])


def transform(a, reciprocal):
    # Only a suggestion. The returned polynomial is verified by residual.
    with ctx.workprec(BITS + 32):
        v = list(a) + [0]*(DEG+1-len(a))
        v[0] *= 2
        v[-1] *= 2
        val = [t.real/(2*S) for t in acb.dft(v+v[-2:0:-1])[:DEG+1]]
        val = [1/z if reciprocal else z.exp() for z in val]
        r = acb.dft(val+val[-2:0:-1])[:DEG+1]
        return [int((z.real*S/(DEG if 0 < j < DEG else 2*DEG)).mid().floor().unique_fmpz())
                for j,z in enumerate(r)]


class Model:
    def __init__(self, a, e=(0,0,0,0)):
        if not e or min(e) < 0 or not a:
            raise ValueError("missing center or invalid radius")
        if len(a) > DEG+1:
            e = tuple(v+sum(abs(a[j])*(2*j*j)**k for j in range(DEG+1,len(a)))
                      for k,v in enumerate(e))
            a = a[:DEG+1]
        self.a = list(a)
        self.e = tuple(e)
        self._mass = {}
        self._circle = None

    def bound(self,k):
        if k not in self._mass:
            self._mass[k] = mass(self.a,k)
        return self._mass[k]

    def restrict(self, k=1):
        if k >= len(self.e):
            raise ValueError("insufficient derivatives")
        return Model(self.a, self.e[:k+1])

    def circle(self):
        if self._circle is None:
            a = self.a
            self._circle = fmpz_poly(a[:0:-1]+[2*a[0]]+a[1:])
        return self._circle

    def value(self,side):
        return Model([end(self.a,side)],(self.e[0],0,0,0))

    def dx(self):
        return Model(deriv(self.a),self.e[1:])

    def __add__(self, b):
        result = self.a.copy()
        if len(result)<len(b.a):
            result.extend([0]*(len(b.a)-len(result)))
        for i,t in enumerate(b.a):
            result[i] += t
        return Model(result,[x+y for x,y in zip(self.e,b.e)])

    def __neg__(self):
        return self*(-1)

    def __sub__(self,b):
        return self+(-b)

    def __mul__(self,b):
        if type(b) is int:
            return Model([b*x for x in self.a],[abs(b)*x for x in self.e])
        err = []
        for k in range(min(len(self.e),len(b.e))):
            err.append(up(sum(comb(k,j) * ((self.bound(j)+self.e[j])*b.e[k-j]
                                            + self.e[j]*b.bound(k-j)) for j in range(k+1))))
        i = len(self.a)+len(b.a)-2
        v = (self.circle()*b.circle()).coeffs()[i:]
        # One unit per retained or discarded coefficient more than covers rounding.
        n = len(v)
        a = [(int(t)+S) >> (BITS+1) for t in v]
        if a:
            a[0] = (int(v[0])+2*S) >> (BITS+2)
        return Model(a or [0],[e+n*(2*n*n)**k for k,e in enumerate(err)])

    def integral(self,side):
        """Integral from 0 to x (side 0) or x to 1 (side 1)."""
        a = self.a+[0,0]
        a[0] *= 2
        b = [0]+[((a[j-1]-a[j+1])*(1-2*side)+2*j)//(4*j)
                 for j in range(1,len(a)-1)]
        b[0] = -end(b,side)
        d = deriv(b)
        r = [v-(1-2*side)*a0 for v,a0 in zip(d,self.a,strict=True)]
        e = [radius+mass(r,k) for k,radius in enumerate(self.e)]
        return Model(b,[e[0]]+e[:3])

    def average(self,p):
        """H_p about x=1. Check the full ODE defect, including the last row."""
        if p < 0:
            raise ValueError("divergent average")
        a = self.a
        b,r = [0]*len(a),[0]*len(a)
        suffix = 0
        for j in reversed(range(len(a))):
            d = p+1+j
            z = a[j]-(1 if j == 0 else 2)*(-1)**j*suffix
            b[j] = (z+d//2)//d
            r[j] = z-d*b[j]
            suffix += (-1)**j*j*b[j]
        return Model(b,[up(rad+mass(r,k),p+1+k) for k,rad in enumerate(self.e)])

    def positive_inverse(self):
        if end(self.a,0) <= self.e[0]:
            raise ValueError("nonpositive at anchor")
        q = Model(transform(self.a,True))
        r = ONE-self*q
        m = up(q.bound(0)*S,S-r.bound(0)-r.e[0])
        errors = []
        for k,v in enumerate(r.e):
            rhs = v+r.bound(k)+up(sum(comb(k,i)*(self.bound(i)+self.e[i])*errors[k-i]
                                      for i in range(1,k+1)))
            errors.append(up(m*rhs))
        return Model(q.a,errors)

    def exp_zero(self,side):
        """Caller supplies an integral vanishing exactly at side."""
        q = Model(transform(self.a,False))
        f = self.dx()
        r = q.dx()-f*q
        osc = 2*(sum(map(abs,self.a[1:]))+self.e[0])
        initial = abs(end(q.a,side)-S)
        errors = [3**up(osc)*(initial+r.bound(0)+r.e[0])]
        for k,v in enumerate(r.e):
            errors.append(v+r.bound(k)+up(sum(comb(k,i)*(f.bound(i)+f.e[i])*errors[k-i]
                                                for i in range(k+1))))
        return Model(q.a,errors)


ONE = Model([S])
X = Model([S//2,S//2])
