"""Scalar inclusion arithmetic with integer endpoints measured in 2^-224."""
from fractions import Fraction as F
from functools import cache
from math import isqrt

D=1<<224


def check(b,msg):
    if not b:
        raise ValueError(msg)


def ceil(x,y=D):
    return -(-x//y)


def point(x):
    if isinstance(x,Box):
        return x
    check(isinstance(x,(str,int,F)), 'use exact inputs')
    r=F(x)
    return Box(r.numerator*D//r.denominator,ceil(r.numerator*D,r.denominator))


def segment(x,y):
    return Box(point(x).lo,point(y).hi)


class Box:
    __slots__=('lo','hi')

    def __init__(self,lo,hi):
        check(type(lo)==type(hi)==int and lo<=hi,'dyadic order')
        self.lo,self.hi=lo,hi

    def __repr__(self):
        return f'[{F(self.lo,D)}, {F(self.hi,D)}]'

    def __add__(self,x):
        x=point(x)
        return Box(self.lo+x.lo,self.hi+x.hi)

    __radd__=__add__

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self,x):
        return self+(-point(x))

    def __rsub__(self,x):
        return point(x)+(-self)

    def __mul__(self,x):
        x=point(x)
        p=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
        return Box(min(p)//D,ceil(max(p)))

    __rmul__=__mul__

    def inv(self):
        check(self.lo>0,'positive denominator')
        return Box(D*D//self.hi,ceil(D*D,self.lo))

    def __truediv__(self,x):
        return self*point(x).inv()

    def __rtruediv__(self,x):
        return point(x)*self.inv()

    def __pow__(self,n):
        if type(n)==int:
            if n<0:
                return self.inv()**(-n)
            v=point(1)
            for _ in range(n):
                v=v*self
            return v
        return exp(log(self)*point(n))

    def __lt__(self,x):
        return self.hi < point(x).lo

    def __gt__(self,x):
        return self.lo > point(x).hi

    def pair(self):
        return [self.lo,self.hi]


def hi(*values):
    a=list(map(point,values))
    return Box(max(v.lo for v in a),max(v.hi for v in a))


def root(x):
    x=point(x)
    check(x.lo>=0,'real root')
    return Box(isqrt(x.lo*D),isqrt(x.hi*D)+1)


@cache
def _exp(n):
    if n<0:
        return _exp(-n).inv()
    check(n<=128*D,'exponential domain')
    t=point(F(n,128*D))
    # Nested positive Taylor sum through degree 63 and twice the last term.
    v=Box(D,2*D)
    for j in range(63,0,-1):
        v=1+t*v/j
    for _ in range(7):
        v=v*v
    return v


def exp(x):
    x=point(x)
    return Box(_exp(x.lo).lo,_exp(x.hi).hi)


@cache
def _local_log(a,b):
    # log(a/b) = sum ((a-b)/a)^j / j on [1,2].
    check(b<=a<=2*b and b>0,'log reduction')
    y=point(F(a-b,a))
    v=point(0)
    for j in range(225,0,-1):
        v=y*(point(F(1,j))+v)
    return Box(v.lo,v.hi+1)


@cache
def _log(n):
    check(n>0,'log domain')
    k=n.bit_length()-225
    return _local_log(n,1<<(224+k))+_local_log(2,1)*k


def log(x):
    x=point(x)
    return Box(_log(x.lo).lo,_log(x.hi).hi)


@cache
def pi():
    # pi = 6 asin(1/2), positive terms with successive ratio < 1/4.
    t=s=F(1,2)
    for j in range(1,120):
        t*=F((2*j-1)**2,8*j*(2*j+1))
        s+=t
    return segment(6*s,6*s+2*t)
