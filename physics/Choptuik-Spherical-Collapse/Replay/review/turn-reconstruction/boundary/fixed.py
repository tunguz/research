"""Directed scalar arithmetic independent of site packages."""
from fractions import Fraction as F
from math import isqrt,factorial
from coefficients import check,ceil,rt

A = 1<<176


class Box:
    __slots__=('l','u')
    def __init__(self,v=0,u=None):
        if u is None:
            if isinstance(v,Box):
                l,u=v.l,v.u
            else:
                q=F(v)*A
                l,u=q.__floor__(),ceil(q)
        else:
            l=v
        check(type(l) is type(u) is int and l<=u,'bad box')
        self.l=l
        self.u=u

    def __neg__(self):
        return Box(-self.u,-self.l)

    def __add__(self,b):
        if not isinstance(b,Box):
            b=Box(b)
        return Box(self.l+b.l,self.u+b.u)

    def __sub__(self,b):
        return self+-Box(b)

    def __rsub__(self,b):
        return (-self)+b

    def __mul__(self,b):
        if isinstance(b,int):
            return Box(self.l*b,self.u*b) if b>=0 else Box(self.u*b,self.l*b)
        if not isinstance(b,Box):
            b=Box(b)
        z=(self.l*b.l,self.l*b.u,self.u*b.l,self.u*b.u)
        return Box(min(z)//A,-(-max(z)//A))

    def __truediv__(self,b):
        if isinstance(b,int):
            check(b>0,'integer division')
            return Box(self.l//b,-(-self.u//b))
        b=Box(b)
        check(b.l>0,'interval division')
        return self*Box(A*A//b.u,-(-A*A//b.l))

    def __rtruediv__(self,b):
        return Box(b)/self

    __radd__=__add__
    __rmul__=__mul__

    def __pow__(self,k):
        check(k>=0,'power')
        v=Box(1)
        for _ in range(k):
            v=v*self
        return v

    def mag(self):
        return max(-self.l,self.u)

    def lower(self):
        return max(self.l,-self.u,0)

    def mid(self):
        return (self.l+self.u)//2

    def radius(self):
        return self.u-self.mid()

    def wider(self,w):
        check(type(w) is int and w>=0,'radius')
        return Box(self.l-w,self.u+w)

    def hull(self,y):
        return Box(min(self.l,y.l),max(self.u,y.u))

    def pair(self):
        return [self.l,self.u]

    def __abs__(self):
        return F(self.mag(),A)

    def sqrt(self):
        check(self.l>=0,'sqrt')
        return Box(isqrt(self.l*A),isqrt(self.u*A)+1)

    def exp(self):
        q=self
        n=0
        while q.mag()>A//2:
            n+=1
            q=q/2
        z=Box(1)
        for k in range(52,0,-1):
            z=1+q*z/k
        check(2*A<factorial(53)*2**53,'exp tail')
        z=z.wider(1)
        for _ in range(n):
            z=z*z
        return z


def from_grid(left,right,d):
    return Box(left*A//d,-(-right*A//d))


PI=from_grid(*rt.pi(),rt.Q)
SQ2=Box(2).sqrt()


def trig(t,n):
    """Signed centers on the 176-bit grid for cos(j*t), sin(j*t), j<=n."""
    x=t.mid()
    check(abs(x)<=6*A and n<=449,'trig range')
    v=c=A
    s=0
    for j in range(1,111):
        v=v*x//(j*A)
        if j&1:
            s+=v if j%4==1 else -v
        else:
            c+=v if j%4==0 else -v
    ca=[A,c]
    sa=[0,s]
    for j in range(2,n+1):
        a,b=ca[-1],sa[-1]
        check(max(abs(a),abs(b))<2*A,'unit rotation')
        ca.append((a*c-b*s)//A)
        sa.append((a*s+b*c)//A)
    return ca,sa,(1<<32)+n*t.radius()
