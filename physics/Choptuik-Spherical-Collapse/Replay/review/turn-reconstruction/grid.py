"""Closed angular cells and scaled-integer polynomial enclosures."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from functools import lru_cache
import json
import struct

ROOT = Path(__file__).resolve().parents[2]
Q = 1 << 172
WFILE = ROOT/'review/escape-independent/weight.json'


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def dump(p,d):
    p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')


def up(n,d=Q):
    return -(-n//d)


def high(q):
    a = F(q)*Q
    return up(a.numerator,a.denominator)


class I:
    __slots__ = ('l','h')

    def __init__(self,l,h):
        if l>h:
            raise ValueError('reversed')
        self.l,self.h=l,h

    def neg(self):
        return I(-self.h,-self.l)

    def mag(self):
        return max(-self.l,self.h)

    def widen(self,r):
        if r<0:
            raise ValueError('negative radius')
        return I(self.l-r,self.h+r)

    def __add__(self,b):
        return I(self.l+b.l,self.h+b.h)

    def __sub__(self,b):
        return I(self.l-b.h,self.h-b.l)

    def __mul__(self,b):
        p=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(p)//Q,up(max(p)))

    def times(self,n):
        return I(self.l*n,self.h*n) if n>=0 else I(self.h*n,self.l*n)

    def __truediv__(self,b):
        if b.l<=0:
            raise ValueError('nonpositive denominator')
        return self*I(Q*Q//b.h,up(Q*Q,b.l))

    def unit(self):
        return I(max(self.l,0),min(self.h,Q))


ONE=I(Q,Q)


@lru_cache(None)
def knots():
    a=json.loads(WFILE.read_bytes())
    check(len(a)==129 and all(type(x) is int for x in a)
          and 41*min(a)>10000 and max(a)<5300 and
          128*max(abs(x-y) for x,y in zip(a,a[1:])) < 680000,'weight')
    return a


def floor_weight(x):
    a=knots()
    def vertex(v):
        i=min(127,128*v//Q)
        return a[i]*Q+(128*v-Q*i)*(a[i+1]-a[i])
    low=min(vertex(x.l),vertex(x.h))
    for j in range(up(x.l*128,Q),x.h*128//Q+1):
        low=min(low,Q*a[j])
    return low//10000


def roots(n):
    """Enclose cos(i*pi/n), using the nonnegative square root on the first half."""
    check(n>=1 and not (n & (n-1)),'dyadic angular grid')
    v=[ONE,ONE.neg()]
    while len(v)<n+1:
        a = [I(isqrt((Q+c.l)*Q//2),isqrt((Q+c.h)*Q//2)+1) for c in v[1:-1]]
        v=[ONE,*a,I(0,0),*[c.neg() for c in a[::-1]],ONE.neg()]
    return v


class Grid:
    def __init__(self,n):
        self.n=n
        self.cos=roots(n)
        self.x=[I((Q-v.h)//2,up(Q-v.l,2)) for v in self.cos]
        self.cells=[I(a.l,b.h) for a,b in zip(self.x,self.x[1:])]
        self.U=1<<30
        self.cosmid=[(c.l+c.h)*self.U//(2*Q) for c in self.cos]
        self.cosrad=max(max(b.h*self.U-x*Q,x*Q-b.l*self.U)
                        for b,x in zip(self.cos,self.cosmid,strict=True))

    def endpoints(self,rows):
        """Input (integer coefficients, positive denominator, uniform radius in Q units).
        Signed matrix entries fit int64. The residual is evaluated in unbounded integers."""
        import numpy as np
        U=self.U
        n=self.n
        width=max(len(a) for a,d,r in rows)
        c=np.array(self.cosmid+self.cosmid[-2:0:-1],dtype=np.int64)
        coef=np.zeros((width,len(rows)),dtype=np.int64)
        scales=[]
        for i,(a,d,r) in enumerate(rows):
            check(d>0 and r>=0 and all(type(v) is int for v in a),'polynomial data')
            mass=max(1,sum(map(abs,a)))
            b=[((-1)**j*v*U+mass//2)//mass for j,v in enumerate(a)]
            bs=sum(map(abs,b))
            check(bs*max(map(abs,self.cosmid)) < 2**62,'signed dot product')
            coef[:len(b),i]=b
            # First replace coefficients against the true (bounded) cosines.
            err=sum(abs((-1)**j*v*U-mass*b[j]) for j,v in enumerate(a))
            fee=up(err*U*Q+bs*mass*self.cosrad,d*U*U)
            chord=up(10*sum(j*j*abs(v) for j,v in enumerate(a))*Q,8*n*n*d)
            scales.append((mass*Q,d*U*U,r+fee,chord))
        result=[[] for row in rows]
        for t in range(0,n+1,1024):
            idx=(np.arange(t,min(t+1024,n+1))[:,None]*np.arange(width)[None,:])%(2*n)
            y=(c[idx]@coef).T
            for lst,row,(h,d,r,chord) in zip(result,y,scales,strict=True):
                lst.extend(I(v*h//d-r,up(v*h,d)+r) for v in row.tolist())
        return [(ls,ss[-1]) for ls,ss in zip(result,scales,strict=True)]

    def ranges(self,rows):
        return [[I(min(a.l,b.l)-r,max(a.h,b.h)+r) for a,b in zip(p,p[1:])]
                for p,r in self.endpoints(rows)]


def incident(x):
    """Indices of all 1024 uniform cells meeting x, including endpoint contacts."""
    return range(max(0,up(1024*x.l,Q)-1),min(1023,1024*x.h//Q)+1)


def columns(w,key):
    d=json.loads((w/'flow.json').read_bytes())[key]
    path=w/(key+'.end')
    check(digest(path)==d['terminal'],'flow identity '+key)
    data=list(struct.iter_unpack('<2050d',path.read_bytes()))
    check(len(data)==len(d['peaks']),'column count')
    out=[]
    for i,row in enumerate(data):
        scale=F('3.63e-6')**2+F('2e-25') if key=='pred' and not i else F(1)
        check(F(max(row[:2]))/scale==F(d['peaks'][i]),'sweep scale')
        col=[(high(F(x)/scale),high(F(y)/scale)) for x,y in zip(row[2::2],row[3::2],strict=True)]
        out.append(col)
    return out


def local(col,x):
    pairs=[col[i] for i in incident(x)]
    return max(t[0] for t in pairs), max(t[1] for t in pairs)
