"""Rational controls on Python/FFI conversion and signed early-trace arithmetic."""
import ast
from fractions import Fraction as Q
import json
import math
from random import Random
import sys

from nodal import ROOT, FLOW, NEG, require
from ranges import inverse, transformed

TRAP = ROOT/'review/trapping-independent'
sys.path[:0] = [str(FLOW), str(NEG), str(TRAP)]
import early
import everywhere
import joins
import launch
import run
import section_clock
import solve
import terminal


def ordered():
    # Import only this definition to keep the oracle free of FLINT.
    path = FLOW.parent/'trapping/proof.py'
    fn, = [x for x in ast.parse(path.read_text()).body
           if isinstance(x,ast.FunctionDef) and x.name=='ordered']
    ns = {'math':math, 'check':require}
    exec(compile(ast.Module(body=[fn], type_ignores=[]),str(path),'exec'),ns)
    return ns['ordered']


def check_conversions():
    bracket = ordered()
    rng = Random(15517)
    values = [Q(0), Q(1,2000), Q(1,2500), Q(1,1000)]
    for power in (-1074,-1022,-650,-320,-277,-164,-104,-32,-1,0,1,32,192,512,900):
        x = 2.0**power
        for sign in (-1,1):
            a,b = Q(x*sign),Q(math.nextafter(x*sign,math.inf))
            values.extend([a,(a*2+b)/3,(a+b)/2,(a+2*b)/3,b])
    for _ in range(1024):
        values.append(Q(rng.randrange(-1<<192,1<<192),rng.randrange(1,1<<200)))
    for q in values:
        pairs = [f(q.numerator,q.denominator) for f in (bracket, terminal.bracket)]
        for lo,hi in pairs:
            require(Q(lo)<=q<=Q(hi) and
                    (lo==hi or math.nextafter(lo,math.inf)==hi), ('bracket',q))
        for f in (launch.ceiling,run.up):
            x = f(abs(q))
            require(Q(x)>=abs(q)>Q(math.nextafter(x,-math.inf)), ('ceiling',q))
    for s in (1,2,4,8,16,32):
        delta = [Q(1,503),Q(2,977)]
        start = [Q(1,5),Q(2,9)]
        data = iter(solve.times(start,delta,s))
        for i in range(s):
            for k in (i,i+1,None):
                q = [a/s if k is None else b+a*k/s for a,b in zip(delta,start,strict=True)]
                require(Q(next(data))<=q[0]<=q[1]<=Q(next(data)), 'time cover')
        require(not list(data),'time count')
    inv,d0 = inverse()
    coeff,d1 = transformed(0,1,False)
    target = [Q(math.factorial(8)*sum(x*y for x,y in zip(row,col,strict=True)),d0*d1)
              for row in coeff for col in zip(*inv,strict=True)]
    require(target==[x for row in everywhere.MAT for x in row], 'ctypes phase coefficients')
    return dict(brackets=2*len(values), ceilings=2*len(values), time_boxes=3*63, phase_longs=81)


def dyadics():
    s = early.S
    require(s==1<<320,'scale')
    rng = Random(17001)
    boundaries = [0,1,-1,s,-s,s-1,1-s,s+1,-s-1,2*s,-2*s]
    intervals = [early.I(a,b) for a in boundaries for b in boundaries if a<=b]
    for _ in range(1200):
        intervals.append(early.I(*sorted(rng.randrange(-4*s,4*s) for _ in range(2))))
    def endpoints(u):
        return (Q(u.a,s),Q(u.b,s))
    count = 0
    for i,u in enumerate(intervals):
        lo,hi = endpoints(u)
        require(u.mag()==s*max(abs(lo),abs(hi)) and u.mig()==s*max(0,lo,-hi),'absolute')
        if lo>=0:
            a,b = endpoints(u.root())
            require(a>=0 and a*a<=lo<=hi<=b*b, 'sqrt')
        t = early.I.frac(u.a,i+1)
        a,b = endpoints(t)
        require(a<=Q(u.a,i+1)<=b and b-a<=Q(1,s), 'quotient')
        for v in (intervals[(29*i+1)%len(intervals)],early.I(1+i,2*s),early.I(-2*s,-2*s)):
            operations = [(u+v,Q.__add__),(u-v,Q.__sub__),(u*v,Q.__mul__)]
            if v.a>0:
                operations.append((u/v,Q.__truediv__))
            for z,op in operations:
                q = [op(a,b) for a in endpoints(u) for b in endpoints(v)]
                a,b = endpoints(z)
                require(a<=min(q)<=max(q)<=b and min(q)-a<Q(1,s) and b-max(q)<Q(1,s),
                        (i,op))
                count += 1
    for v in (early.I(0,s),early.I(-s,-1),early.I(-1,s)):
        try:
            early.ONE/v
        except ArithmeticError:
            continue
        raise ArithmeticError('invalid denominator accepted')
    return count


# Outward integer Taylor arithmetic at 448 bits for all roots of unity.
UNIT = 1 << 448


def atan_inverse(n):
    z = sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(240))
    return z,z+Q(1,481*n**481)


def trig(x,y):
    # sin and cos partial sums simultaneously, stopping after k=180.
    # Taylor remainder <= 4^181/181! < 1/UNIT for both series.
    require(0<=x<=y<=4*UNIT and 4**181*UNIT<math.factorial(181),'Taylor domain')
    low = [-1,-1]
    high = [1,1]
    a=b=UNIT
    for k in range(181):
        idx=k%2
        low[idx]+= -b if k&2 else a
        high[idx]+= -a if k&2 else b
        a,b = (a*x)//(UNIT*(k+1)), -((-b*y)//(UNIT*(k+1)))
    return list(zip(low,high,strict=True))


def roots():
    n=8192
    values = early.roots(n)
    # atan(1/2)+atan(1/3)=pi/4 by angle addition.
    p = [8*(a+b) for a,b in zip(atan_inverse(2),atan_inverse(3),strict=True)]
    for j,(cos,sin) in enumerate(values):
        x = (p[0]*j*UNIT)//n
        y = -((-p[1]*j*UNIT)//n)
        for i,((a,b),val) in enumerate(zip(trig(x,y),(cos,sin),strict=True)):
            if j==0 or j==n//4:
                exact = int((j==0)==(i==0))*UNIT
                a=b=exact
            require(val.a*UNIT<=a*early.S<=b*early.S<=val.b*UNIT,(j,i))
    require(len(values)==n//2,'root count')
    return len(values)*2


def transcendentals():
    # Pairwise independent lower checks on finite rational log and exp bounds.
    for j in range(32):
        x = Q(32+j,32)
        lo,hi = section_clock.log_segment(x)
        # log x = sum (1-1/x)^k/k, k>=1, geometric tail.
        z=1-1/x
        s=sum(z**k/k for k in range(1,801))
        require(lo<=s<=s+z**801/(801*(1-z))<=hi,'log')
        x=Q(j*5,31)
        # exp(x) = 1/exp(-x), alternating odd sum gives upper bound.
        t=sum((-x)**k/math.factorial(k) for k in range(100))
        require(t>0 and joins.exp_upper(x)>=1/t,'exp')
    return 64


if __name__=='__main__':
    print(json.dumps(dict(conversions=check_conversions(),dyadic_binary=dyadics(),
                          root_components=roots(),clock_and_join=transcendentals()),
                     sort_keys=True,indent=2))
