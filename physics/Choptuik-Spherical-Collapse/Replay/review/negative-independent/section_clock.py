"""Exact negative-cut clock proof. Reads only 18 raw templates and the RT period."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import zip_longest
from pathlib import Path
import argparse
import gzip
import json

import early


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


@lru_cache(None)
def period():
    _,polys=early.endpoints()
    speed=Q(polys["G"][0][0],early.DEN)
    e=Q(1,1<<277)
    def atan(n):
        low=sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(80))
        return low,low+Q(1,161*n**161)
    a,b=atan(5)
    c,d=atan(239)
    lo,hi=2*(16*a-4*d)*(speed-e),2*(16*b-4*c)*(speed+e)
    check(Q("1.722")<lo<=hi<Q("1.723"),"half period")
    return lo,hi


def add(a,b):
    return [x+y for x,y in zip_longest(a,b,fillvalue=Q(0))]


def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out


def derivative(a):
    return [j*x for j,x in enumerate(a) if j]


def cardinal(i):
    # Centered coordinate s in [-1,1], nodes (j-4)/4.
    p=[Q(1)]
    for j in range(9):
        if j!=i:
            p=mul(p,[Q(4-j,i-j),Q(4,i-j)])
    return p


def log_segment(x):
    check(1<=x<=2,"log range")
    z=(x-1)/(x+1)
    s=sum(2*z**j/j for j in range(1,121,2))
    return s,s+2*z**121/(121*(1-z*z))


def log_E(x):
    unit=1<<160
    lo=4*x*unit//1
    # Directed compression keeps the log series fractions small.
    low,_=log_segment(Q(lo,unit))
    _,high=log_segment(Q(lo+1,unit))
    a,b=log_segment(Q(2))
    return low-2*b,high-2*a


def polygons(raw):
    A=[Q(0)]
    radial=[[Q(0)] for _ in range(17)]
    for h in range(9):
        basis=cardinal(h)
        side=raw/f"stage4-late/{-453000000*h}"
        time=json.loads((side/"cut.json").read_bytes())[0]
        check(type(time) is int,"time lattice")
        A=add(A,mul(basis,[Q(time,1<<88)]))
        with gzip.open(side/"0/0128.gz") as f:
            L=json.load(f)[0]
        check(1<=len(L)<=17,"density time rows")
        for k,row in enumerate(L):
            check(all(type(x) is int for x in row),"density lattice")
            # Integral of T_j(2y-1) from 0 to 1.
            E=sum(Q(row[j],1-j*j) for j in range(0,len(row),2))/(1<<104)
            radial[k]=add(radial[k],mul(basis,[E]))
    z=add([Q(-257)],mul([500],A))
    E=radial[-1]
    for coeff in reversed(radial[:-1]):
        E=add(coeff,mul(E,z))
    return A,E


def residual(A,E,T):
    width=sum(map(abs,A[1:]))
    check(A[0]-width>Q(".51313999") and A[0]+width<Q(".51342871"),"cut window")
    floor=E[0]-sum(map(abs,E[1:]))
    check(floor>Q(".298"),"integrated density")
    low,high=log_E(E[0])
    center=max(abs(A[0]-high-T[1]),abs(A[0]-low-T[0]))
    num=add(mul(derivative(A),E),[-x for x in derivative(E)])
    variation=sum(abs(x)/(j+1) for j,x in enumerate(num))/floor
    return center,variation


def up(x):
    return str(-(-x*10**42//1))+"e-42"


def verify(raw):
    A,E=polygons(raw)
    center,variation=residual(A,E,period())
    total=center+variation
    check(total<Q("1.43e-20"),"negative clock residual")
    return dict(center=up(center),variation=up(variation),residual=up(total))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("raw",type=Path)
    print(json.dumps(verify(cli.parse_args().raw)))
