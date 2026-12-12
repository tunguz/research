"""Exact replay for the residual two-dimensional double-eigenspace chart."""
import gzip
import json
from fractions import Fraction
from math import isqrt
from runpy import run_path
from pathlib import Path

SCALE = 1 << 32
ZERO, ONE = (0,0), (SCALE,SCALE)
PAIRS = ((0,1),(0,2),(1,2))
root = isqrt(3*SCALE*SCALE)
ROOT3 = (root,root+1)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def scale(a,k):
    return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])


def sub(a,b):
    return add(a,scale(b,-1))


def mul(a,b):
    p=[x*y for x in a for y in b]
    return min(p)//SCALE,-(-max(p)//SCALE)


def half(a):
    return a[0]//2,-(-a[1]//2)


def field(ray):
    f=[add(mul(x,x),mul(y,y)) for x,y in ray]
    for i,j in PAIRS:
        x,y=ray[i]
        u,v=ray[j]
        f.extend((scale(add(mul(x,u),mul(y,v)),2),scale(sub(mul(y,u),mul(x,v)),2)))
    return f


def fields(y,z):
    d=add(ONE,add(mul(y,y),mul(z,z)))
    lo=isqrt(d[0]*SCALE)
    hi=isqrt(d[1]*SCALE)+1
    inv=(SCALE**2//hi,-(-SCALE**2//lo))
    n=[mul(v,inv) for v in (ONE,y,z)]
    real,imag={},{}
    for i in range(3):
        for j in range(3):
            real[i,j]=half(sub(ONE if i==j else ZERO,mul(n[i],n[j])))
            imag[i,j]=ZERO if i==j else half(scale(n[3-i-j],-1 if (j-i)%3==1 else 1))
    # The shared ray has projector conjugate(A), A_ij = real_ij+i imag_ij.
    axis=[real[i,i] for i in range(3)]
    for i,j in PAIRS:
        axis.extend((scale(real[i,j],2),scale(imag[i,j],-2)))
    rotation={}
    for (i,j),b in real.items():
        c=imag[i,j]
        re=sub(ONE if i==j else ZERO,half(add(scale(b,3),mul(ROOT3,c))))
        im=half(sub(mul(ROOT3,b),scale(c,3)))
        rotation[i,j]=re,im
    cols=[field([rotation[i,j] for i in range(3)]) for j in range(3)]
    adj=[field([(rotation[j,i][0],scale(rotation[j,i][1],-1)) for i in range(3)]) for j in range(3)]
    return [axis]+cols+adj


def adjugate(h):
    a,b,c,x,y,z,w,j,k=h
    t=a+b+c
    adj=(b*c-j*j-k*k,a*c-z*z-w*w,a*b-x*x-y*y,
         z*j+w*k-x*c,w*j-z*k-y*c,x*j-y*k-z*b,x*k+y*j-w*b,
         z*x+w*y-a*j,w*x-z*y-a*k)
    if t>=0 or not any(d>0 and t>e for d,e in zip(adj[:3],h[:3])):
        raise ValueError("invalid exposing form")
    return adj


def valid(adj,fs):
    values=[sum(h*(v[0] if h>=0 else v[1]) for h,v in zip(adj,f)) for f in fs]
    return values[0]>0 and max(values[1:4])>0 and max(values[4:7])>0


def pieces(y,z):
    a=(y[0]+y[1])//2
    b=(z[0]+z[1])//2
    return [(v,w) for v in ((y[0],a),(a,y[1])) for w in ((z[0],b),(b,z[1]))]


def main():
    prior = Path(__file__).resolve().parents[2] / "round18/hesse_extension/verify.py"
    run_path(str(prior), run_name="__main__")
    if not (10*89**2 < 300**2 and 32*300**2 < 3*2048**2):
        raise ValueError("Hesse neighbourhood transfer")
    data=json.loads(gzip.decompress(Path(__file__).with_name("double.json.gz").read_bytes()))
    pool=[adjugate(h) for h in data["forms"]]
    margins = []
    for h in data["forms"]:
        a,b,c,x,y,z,w,j,k = h
        norm = max(abs(a)+abs(x)+abs(y)+abs(z)+abs(w), abs(b)+abs(x)+abs(y)+abs(j)+abs(k),
                   abs(c)+abs(z)+abs(w)+abs(j)+abs(k))
        margins.append(Fraction(-a-b-c,9*norm))
    h = Fraction(1,2**48)
    d = Fraction(1,2160000)
    beta = Fraction(1,10000)
    if not (min(margins)==Fraction(5,2632158) and 60*h<=d*d
            and h+4*d<min(margins)<Fraction(1,500000)
            and Fraction(19,6)*Fraction(1,300)+4*Fraction(1,500000)<Fraction(1,89)
            and 12*beta<Fraction(1,300) and 4*h<beta/8 and 1+144*h<Fraction(4,3)):
        raise ValueError("double-eigenvalue perturbation budget")
    tree=iter(data["tree"])
    counts=[0,0,0]
    def visit(y,z,dep):
        if dep>26:
            raise ValueError("subdivision too deep")
        tag=next(tree)
        if tag==-3:
            if z[0]<=y[1]:
                raise ValueError("invalid domain cut")
            counts[0]+=1
        elif tag==-2:
            if min(y[0],z[0])*2048<2047*SCALE:
                raise ValueError("invalid Hesse neighbourhood")
            counts[1]+=1
        elif tag==-1:
            for a,b in pieces(y,z):
                visit(a,b,dep+1)
        elif 0<=tag<len(pool) and valid(pool[tag],fields(y,z)):
            counts[2]+=1
        else:
            raise ValueError("failed word separator")
    visit((0,SCALE),(0,SCALE),0)
    if next(tree,None) is not None:
        raise ValueError("surplus certificate data")
    print(f"Double eigenvalue: {len(pool)} forms, {counts} leaves (outside, Hesse, separated); joint radius 2^-48.")


if __name__=="__main__":
    main()
