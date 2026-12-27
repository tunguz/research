"""Exact interval proofs on [-1,1]. No discretization is needed for the main gains."""
from fractions import Fraction as F
from math import comb, isqrt, lcm
from functools import cache
from pathlib import Path
from hashlib import sha256
import argparse
import json

BITS=128
S=1<<BITS
TRUNC=20
TWISTED=('3891.357','20.619','12.586','18.979','7.523','22.144')
CAUSAL=('141.045','10.327','6.891','10.497','5.438','16.548')


def check(c,name):
    if not c:
        raise ValueError(name)


def negate(x):
    return -x[1],-x[0]


def sub(x,y):
    return x[0]-y[1],x[1]-y[0]


def mul(x,y):
    v=[a*b for a in x for b in y]
    return min(v),max(v)


def total(row):
    return sum(t[0] for t in row),sum(t[1] for t in row)


@cache
def quotient(k):
    """Power coefficients of (1-T_k(1-2t))/(2t), in increasing order."""
    if k==0:
        return ()
    if k==1:
        return (1,)
    z=[0]*k
    z[0]=2
    for i,v in enumerate(quotient(k-1)):
        z[i]+=2*v
        z[i+1]-=4*v
    for i,v in enumerate(quotient(k-2)):
        z[i]-=v
    return tuple(z)


def split(ctrl):
    """Split Bernstein ordinates at 1/2, both children scaled by 2^degree."""
    left,right=[],[]
    while ctrl:
        left.append(ctrl[0]<<(len(ctrl)-1))
        right.append(ctrl[-1]<<(len(ctrl)-1))
        ctrl=[u+v for u,v in zip(ctrl,ctrl[1:])]
    return left,right[::-1]


def lower(ctrl,scale,depth=0):
    if min(ctrl)>0:
        return F(min(ctrl),scale),1
    check(depth<16 and min(ctrl[0],ctrl[-1])>0,'positivity not established')
    data=[lower(v,scale<<(len(ctrl)-1),depth+1) for v in split(ctrl)]
    return min(t[0] for t in data),sum(t[1] for t in data)


def certify_difference(row,bits):
    # Lower bound sum_{k>=1} row[k] (1-T_k(x))/(1-x) on [-1,1].
    n=min(TRUNC,len(row)-1)-1
    check(n>=0,'empty coefficients')
    L=lcm(*(comb(n,k) for k in range(n+1)))
    tail=sum(min(v[0],0)*k*k for k,v in enumerate(row) if k>n+1)
    B=[L*tail]*(n+1)
    for k in range(1,n+2):
        a=quotient(k)
        for j in range(n+1):
            w=sum(v*comb(j,m)*(L//comb(n,m)) for m,v in enumerate(a) if m<=j)
            B[j]+=min(w*row[k][0],w*row[k][1])
    value,pieces=lower(B,L<<bits)
    return dict(lower=str(value),pieces=pieces,tail_lower=str(F(tail,1<<bits)),
                bernstein=B,scale=L<<bits)


def rootup(x):
    check(x>=0,'square root')
    unit=1<<152
    m=(x.numerator*unit*unit+x.denominator-1)//x.denominator
    return F(isqrt(m-1)+1 if m else 0,unit)


def interpolation(row):
    # A simple rational upper bound on pi obtained from Machin's identity.
    def series(n,k):
        return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k+1))
    pi=16*series(5,12)-4*series(239,3)
    curvature=sum(k*k*max(abs(a),abs(b)) for k,(a,b) in enumerate(row))
    return pi*pi*curvature/(2*8192**2*S)


def solve(polys,reduction):
    check(polys['bits']==BITS and polys['inner']==reduction['inner']['sha256'],'reduction link')
    D=polys['D']
    Y=polys['Y']
    check(len(Y)==6 and all(len(r)==82 and all(type(l) is int and type(h) is int and l<=h
          for l,h in r) for r in [D,*Y]),'polynomial shape')
    check(reduction['inner']['max_local_192']==reduction['forward']['max_local_192'],'local bounds')
    D1=total(D)
    d=F(D1[0],S)
    mark=certify_difference(list(map(negate,D)),BITS)
    fee=interpolation(D)
    check(d-fee>F('1300.38'),'deflated minimum')
    proof=dict(minimum=str(d),D_mark=mark,interpolation_cost=str(fee),
               deflated=str(d-fee),channels=[])
    gains=dict(reduction['scalars'])
    for k in ('causal','observation','endpoint'):
        gains[k]=reduction['forward'][k]
    g=[]
    for j,row in enumerate(Y):
        Y1=total(row)
        check(Y1[0]>0,'positive endpoint')
        a=[sub(mul(D1,y),mul(Y1,x)) for x,y in zip(D,row,strict=True)]
        m=certify_difference(a,2*BITS)
        local=rootup(F(reduction['inner']['max_local_192'][j],2**192))
        y=F(Y1[1],S)
        peak=rootup(y/d)+local
        charge=interpolation(row)
        old=rootup((y+charge)/(d-fee))+local
        check(peak<=old<F(TWISTED[j]),('twisted gain',j,float(peak),float(old)))
        check(F(gains['causal'][j//2][j%2])<F(CAUSAL[j]),('causal gain',j))
        proof['channels'].append(dict(mark=m,Y1=str(y),local=str(local),
                                      interpolation_cost=str(charge),inflated_gain=str(old)))
        g.append(str(peak))
        print(j,float(peak),float(old),'subintervals',m['pieces'],'margin',float(F(m['lower'])))
    gains['twisted']=[g[i:i+2] for i in range(0,6,2)]
    return proof,gains


def run(out):
    def read(k):
        return json.loads((out/k).read_text())
    proof,gains=solve(read('polys.json'),read('reduction.json'))
    proof['inputs']={k:sha256((out/k).read_bytes()).hexdigest() for k in ('polys.json','reduction.json')}
    for name,record in [('circle.json',proof),('gains.json',gains)]:
        (out/name).write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',required=True,type=Path)
    run(**vars(parser.parse_args()))
