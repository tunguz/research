"""Determinant, adjugate and numerator enclosures by algebraic coefficient operations."""
import argparse
from pathlib import Path
from fractions import Fraction as F

from flint import arb, arb_mat, fmpz_mat, ctx

from basis import (N,BITS,GRID,POLY,eye,interval,cap,ball,check,digest,write,read,
                   parameters,floor)
from reduce_blocks import fetch


def correlation(a,b,n=N):
    """Real part of sum a_j u^j times sum b_i u^-i, on |u|=1."""
    c=[arb(0) for _ in range(n+1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[abs(i-j)]+=x*y
    return c


def frobenius(M):
    return (M.transpose()*M).trace().upper().sqrt().upper()


def central(M,K=160):
    """Exact dyadic center and its perturbation in operator norm."""
    n=M.nrows()
    nums=[floor(t.mid(),K) for t in M.entries()]
    center=arb_mat(n,n,[arb((x,-K)) for x in nums])
    delta=frobenius(M-center)
    # det(uI+M0) = 2^(-Kn) det(2^K u I + 2^K M0).
    c=fmpz_mat(n,n,[-v for v in nums]).charpoly().coeffs()
    check(len(c)==n+1 and c[-1]==1,'characteristic polynomial')
    with ctx.workprec(max(1024,12*n+K)):
        p=[arb((int(v),-K*(n-i))) for i,v in enumerate(c)]
        I=eye(n)
        adj=[I]
        for j in reversed(range(1,n)):
            adj.append(I*p[j]-center*adj[-1])
        adj.reverse()
        check((center*adj[0]).overlaps(I*p[0]),'constant adjugate coefficient')
        check(all(A.trace().overlaps((i+1)*p[i+1]) for i,A in enumerate(adj)),'Jacobi identity')
    # Round to working precision by arithmetic, enclosing all high-precision balls.
    return [t+arb(0) for t in p],[A*arb(1) for A in adj],delta


def certify(M):
    p,adj,delta=central(M)
    n=M.nrows()
    d=correlation(p,p,n)
    # For these matrices the first harmonic dominates any adverse higher harmonics.
    # For other test problems the simpler reverse triangle bound may suffice.
    slope=-d[1]-sum(k*k*max(arb(0),d[k].upper()) for k in range(2,n+1))
    low=sum(d).lower() if slope>0 else (d[0]-sum(abs(v) for v in d[1:])).lower()
    check(low>0,'uncertified central determinant')
    R=sum(frobenius(A) for A in adj).upper()
    e=(R*delta/low.sqrt()).upper()
    check(e<1,'Neumann separation')
    # Geometric majorant of the nonconstant part of det(I+R_u).
    # Use n*e*(1+e)^(n-1) to avoid subtraction of nearby numbers.
    mu=(n*e*(1+e)**(n-1)).upper()
    check(mu<1,'determinant perturbation')
    p_error=(mu*sum(abs(v) for v in p)).upper()
    a_error=(R*(mu+e)/(1-e)).upper()
    fuzz=arb_mat(n,n,[arb(0,a_error)]*(n*n))
    record=dict(delta=cap(delta),central_D_lower=str(F(floor(low),1<<GRID)),
                adj_sum=cap(R),inverse_correction=cap(e),
                determinant_cost=cap(p_error),adjugate_cost=cap(a_error))
    return [v+arb(0,p_error) for v in p[:-1]]+[arb(1)],[A+fuzz for A in adj],record


def polynomial_pair(p,T,D,H,X,O,C,flat):
    # T_j is the coefficient of pV at u^j. The Gram entries are real.
    n=len(T)
    traces=[(X*A).trace() for A in T]
    mixed=correlation(traces,p,n)
    weighted=arb_mat([(O*A*C).entries() for A in T])
    dot=weighted*flat
    quad=[arb(0) for _ in range(n+1)]
    for i in range(n):
        for j in range(n):
            quad[abs(i-j)]+=dot[i,j]
    return [d*H-2*m+v for d,m,v in zip(D,mixed,quad,strict=True)]


def run(out):
    ctx.prec=BITS
    ctx.threads=1
    reduction=read(out/'reduction.json')
    path=out/'inner.json'
    check(digest(path)==reduction['inner']['sha256'],'wrong covariance data')
    data=read(path)
    k=parameters()['q_inner']*10/9
    M=fetch(data['F'])*k
    p,A,record=certify(M)
    print('polynomial',record,flush=True)
    T=[a*k for a in A]
    flat=arb_mat([t.entries() for t in T]).transpose()
    D=correlation(p,p)
    Y=[]
    for i in range(6):
        H=ball(data['H'][i])
        X,O,C=fetch(data['X'][i]),fetch(data['O'][i//2]),fetch(data['C'][i%2])
        row=polynomial_pair(p,T,D,H,X,O,C,flat)
        check(sum(row)>0,'positive endpoint radicand')
        print('channel',i,'endpoint ratio',sum(row)/sum(D),flush=True)
        Y.append(row)
    def encode(row):
        return [interval(v,POLY) for v in row]
    write(out/'polys.json',dict(p=encode(p),D=encode(D),Y=list(map(encode,Y)),
                                bits=POLY,certificate=record,inner=digest(path)))


if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--out',required=True,type=Path)
    run(**vars(arg.parse_args()))
