"""All real phases on a closed radial mesh by exact bounded signed matrix products."""
from functools import lru_cache
from math import isqrt
import numpy as np

from laurent import require, radial

# Q is divisible by 10^7 and by 2^120, so all quartic panel nodes are exact.
Q=78125<<120
P=1<<30


def ceil(a,b):
    require(b>0,'denominator')
    return -((-a)//b)


@lru_cache(None)
def roots(n):
    require(2<=n<=16384 and n&(n-1)==0,'angular count')
    if n==2:
        return ((Q,Q),(0,0),(-Q,-Q))
    half=[(isqrt((Q+a)*Q//2),isqrt((Q+b)*Q//2)+1) for a,b in roots(n//2)[1:-1]]
    return ((Q,Q),*half,(0,0),*((-b,-a) for a,b in reversed(half)),(-Q,-Q))


def samples(n,temporal):
    enclosures=roots(n)
    mid=[((a+b)*P+Q)//(2*Q) for a,b in enclosures]
    err=max(max(c*Q-a*P,b*P-c*Q) for c,(a,b) in zip(mid,enclosures,strict=True))
    require(err<=Q and max(map(abs,mid))<=P,'root rounding')
    wave=np.array(mid+mid[-2:0:-1],dtype=np.int64)
    i=np.arange(n+1,dtype=np.int64)[:,None]
    if temporal:
        jk=i*np.arange(35,dtype=np.int64)
        index=np.concatenate([jk,n//2-jk[:,1:]],axis=1)
    else:
        index=i*np.arange(61,dtype=np.int64)
    return wave[index%(2*n)]


def cells(a,bits,rx,ty):
    nr,nt=len(rx)-1,len(ty)-1
    require(len(a)==61 and all(len(row)==69 for row in a),'matrix dimension')
    d=1<<bits
    quant=[[(x*P+d//2)//d for x in row] for row in a]
    mass=sum(abs(x) for row in quant for x in row)
    err=sum(abs(x*P-y*d) for q,row in zip(quant,a,strict=True)
            for x,y in zip(row,q,strict=True))
    require(P*(mass+69)<1<<62,'dot product would overflow')
    r=rx @ np.array(quant,dtype=np.int64)
    r=r//P
    require(max(map(int,np.sum(np.abs(r),axis=1)))<=mass+69,'radial reduction')
    y=ty.T
    maxima=[]
    for start in range(0,nr+1,128):
        maxima.extend(np.max(np.abs(r[start:start+128] @ y),axis=1).tolist())
    jr=sum(i*i*abs(x) for i,row in enumerate(a) for x in row)
    kt=sum((1+(k-1)%34)**2*abs(x) for row in a for k,x in enumerate(row) if k)
    # Two angular chord errors, pi^2 < 10. Coefficient, basis, and 69 row floors.
    fee=ceil(err*Q,P*d)+ceil(2*mass*Q,P*P)+ceil(69*Q,P)
    fee+=ceil(10*Q*jr,8*d*nr*nr)+ceil(10*Q*kt,8*d*nt*nt)
    return [fee+ceil(max(x,y)*Q,P*P) for x,y in zip(maxima,maxima[1:])],fee


def bound(raw,nr,nt):
    rx=samples(nr,False)
    ty=samples(nt,True)
    Q0,q,k,a=raw
    rows=[]
    fees=[]
    for f,bits in [(Q0,64),(q,64),(k,64),(radial(Q0),66)]:
        values,err=cells(f,bits,rx,ty)
        rows.append(values)
        fees.append(err)
    limits=[x*Q//100 for x in (19,35,51,52)]
    caps=list(map(max,rows))
    require(all(0<x<y for x,y in zip(caps,limits,strict=True)),'global field bounds')
    return list(zip(*rows,strict=True)),dict(nr=nr,nt=nt,upper=caps,charges=fees,
                                           order=['Q','q','k','dQ'])
