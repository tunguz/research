"""Outer spectral bounds for perpendicular type 3, by a dyadic cover.

All cell coordinates have common denominator N. Capital letters give
upper bounds, except for N itself and the unscaled squared entries.
The population of w is 1. The two other populations are ordered x >= y.
"""
from collections import Counter
from math import isqrt

N = 2**32


def up(a,b):
    return -(-a//b)


def sq_upper(x):
    return isqrt(x)+1


def coupling(x, X, Y, c):
    # Upper bound on |G_iw|^2 in units of N^2.
    f = 21*Y*N - 25*x*x - 10*c*c
    if f <= 0:
        return -1
    cap = up(f,125)
    if 25*x >= 11*N:
        cap = min(cap,max(up(X*X,25),up(f,225)))
    return min(cap,up(X*Y*N,4*(N+x)+Y))


def bound(box):
    s,S,d,D,c,C=box
    # d=(x-y)/2, c=|G_uv|. All endpoints are inclusive.
    if 17*S <= 16*N or 2*s >= 3*N:
        return 'sum'
    if s%2 or S%2:
        raise ArithmeticError("sum endpoints must halve exactly")
    x, X = s//2+d, min(3*N//4,S//2+D)
    y, Y = s//2-D, min(3*N//4,S//2-d)
    if x >= 3*N//4 or 25*x*x+10*c*c >= 21*Y*N:
        return 'population'
    P = S*S//4-d*d-c*c
    if P*N < 4*s*c*c:
        return 'pair'
    # L is an upper bound from the weighted ellipsoid.
    L = up(17*S+sq_upper(289*S*S-1152*c*c),32)
    if L <= N:
        return 'ellipsoid'
    t,T=isqrt(d*d+c*c),sq_upper(D*D+C*C)
    v,V=s//2-T,S//2-t
    Z=S//2+T
    H,J=coupling(x,X,Y,c),coupling(y,Y,X,c)
    if min(H,J)<0:
        return 'population'
    # Upper bound Q on the sum of squared couplings.
    Q = min(H+J,(L-N)*(L-y), (L-N)*(L-x)+up(2*D*J,L-Y),up(P*N,2*N+2*s-Z))
    if 2*y>Z:
        Q=min(Q,up(P*N-4*s*c*c,2*y-Z))
    # From the two scalar 2 by 2 compressions.
    lo = (N+v-sq_upper((N-v)**2+4*Q))//2
    hi = min(up(N+Z+sq_upper((N-Z)**2+4*Q),2), S+up(sq_upper(P),8))
    # Lower targets combine the spectral floor and the first gap.
    l = max(up(3*(N+S),25),min(Z-(N+s)//4,up(3*(N+S)-4*N,8)))
    if lo <= l:
        # Sharpen the minimum eigenvalue bound by an upper bound on F - l*Q.
        z = s//2+t
        if v<=l:
            return None
        cost = (Y-l)*H+(X-l)*J+2*C*sq_upper(H*J)
        for a in (1,2,3,4,5,6,8,10,14,20):
            b=up(4*C,a)
            cost=min(cost, (X-l+b)*Q + max(0,up(a*C,4)-b-2*d)*H)
        if (v-l)*(z-l)*(N-l)<=cost:
            return None
    if 50*hi>=27*(N+s):
        return None
    if 12*Z>=5*(N+s):
        return None
    # If lambda_3 < 8/15, ordering already implies both remaining cuts.
    if 15*hi>=8*(N+s) and 30*(V+hi)>=23*(N+s):
        return None
    if 10*(V+2*hi)>=13*(N+s) and 15*hi>=8*(N+s):
        return None
    return 'spectrum'


def main():
    # Begin with a box containing every surviving triple.
    stack=[(15*N//16,3*N//2,0,N//8,0,3*N//8)]
    counts=Counter()
    finest=N
    while stack:
        b=stack.pop()
        result=bound(b)
        if result:
            counts[result]+=1
            finest=min(finest,*[b[i+1]-b[i] for i in (0,2,4)])
            continue
        i=max((0,2,4),key=lambda j:b[j+1]-b[j])
        if b[i+1]-b[i]<=N//65536:
            raise ArithmeticError(("uncovered",b))
        mid=(b[i+1]+b[i])//2
        stack.extend(((*b[:i+1],mid,*b[i+2:]), (*b[:i],mid,*b[i+1:])))
    print('PASS 3/25 < lambda1 < 3/10, 7/30 < lambda2 < 5/12, 2/5 < lambda3 < 27/50')
    print('PASS lambda2-lambda1 < 1/4, lambda3-lambda2 < 3/10')
    print('PASS',sum(counts.values()), 'spectral boxes, finest side',finest,'/',N,dict(counts))


if __name__=='__main__':
    main()
