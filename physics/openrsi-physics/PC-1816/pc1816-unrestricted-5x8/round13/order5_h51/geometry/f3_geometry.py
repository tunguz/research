"""Finite Fourier geometry for H51. All enclosures use integer interval endpoints."""
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

S = 1 << 100

class Interval:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
    def __add__(a,b):
        return Interval(a.lo+b.lo, a.hi+b.hi)
    def __neg__(a):
        return Interval(-a.hi,-a.lo)
    def __sub__(a,b):
        return a + -b
    def __mul__(a,b):
        ends=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return Interval(min(ends)//S,-((-max(ends))//S))
    def __truediv__(a,b):
        if b.lo <= 0 <= b.hi:
            raise ValueError("uncertain pivot")
        return a * Interval(S*S//b.hi,-((-S*S)//b.lo))
    def sqrt(a):
        return Interval(isqrt(a.lo*S),isqrt(a.hi*S)+1)

def num(x): return Interval(x*S,x*S)
zero,one = num(0),num(1)
Z=(zero,zero)
O=(one,zero)
def conj(z): return z[0],-z[1]
def plus(z,w): return z[0]+w[0],z[1]+w[1]
def sub(z,w): return z[0]-w[0],z[1]-w[1]
def mul(z,w): return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]
def inner(v,w):
    r=Z
    for a,b in zip(v,w):
        r=plus(r,mul(conj(a),b))
    return r
def scale(z,v): return tuple(mul(z,q) for q in v)
def perp(v,w):
    return tuple(conj(sub(mul(v[i],w[j]),mul(v[j],w[i]))) for i,j in ((1,2),(2,0),(0,1)))
def outer(v):
    # Hermitian coordinates (diagonal followed by Re and Im of the upper entries).
    n=inner(v,v)[0]
    assert n.lo>0
    d=[mul(a,conj(a))[0]/n for a in v]
    for i,j in combinations(range(3),2):
        d.extend(x/n for x in mul(v[i],conj(v[j])))
    return d

def coordinates():
    five=num(5).sqrt()
    c=(five-one)/num(4)
    z5=(c,(one-c*c).sqrt())
    omega=(-one/num(2),num(3).sqrt()/num(2))
    z=mul(mul(z5,z5),conj(omega))
    powers=[O]
    for _ in range(14): powers.append(mul(powers[-1],z))
    axes=[tuple(O if i==j else Z for j in range(3)) for i in range(3)]
    rays=axes+[(O,powers[j],powers[(2*j)%15]) for j in range(15)]
    return rays

# Projected plane vectors in a stable projective coordinate. The second basis
# vector has the same length as the first; unnormalized algebraic vectors suffice.
@lru_cache(None)
def geometry(point="F3"):
    rays=coordinates() if point=="F3" else real5_coordinates()
    pairs=list(combinations(range(18),2))
    lines=[perp(rays[i],rays[j]) for i,j in pairs]
    plane_bases=[]
    axes=rays[:3]
    for i,r in enumerate(rays):
        p=perp(r,axes[1 if i==0 else 0])
        q=perp(r,p)
        q=scale((one/inner(r,r)[0].sqrt(),zero),q)
        plane_bases.append((p,q))
    return rays,pairs,lines,plane_bases

# Small finite sample of certified rank-one effects in each shared plane.
COEFF=[(1,0,0),(0,1,0)]
for d in [1,2]:
    for a,b in product(range(-2,3),repeat=2):
        if (a,b)!=(0,0) and (d,a,b) not in COEFF:
            COEFF.append((d,a,b))

@lru_cache(None)
def columns(point="F3"):
    _,_,lines,pbases=geometry(point)
    out=[outer(v) for v in lines]
    for p,q in pbases:
        for d,a,b in COEFF:
            u=scale((num(d),zero),p)
            v=scale((num(a),num(b)),q)
            out.append(outer(tuple(plus(x,y) for x,y in zip(u,v))))
    return out

def word_rays(point="F3"):
    # Word order is lexicographic in the archived F3 basis and outcome order.
    bases=[[0,1,2]]+[[3+(3*k+5*a)%15 for a in range(3)] for k in range(5)]
    if point=="H0":bases=[[0,1,2]]+[[3+3*k+a for a in range(3)] for k in range(5)]
    return list(product(*bases))

@lru_cache(None)
def actions(point="F3"):
    words=word_rays(point)
    ids={frozenset(w):i for i,w in enumerate(words)}
    maps=[]
    if point=="H0":
        for shift,sign in product(range(5),(1,-1)):
            rm=[0,1,2]+[3+3*((shift+sign*k)%5)+j for k in range(5) for j in range(3)]
            maps.append([ids[frozenset(rm[r] for r in w)] for w in words])
        return maps
    for shift,sgn,flip in product(range(15),(1,-1),(0,1)):
        raymap=([2,1,0] if flip else [0,1,2])+[3+(shift+sgn*j)%15 for j in range(15)]
        maps.append([ids[frozenset(raymap[r] for r in w)] for w in words])
    return maps

def orbits(point="F3"):
    maps=actions(point)
    unseen=set(combinations(range(729),2))
    # Diagonals also certify viability.
    unseen.update((v,v) for v in range(729))
    while unseen:
        a,b=next(iter(unseen))
        orb={tuple(sorted((m[a],m[b]))) for m in maps}
        unseen.difference_update(orb)
        yield min(orb),orb

@lru_cache(None)
def word_masks(point="F3"):
    words=word_rays(point)
    pairs=geometry(point)[1]
    return [(sum(1<<i for i,(a,b) in enumerate(pairs) if a in w or b in w),
             sum(1<<a for a in w)) for w in words]

def bits(m):
    while m:
        t=m & -m
        yield t.bit_length()-1
        m-=t

def eligible(a,b,point="F3"):
    p,q=word_masks(point)[a]; r,s=word_masks(point)[b]
    return list(bits(p&r)),list(bits(q&s))

def all_columns(lines,planes):
    return lines+[153+len(COEFF)*j+k for j in planes for k in range(len(COEFF))]

# H0 is the rational signed real orthogonal matrix from the R11 scan.
H0_ROWS=((1,2,2),(2,1,-2),(2,-2,1))
H0_WEIGHTS=(30794192,38511493,30694315)
def real5_coordinates():
    c=(num(5).sqrt()-one)/num(4)
    z=(c,(one-c*c).sqrt())
    powers=[O]
    for _ in range(4):powers.append(mul(powers[-1],z))
    axes=[tuple(O if i==j else Z for j in range(3)) for i in range(3)]
    return axes+[tuple(mul((num(H0_ROWS[r][j]),zero),powers[(r*k)%5]) for r in range(3))
                 for k in range(5) for j in range(3)]

def target(point):
    return [1,1,1,0,0,0,0,0,0] if point=="F3" else [*H0_WEIGHTS,0,0,0,0,0,0]
