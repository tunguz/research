"""Exact two-plane certificate for a repeated eigenray of the marginal."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, lcm

TICKS = 64
SQRT_SCALE = 2**20


def sqrt_floor(q):
    return F(isqrt(q.numerator*SQRT_SCALE**2//q.denominator), SQRT_SCALE)


def directions(k):
    return [v for v in product(range(-k,k+1),range(-k,k+1),range(k+1))
            if max(map(abs,v)) == k]


def cube_cells(divisions):
    n = divisions
    for fixed,i,j in ((0,1,2),(1,2,0),(2,0,1)):
        for a,b in product(range(-n,n,2), repeat=2):
            corners = []
            for s,t in product((0,2), repeat=2):
                v = [0,0,0]
                v[fixed],v[i],v[j] = n,a+s,b+t
                corners.append((v, sum(x*x for x in v)))
            yield corners


@lru_cache(None)
def atlas(k, divisions):
    cells = list(cube_cells(divisions))
    full = (1 << len(cells))-1
    rows = []
    for x,y,z in directions(k):
        by_level = [0]*(1+TICKS*z)
        for j,corners in enumerate(cells):
            values = [(x*a+y*b+z*c, norm) for (a,b,c),norm in corners]
            if min(v for v,_ in values)*max(v for v,_ in values) <= 0:
                level = 0
            else:
                level = min(TICKS*z, *(isqrt(v*v*TICKS**2//norm) for v,norm in values))
            by_level[level] |= 1<<j
        for level in range(len(by_level)-1,0,-1):
            by_level[level-1] |= by_level[level]
        if by_level[0] != full:
            raise ArithmeticError('missing cube patch')
        rows.append((x,z,x*x+y*y+z*z,by_level))
    return full, rows


def slope_intercept(slope, intercept):
    den = lcm(slope.denominator, intercept.denominator)
    return int(slope*den), int(intercept*den), den


def coherent(r,R,p,P,scale,k,divisions):
    # Upper support of the simple Bloch eigenvector throughout the tilt cell.
    endpoints = (4*p*(1-p), 4*P*(1-P))
    low = sqrt_floor(min(endpoints))
    high = F(1) if p<=F(1,2)<=P else min(F(1),sqrt_floor(max(endpoints))+F(1,SQRT_SCALE))
    vertical = 1-2*p
    full,rows = atlas(k,divisions)
    masks = set()
    # Reflection in the real plane swaps y and -y, so share the trace threshold.
    thresholds = {}
    for x,z,norm,caps in rows:
        key = x,z,norm
        if key not in thresholds:
            dot = z*vertical + x*(high if x>0 else low)
            gap = (1-r if dot>0 else 1-R)*dot
            gap2 = (1-r*r if dot>0 else 1-R*R)*dot
            u,i,du = slope_intercept((1+r)/TICKS, gap)
            v,j,dv = slope_intercept((1+r*r)/TICKS, gap2)
            a = scale.numerator*R.denominator*TICKS**2
            b = scale.denominator*R.numerator*du*dv
            width = norm*TICKS**2
            def violates(t):
                f,g = u*t-i,v*t-j
                return f>0 and g>0 and a*f*g > b*(width-t*t)
            hi = len(caps)-1
            if not violates(hi):
                thresholds[key] = None
            else:
                lo = -1
                while hi-lo>1:
                    mid = (lo+hi)//2
                    if violates(mid):
                        hi = mid
                    else:
                        lo = mid
                thresholds[key] = hi
        level = thresholds[key]
        if level is not None:
            mask = caps[level]
            if mask == full:
                return True
            if mask:
                masks.add(mask)
    # The same witness must pass both old axes. Check this for every pair of cells.
    large = []
    for mask in sorted(masks, key=lambda v: bin(v).count("1"), reverse=True):
        if all(mask & m != mask for m in large):
            large.append(mask)
    for i in range(full.bit_length()):
        union = 0
        bit = 1<<i
        for mask in large:
            if mask & bit:
                union |= mask
                if union == full:
                    break
        else:
            return False
    return True


def clean(R,p,s):
    det = s*s*R
    b = det/4
    first = 1-b*s*(1-p*(1-R))
    second = 1-b*s*s*(1-p*(1-R*R))
    return det<2 and min(first,second)>0 and first*second>det*b


def certificate(r,R,p,P,k,N,least):
    low,high = 256,2049
    if not clean(R,p,F(low,256)):
        raise ArithmeticError('unit scale')
    while high-low>1:
        m = (low+high)//2
        if clean(R,p,F(m,256)):
            low=m
        else:
            high=m
    s=F(low,256)
    if least:
        s=max(s,1/R)
    if 41*s >= 59*(1+s*R) or R <= F(5,59):
        return 'spectral bound'
    # J=diag(1,1,-1). Divide the trace product by the squared scale.
    t = s*(1-R)*(1-2*P)-1
    g = (1-R*R)*(1-2*P)-1/s**2
    if min(t,g)>0 and t*g>R:
        return 'diagonal'
    # The three zones give a unit witness direction with threshold t=1/2.
    t,g = 3*r-1,3*r*r-1
    if min(t,g)>0 and s*t*g > 3*R:
        return 'three zones'
    # A traceless planar form has negative expectation -L on the simple eigenray.
    score = F(1) if p>=F(1,2) else min(4*p*(1-p),4*P*(1-P))
    if s*(1-R)**2*(1+r)*score>R:
        return 'traceless'
    for coupling in (F(0),F(1,8),F(1,4),F(3,8),F(1,2)):
        vertical = (1-2*P)*(1-R if 2*P<=1 else 1-r)
        vertical2 = (1-2*P)*(1-R*R if 2*P<=1 else 1-r*r)
        horizontal = sqrt_floor(min(4*p*(1-p),4*P*(1-P)))
        first = vertical+coupling*(1-R)*horizontal-coupling**2*(1-(1-R)*p)
        second = vertical2+coupling*(1-R*R)*horizontal-coupling**2*(1-(1-R*R)*p)
        t,g = s*first-1,second-1/s**2
        if min(t,g)>0 and t*g>R*(1-coupling**2):
            return 'three-dimensional form'
        cost = 1+coupling**2
        t = s*(vertical+coupling*(1-R)*horizontal)-cost
        g = vertical2+coupling*(1-R*R)*horizontal-cost/s**2
        if min(t,g)>0 and t*g>R*cost:
            return 'balanced companion form'
    if coherent(r,R,p,P,s,k,N):
        return 'two companion axes'
    if max(R-r,P-p)<=F(1,16) and coherent(r,R,p,P,s,10,20):
        return 'finer companion axes'
    return None


def cover(r,R,p,P,least=False,depth=0):
    leaf = certificate(r,R,p,P,6,12,least)
    if leaf:
        return Counter({leaf:1})
    if depth>=20:
        raise ValueError(('unresolved',r,R,p,P))
    if R-r>=P-p:
        q=(r+R)/2
        children=((r,q,p,P),(q,R,p,P))
    else:
        q=(p+P)/2
        children=((r,R,p,q),(r,R,q,P))
    result=Counter()
    for args in children:
        result.update(cover(*args,least,depth+1))
    return result


if __name__ == '__main__':
    for label,box in (
            ('p >= 1/4',(F(0),F(1),F(1,4),F(1))),
            ('r <= 7/30',(F(0),F(7,30),F(0),F(1,4))),
            ('r >= 8/9',(F(8,9),F(1),F(0),F(1,4)))):
        counts=cover(*box)
        print(label, sum(counts.values()), 'closed leaves', dict(counts), flush=True)
    counts=cover(F(7,30),F(3,8),F(0),F(1,4),least=True)
    print('least eigenray, r <= 3/8',sum(counts.values()),'additional closed leaves',dict(counts))
