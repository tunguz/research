"""Exact two-plane and fifth-outcome replay for the tilted (5,6,10) marginal."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, isqrt, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def sqrt_upper(q):
    den = 10**7
    return F(isqrt(q.numerator*den**2 // q.denominator)+1,den)


def forms(s,r,t):
    """Admissible forms for upper slope bounds r <= s and t (other plane)."""
    yield s*s,t*t,F(0)
    if r<s:
        for j in (16,8,12,4,14,10,6,2,1):
            z=j*(s-r)/32
            a=max(r*r+2*r*z,s*s-2*s*z)
            yield a,t*t*(1+z*z/a),z


def coordinates(p):
    w = 1-F(2,5)*p
    return (F(3,5)+F(2,5)*p)/w, F(1,2)/w, F(4,25)*p*(1-p)/w**2, F(3,5)/w**2, F(3,10)/w**3


def root_bounds(q):
    denominator = 10**8
    lower = isqrt(q.numerator*denominator**2 // q.denominator)
    return F(lower,denominator), F(lower+1,denominator)


def slope_groups(a, A, B, n, groups, coherent, E, h2, determinant):
    """Enumerate the two slope bins; discard dominated widths at each group."""
    critical = a*a/B
    if coherent:
        z = sqrt_upper(critical)
        critical = max(0,a-2*E*z)*max(0,a*a-2*E*(A+1)*z)/(a*B)
    p, h = (F(999999,1000000)*critical).as_integer_ratio()
    n2 = n*n
    e = E if coherent else 0
    # The two trace lower bounds for b=rs, multiplied by n².
    def coefficients(c0,c1,c2):
        den = lcm(c0.denominator,c1.denominator,c2.denominator)
        return tuple(int(v*den) for v in (c0,c1,c2))+(den,)
    c0,c1,c2,d1 = coefficients(a*n2,F(-1),-e*n)
    z0,z1,z2,d2 = coefficients(a*a*n2,-(1+E*E),-e*n*(A+1))
    bound = A*B*n2*d1*d2/4
    top,bot = (4*a*(a*a+h2)/(determinant*n2)).as_integer_ratio()
    rows = []
    for g in range(groups):
        first,past = g*n//groups,(g+1)*n//groups
        widest = 0
        for j in reversed(range(first,n)):
            if (2*p>=h and 4*p*j*j>h*n2) or 4*p*j*j>h*(n2+j*j):
                continue
            for i in range(first,min(j+1,past)):
                # A common sign makes the coupling nonpositive on the real axis.
                if coherent and top*(i*j)**2>bot*(i*i+j*j):
                    continue
                rs,gap = (i+1)*(j+1), j+1-i
                t,s = c0+c1*rs+c2*gap,z0+z1*rs+z2*gap
                if min(t,s)>0 and t*s*bound.denominator>(i+j+2)**2*bound.numerator:
                    continue
                if 4*p>=h and 4*p*j*j>=h*n2:
                    q = (2*(i+1)**2+n2)*h-4*p*n2
                    if q<=0 or q*q*j*j<=n2*(4*p*n2-h*j*j)*(4*p*j*j-h*n2):
                        continue
                break
            else:
                continue
            width = min(F((i+j)*(i*j+n2),4*n*i*j),F(2*n2+i*i,4*i*n)) if i else F(1000)
            if width>widest:
                rows.append((F(j+1,n),F(past,n),F(first,n),width))
                widest = width
    return rows


def slope_bounds(lo,hi,n,groups):
    x,y,h2,k,D = coordinates(lo)
    X,Y,H2,kmax,Dmax = coordinates(hi)
    h,H = root_bounds(h2)[0],root_bounds(H2)[1]
    us = slope_groups(x,X,Y,n,groups,True,H,h2,Dmax)
    vs = slope_groups(y,Y,X,n,groups,False,H,h2,Dmax)
    # At a violating radius >=1/sqrt(2) the larger slope is <=1/(2 radius).
    cap = F(1)
    for i in range(101):
        r = F(707107+i*500,10**6)
        t,s = x-2*H*r, x*x+h2-2*(X+1)*H*r
        if min(t,s)>0 and t*s>Dmax*r*r:
            cap=min(cap,1/(2*r))

    # At height z >= 1024 the pure off-diagonal inequality already fails.
    if not (h>F(3,100) and X+H2<F(7,10) and Dmax<F(2,5)
            and 4*h*(1024*h-32*(X+H2))>Dmax):
        raise ArithmeticError('height bound failed')
    heights = tuple(F(a,b) for a,b in ((1,1),(5,4),(3,2),(7,4),(2,1),(5,2),
                                        (3,1),(4,1),(6,1),(8,1),(12,1),(16,1),(24,1)))
    def summed(a,b,z,c):
        t = 1-a*X-b*Y-2*H*z*c
        s = 1-a*X**2-b*Y**2+(1-a)*(h2 if a<=1 else H2)-2*H*(1+X)*z*c
        return min(t,s)>0 and t*s>max(0,a+b+z*z-a*b)*Dmax

    rows = set()
    for (s,rs,slo,L),(t,rt,tlo,M) in product(us,vs):
        if slo>cap or min(slo,tlo)>=F(9,10):
            continue
        s=min(s,cap)
        choices=[(a,b,z,1) for a,b,z in forms(s,min(rs,s),t)]
        choices.extend((b,a,z,0) for a,b,z in forms(t,rt,s) if z)
        if any(summed(*row) for row in choices):
            continue
        height = F(1024)
        for j in heights:
            if any(max(a,1/j**2+2*z/j)*X+max(b,1/j**2+2*z/j)*Y+2*H*z*c<1
                   for a,b,z,c in choices+[(1,1,0,0)]):
                height=j*j
                break
        rows.add((L,M,height))
    used = []
    for L,M,height in sorted(rows,reverse=True):
        if all(M>m or height>v for _,m,v in used):
            used.append((L,M,height))
    return [(x,X),(y,Y),(h,H),(k,kmax),(D,Dmax)],used


SCALE = 2**26


class Interval:
    """Integer endpoints in units of 1/SCALE, outward rounded."""
    __slots__=('lo','hi')

    def __init__(self,lo,hi):
        self.lo,self.hi=lo,hi

    def __add__(a,b):
        return Interval(a.lo+b.lo,a.hi+b.hi)

    def __sub__(a,b):
        return Interval(a.lo-b.hi,a.hi-b.lo)

    def __mul__(a,b):
        values=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return Interval(min(values)//SCALE,-(-max(values)//SCALE))

    def square(a):
        lower=0 if a.lo<=0<=a.hi else min(a.lo*a.lo,a.hi*a.hi)//SCALE
        return Interval(lower,-(-max(a.lo*a.lo,a.hi*a.hi)//SCALE))

    def sqrt(a):
        if a.hi<0:
            raise ArithmeticError('negative radicand')
        return Interval(isqrt(max(0,a.lo)*SCALE),isqrt(a.hi*SCALE)+1)

    def halves(a):
        mid=(a.lo+a.hi)//2
        return Interval(a.lo,mid),Interval(mid,a.hi)


def outward(lo,hi):
    return Interval(floor(SCALE*lo),ceil(SCALE*hi))


def check_fifth(coords,row,plane):
    x,y,h,k,D,L,M,height,d,e = [outward(a,b) for a,b in coords+[(v,v) for v in (*row,*plane)]]
    half,one,two = (outward(v,v) for v in (F(1,2),1,2))
    bmax=height.sqrt().hi
    stack=[(Interval(0,SCALE),Interval(0,height.hi),Interval(-bmax,bmax),0)]
    visits=0
    while stack:
        t,z,b,depth=stack.pop()
        visits+=1
        threshold=half+d*(t-half)+e*b
        z=Interval(max(z.lo,threshold.lo),z.hi)
        if z.lo>z.hi or b.square().lo>(t*z).hi:
            continue
        v=one-t
        if (y.square()*v).lo>(M.square()*k*t).hi:
            continue
        if (y.square()*v*(x*t+z+two*h*b)).lo>((M*k).square()*t.square()).hi:
            continue
        p=x.square()*t+h.square()*z+two*x*h*b
        q=h.square()*t+z+two*h*b
        if p.hi<0 or q.hi<0:
            continue
        p.lo=max(p.lo,0)
        q.lo=max(q.lo,0)
        dot=h*(x*t+z)+(x+h.square())*b
        pq=(p*q).sqrt()
        dv=D*v
        if (two*h*(pq+dot)).lo>dv.hi:
            continue
        lam=dv+two*h*(pq-dot)
        lhs=p*(x*dv+(x*q.sqrt()+h*p.sqrt()).square())
        if lhs.lo>(L*lam).square().hi:
            continue
        if depth>45 or visits>1_000_000:
            raise ArithmeticError(f'unclosed ray box at depth {depth}')
        widths=(t.hi-t.lo,(z.hi-z.lo)//3,(b.hi-b.lo)//2)
        index=widths.index(max(widths))
        intervals=[t,z,b]
        for part in intervals[index].halves():
            intervals[index]=part
            stack.append((*intervals,depth+1))
    return visits


def main():
    archive=json.loads((HERE/'planes.json').read_text())
    expected=66
    boxes=visited=0
    for entry in archive:
        lo,hi,n,groups,planes=entry
        if lo!=expected or not (lo<hi<=160 and 1<=groups<=n<=512):
            raise ValueError('nonconsecutive tilt interval or invalid grid')
        coordinates,rows=slope_bounds(F(lo,10000),F(hi,10000),n,groups)
        if len(planes)!=len(rows):
            raise ValueError('missing or surplus separating planes')
        for row,plane in zip(rows,planes):
            if len(plane)!=2:
                raise ValueError('invalid fifth-outcome halfspace')
            visited+=check_fifth(coordinates,row,tuple(map(F,plane)))
        boxes+=len(rows)
        expected=hi
    if expected!=160:
        raise ValueError('incomplete requested interval')
    print(f'PASS 33/5000 <= p <= 2/125, {len(archive)} closed tilt intervals, '
          f'{boxes} fifth-ray halfspaces, {visited} rational interval boxes')


if __name__=='__main__':
    main()
