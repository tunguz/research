"""Closed spectral and population bounds when a repeated ray is a marginal eigenray."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

ROOT_SCALE = 10**7
COUPLINGS = [F(i,10) for i in (0,1,2,3,4,5,6,8,10,12,15,20)]


def lower_root(x):
    return F(isqrt(x.numerator*ROOT_SCALE**2//x.denominator), ROOT_SCALE)


def bounds(cell):
    (r,R),(s,S),(p,P) = cell
    a, A = r+(1-r)*p, R+(1-R)*P
    w, W = 1-(1-r)*P, 1-(1-R)*p
    a2, A2 = r*r+(1-r*r)*p, R*R+(1-R*R)*P
    w2, W2 = 1-(1-r*r)*P, 1-(1-R*R)*p
    lo = min(p*(1-p), P*(1-P))
    hi = F(1,4) if p <= F(1,2) <= P else max(p*(1-p),P*(1-P))
    h, H = (1-R)*lower_root(lo), (1-r)*(lower_root(hi)+F(1,ROOT_SCALE))
    return a,A,w,W,a2,A2,w2,W2,h,H


def exclude(cell):
    (r,R),(s,S),(p,P) = cell
    a,A,w,W,a2,A2,w2,W2,h,H = bounds(cell)
    D = R*S
    if (a+w)*(4*h*h+max(0,a-W)**2) > D:
        return 'traceless'
    if s*s*s > D/2:
        V=D/(4*s**3)
        t, ss = s-V*W, s*s-V*W2
        if min(t,ss)>0 and t*ss>D*V:
            return 'clean plane'
    else:
        V=F(1)
    U=F(1)
    lo,hi=F(0),F(4)
    for _ in range(12):
        radius=(lo+hi)/2
        t,ss=a-2*radius*H, a2-2*radius*(A+W)*H
        if min(t,ss)>0 and t*ss>D*radius**2:
            lo=radius
        else:
            hi=radius
    if 2*lo*lo>=1:
        U=1/(4*lo*lo)
    if U<1:
        t,ss=a-U*W,a2-U*W2
        if min(t,ss)>0 and t*ss>D*U:
            return 'coherent plane'
    for z in COUPLINGS:
        # When U=1 the unit trace-zero choice suffices.
        u = min(1,U+2*(lower_root(U)+F(1,ROOT_SCALE))*z)
        v = V*(1+z*z/u)
        t = w + 2*z*h-u*A-v*S
        ss = w2+2*z*(a+w)*h-u*A2-v*S*S
        if min(t,ss)>0 and t*ss>D*(u+v+z*z-u*v):
            return 'two planes'
    return None


def test(cell):
    (r, R), (s, S), _ = cell
    if r > F(1,3) and s > F(2,11) and 9*s > 1+R and 13*S < 6*(1+r):
        return 'inside'
    return exclude(cell)


def cover():
    counts = Counter()
    fine = 0
    stack = [(((F(0),F(1)),)*3, 0)]
    while stack:
        box, depth = stack.pop()
        mode = test(box)
        if mode:
            counts[mode] += 1
            fine = max(fine, depth)
            continue
        if depth >= 51:
            raise ValueError(('unclosed box',box))
        # Split the two spectral ratios first on equal widths.
        axis = max(range(3),key=lambda i: box[i][1]-box[i][0])
        l,u=box[axis]; m=(l+u)/2
        for seg in ((l,m),(m,u)):
            stack.append((box[:axis]+(seg,)+box[axis+1:],depth+1))
    if sum(counts.values()) != 8527 or fine != 29:
        raise ArithmeticError('population certificate fingerprint')
    print('PASS 1/10 < repeated population < 6/19, block ratio < 3; '
          f'{sum(counts.values())} leaves, maximum bisection depth {fine}')


if __name__=='__main__':cover()
