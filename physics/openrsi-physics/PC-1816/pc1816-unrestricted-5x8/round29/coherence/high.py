"""Exclude squared relative coherence >= (31/100)^2 by a fifth-outcome secant."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt

THRESHOLD = F(31,100)**2
PREVIOUS_CAP = F(101,1000)
SCALE = 10**7


def sqrt_lower(a):
    return F(isqrt(a.numerator*SCALE*SCALE//a.denominator), SCALE)


def sqrt_upper(a):
    return sqrt_lower(a) + F(1,SCALE)


ALPHA_LO = sqrt_lower(THRESHOLD/(1-THRESHOLD))


def grid_endpoint(predicate):
    """Lower grid neighbour of a crossing, assuming a true initial interval."""
    denominator = 65536
    lo, hi = 0, denominator
    while lo < hi:
        mid = (lo+hi+1)//2
        if predicate(F(mid,denominator)):
            lo = mid
        else:
            hi = mid-1
    return F(lo,denominator)


def secant_excludes(k, y, width, alpha_hi):
    def inside(u):
        v = ALPHA_LO*u
        return 4*y*v*(v+1)*(1+u*u) <= width**2

    if inside(F(4)):
        return False
    upper = 4*(grid_endpoint(lambda fraction: inside(4*fraction))+F(1,65536))
    if upper <= ALPHA_LO:
        return True
    target = 1/(k*(upper-ALPHA_LO))-alpha_hi
    v = ALPHA_LO*target
    return v > 1 and 4*y*v*(v-1)*(1+target**2) > width**2


def test_cell(x, X, y, Y, bins):
    if min(X,Y) < F(1,12):
        return 'population floor'
    k = X*(1-THRESHOLD)
    if y >= max(X,1):
        return 'dominant repeated eigenray'
    if (x+1)*(4*THRESHOLD*x+max(0,x-1)**2) > Y*k:
        return 'traceless witness'
    if y <= 0 or X == 0:
        return None
    radius2 = y*y/k
    slope_cap = F(1)
    if radius2 > F(1,2):
        slope_cap = min(slope_cap, sqrt_upper(1/(4*radius2)))
    tau_hi = min(PREVIOUS_CAP, Y/(4*(x+1)+Y))
    h2 = X*tau_hi
    alpha_hi = sqrt_upper(tau_hi/(1-tau_hi))
    for j in range(1,bins+1):
        s = slope_cap*j/bins
        slo = slope_cap*(j-1)/bins

        def excluded_slopes(r):
            b = r*s
            first, second = y-b, y*y-b*(1+h2)
            return min(first,second) > 0 and 4*first*second > Y*k*(r+s)**2

        if excluded_slopes(s):
            continue
        if not excluded_slopes(F(0)):
            return None
        r = s*grid_endpoint(lambda f: excluded_slopes(f*s))
        if r <= 0:
            return None
        t = max(r,slo)
        width = min(1/(2*r)+r/4, (1/r+r+1/t+t)/4)
        if not secant_excludes(k,y,width,alpha_hi):
            return None
    return 'fifth-outcome secant'


def main():
    counts = Counter()
    depth = 0
    stack = [(F(0),F(0),F(3),0)]
    while stack:
        x,y,side,level = stack.pop()
        result = test_cell(x,x+side,y,y+side,8)
        if not result and side < F(1,1024):
            result = test_cell(x,x+side,y,y+side,64)
        if result:
            counts[result] += 1
            depth = max(depth,level)
            continue
        if side < F(1,20000):
            raise ArithmeticError(('unresolved',x,y,side))
        h = side/2
        stack.extend((x+i*h,y+j*h,h,level+1) for i,j in product(range(2),repeat=2))
    print(f'PASS squared relative coherence < {THRESHOLD}; {sum(counts.values())} '
          f'closed leaves, finest side 3/{2**depth}.')
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
