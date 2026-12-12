"""Exact companion-axis cover for the (5, 6, 10) spectrum at high residual tilt."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path
import json

SCALE = 4096
DOT_SCALE = 256
HERE = Path(__file__).resolve().parent


def upper_dot(n, lo, hi):
    x, _, z = n
    if (1-lo*lo)*x <= 2*lo*z:
        endpoint = lo
    elif (1-hi*hi)*x >= 2*hi*z:
        endpoint = hi
    else:
        return isqrt((x*x+z*z)*DOT_SCALE**2)+1
    value = DOT_SCALE*((1-endpoint**2)*z+2*endpoint*x)/(1+endpoint**2)
    return -(-value.numerator//value.denominator)


def trace_threshold(n, lo, hi):
    dot = upper_dot(n, lo, hi)
    norm_squared = sum(x*x for x in n)*SCALE**2

    def contradicts(t):
        first = 272*DOT_SCALE*t-68*dot*SCALE
        second = (102**2+170**2)*DOT_SCALE*t-(170**2-102**2)*dot*SCALE
        bound = 85*102*170*DOT_SCALE**2*(norm_squared-t*t)
        return first > 0 and second > 0 and first*second > bound

    low, high = -1, n[2]*SCALE
    if not contradicts(high):
        return None
    while high-low > 1:
        mid = (low+high)//2
        if contradicts(mid):
            high = mid
        else:
            low = mid
    return high


def replay(normals, lo, hi):
    forms = []
    for n in normals:
        t = trace_threshold(n, lo, hi)
        if t is not None:
            forms.append((tuple(v*SCALE for v in n), t*t))

    @lru_cache(None)
    def mask(face, depth, i, j):
        scale = 1 << depth
        x, y = 2*i-scale, 2*j-scale
        corners = [(x+a,y+b) for a,b in ((0,0),(0,2),(2,0),(2,2))]
        norms = [scale**2+a*a+b*b for a,b in corners]
        result = 0
        for idx,(n,t2) in enumerate(forms):
            s, u, v = n[face]*scale, n[(face+1)%3], n[(face+2)%3]
            sign = 1 if s+u*x+v*y >= 0 else -1
            for (a,b),norm in zip(corners,norms):
                dot = sign*(s+u*a+v*b)
                if t2 and (dot <= 0 or dot*dot < t2*norm):
                    break
            else:
                result |= 1 << idx
        return result

    roots = ((face,0,0,0) for face in range(3))
    todo = list(combinations_with_replacement(roots,2))
    leaves = deepest = 0
    while todo:
        a,b = todo.pop()
        if mask(*a) & mask(*b):
            leaves += 1
            deepest = max(deepest,a[1]+b[1])
            continue
        if a[1]>b[1]:
            a,b = b,a
        face,depth,i,j = a
        if depth == 12:
            raise ArithmeticError(f'uncovered closed patches {a} and {b}')
        for k,l in ((0,0),(0,1),(1,0),(1,1)):
            todo.append((b,(face,depth+1,2*i+k,2*j+l)))
    print(f'PASS beta in [{lo}, {hi}], {leaves} closed patch pairs, combined depth {deepest}')


def main():
    normals = json.loads((HERE/'normals.json').read_text())
    if not normals or any(len(n)!=3 or any(type(v) is not int for v in n)
                          or n[2]<0 or not any(n) for n in normals):
        raise ValueError('invalid normal directions')
    cuts = (Fraction(121,500),Fraction(49,200),Fraction(99,400))
    for lo,hi in zip(cuts,cuts[1:]):
        replay(normals,lo,hi)


if __name__ == '__main__':
    main()
