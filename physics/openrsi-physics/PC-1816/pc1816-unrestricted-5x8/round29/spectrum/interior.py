"""Exact exclusion for the box around the (106,85,166,16) marginal."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
import json
from itertools import combinations_with_replacement, product
from pathlib import Path

TICKS = 4096
SCALE = 10
HERE = Path(__file__).resolve().parent


def threshold(n, tilt):
    """Return the smallest admissible threshold proving a strict box inequality."""
    nx, ny, nz = n
    x,y,w,h = (v*SCALE for v in (106,85,166,16))
    sum_low, sum_high = x+w-2, x+w+2
    off_high = 2*(h+(1 if nx>=0 else -1))*nx+(w-x+2)*nz
    second_low = (x-1)**2+(w-1)**2+2*(h-1)**2
    second_off_high = (sum_high if off_high>=0 else sum_low)*off_high
    determinant_high = y*((x+1)*(w+1)-(h-1)**2)
    factor=1
    if tilt is not None:
        lo,hi=tilt
        # Eigenvalues of the coherent block have centers 102 and 170.
        a,b=102*SCALE,170*SCALE
        sum_low=a+b-2
        second_low=(a-1)**2+(b-1)**2
        determinant_high=y*(a+1)*(b+1)
        factor=256
        def linear_end(v):
            value=factor*((1-v*v)*nz+2*v*nx)/(1+v*v)
            return -(-value.numerator//value.denominator)
        if (1-lo*lo)*nx<=2*lo*nz:
            dot=linear_end(lo)
        elif (1-hi*hi)*nx>=2*hi*nz:
            dot=linear_end(hi)
        else:
            dot=isqrt((nx*nx+nz*nz)*factor**2)+1
        direction=1 if dot>=0 else -1
        off_high=(b-a+2*direction)*dot
        second_off_high=((b+direction)**2-(a-direction)**2)*dot
    norm = (nx*nx+ny*ny+nz*nz)*TICKS**2

    def works(t):
        first = sum_low*t*factor-off_high*TICKS
        second = second_low*t*factor-second_off_high*TICKS
        return min(first,second)>0 and first*second > determinant_high*factor**2*(norm-t*t)

    lo,hi = -1,nz*TICKS
    if not works(hi):
        return None
    while hi-lo>1:
        mid=(lo+hi)//2
        if works(mid):
            hi=mid
        else:
            lo=mid
    return hi


def replay(normals,tilt):
    witnesses=[]
    for n in normals:
        t=threshold(n,tilt)
        if t is not None:
            witnesses.append((*n,t*t))

    @lru_cache(None)
    def mask(face,depth,i,j):
        scale=1<<depth
        low_i,low_j=2*i-scale,2*j-scale
        corners=[(low_i+u,low_j+v) for u,v in product((0,2),repeat=2)]
        corners_with_norm=[(a,b,scale**2+a*a+b*b) for a,b in corners]
        result=0
        for index,row in enumerate(witnesses):
            x,y,z=row[face],row[(face+1)%3],row[(face+2)%3]
            level=row[3]
            if level:
                sign=1 if x*scale+y*low_i+z*low_j>0 else -1
                admissible=True
                for a,b,norm in corners_with_norm:
                    dot=sign*(x*scale+y*a+z*b)
                    if dot<=0 or dot*dot*TICKS**2 < level*norm:
                        admissible=False
                        break
                if not admissible:
                    continue
            result |= 1<<index
        return result

    counts=Counter()
    stack=[(b,a) for a,b in combinations_with_replacement(
        ((j,0,0,0) for j in range(3)),2)]
    while stack:
        a,b=stack.pop()
        if mask(*a)&mask(*b):
            counts[a[1]+b[1]]+=1
            continue
        if a[1]>b[1]:
            a,b=b,a
        face,depth,i,j=a
        if depth>=12:
            raise ArithmeticError(('uncovered closed pair',a,b))
        stack.extend((b,(face,depth+1,2*i+u,2*j+v)) for u,v in product((0,1),repeat=2))
    print(f'PASS {tilt or "coordinate box"}, {len(witnesses)} witnesses; '
          f'{sum(counts.values())} closed axis-cell pairs, combined depth {max(counts)}')


def main():
    normals=json.loads((HERE/'interior_witnesses.json').read_text())
    if not normals or any(len(n)!=3 or any(type(v) is not int for v in n) or
                          n[2]<0 or not any(n) for n in normals):
        raise ValueError('invalid direction list')
    replay(normals,None)
    cuts=(F(99,400),F(1,4),F(53,200),F(29,100),F(17,50),F(43,100),F(3,5))
    for bounds in zip(cuts,cuts[1:]):
        replay(normals,bounds)


if __name__=='__main__':
    main()
