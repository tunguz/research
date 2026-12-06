"""Independent purity bound from the signed Fourier formulas and exact triangle vertices."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, permutations
import json
from pathlib import Path
import sys


def prove(kit):
    sys.path.insert(0,str(kit/'tools'))
    from crosscheck_projective import expected_geometry
    from transposed_audit import accepts, plane_span
    alice,_=expected_geometry()
    planes=[[plane_span(a) for a in basis] for basis in alice]
    # Independently fix the regular hexagon as explicit upper-triangle entries
    # of H in (1, i sqrt(3)) coordinates, then convert to (1, omega) form.
    forms=[(3,1),(0,2),(-3,1),(-3,-1),(0,-2),(3,-1)]
    # Negative term at coordinate i, weight four at k, and phase at (i,j).
    count=0
    for i,j,k in permutations(range(3)):
        for a,b in forms:
            M=[[(0,0)]*3 for t in range(3)]
            M[i][i],M[k][k]=(-3,0),(4,0)
            M[i][j],M[j][i]=(a+b,2*b),(a-b,-2*b)
            if not all(any(accepts(M,plane) for plane in basis) for basis in planes):
                raise ValueError('The proposed single-word constraint may fail')
            count+=1
    # Sort x>=y>=z, where z=1-x-y. Feasibility implies 4z>=3x.
    # These constraints imply nonnegativity as well, but include it independently.
    # An affine form (a,b,c) denotes ax+by+c>=0.
    sides=[(1,-1,0),(1,2,-1),(-7,-4,4),(-1,-1,1)]
    vertices=set()
    for (a,b,c),(d,e,f) in combinations(sides,2):
        det=a*e-b*d
        if det:
            x=F(b*f-e*c,det);y=F(c*d-a*f,det)
            if all(A*x+B*y+C>=0 for A,B,C in sides):
                vertices.add((x,y,1-x-y))
    # 6|G_ij| <= min(4d_k-3d_i,4d_k-3d_j), obtained by
    # using the strongest of the six phases and both orderings of (i,j).
    def bound(p):
        r=sum(x*x for x in p)
        for i,j in combinations(range(3),2):
            k=3-i-j
            m=4*p[k]-3*max(p[i],p[j])
            if m<0: raise ValueError('Inconsistent ordered probability')
            r+=m*m/18
        return r
    cap=max(map(bound,vertices))
    if cap!=F(661,1800) or count!=36: raise ValueError('Wrong maximum')
    print(json.dumps(dict(forms=count,polygon_vertices=[[str(x) for x in v] for v in sorted(vertices)],
            purity_at_vertices=[str(bound(v)) for v in sorted(vertices)],upper_bound=str(cap)),indent=2))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('kit',type=Path);a=p.parse_args()
    prove(a.kit)
