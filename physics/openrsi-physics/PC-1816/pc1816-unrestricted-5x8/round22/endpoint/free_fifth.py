"""Exact diagonal-simplex positivity test for four reference bases and any fifth."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product, permutations
from math import lcm
from pathlib import Path
import json
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
arithmetic = run_path(str(ROOT/"spectra/verify.py"))
add, mul, conj, inner, normal, norm, require = (
    arithmetic[name] for name in ("add","multiply","conj","inner","normal","norm","require")
)
PAIRS = tuple(combinations(range(3), 2))
FORMS = ((1,6,2,-1), (1,17,-8,8), (0,15,3,-8))
RADIUS = Q(1,5000)


def projector(v):
    n = inner(v,v)[0]
    return [[tuple(Q(z,n) for z in mul(x,conj(y))) for y in v] for x in v]


def make_form(rays,axis,d,m,n):
    v,u = rays[axis],rays[1-axis]
    require(inner(v,v)==inner(u,u)==(529,0) and inner(u,v)==(0,0),"repeated axes")
    w = normal(v,u)
    h = [add(mul((23*d,0),a),mul((m,n),b)) for a,b in zip(u,w)]
    def squared_overlap(ray):
        return Q(norm(inner(h,ray)),inner(h,h)[0]*inner(ray,ray)[0])

    companion_pairs = ((2,3),(4,5)) if axis==0 else ((6,7),(8,9))
    p = min(squared_overlap(u),
            *(max(squared_overlap(rays[j]) for j in pair) for pair in companion_pairs))
    require(0<p<1 and inner(v,h)==(0,0),"planar form")
    # H=(1-p)(I-Pv)-Ph, trace norm one. Keep exact rational entries.
    pv,ph = projector(v),projector(h)
    diagonal=[]
    squared=[[0]*3 for _ in range(3)]
    for i,j in product(range(3),repeat=2):
        re,im=pv[i][j]
        a,b=ph[i][j]
        entry=((1-p)*((i==j)-re)-a, -(1-p)*im-b)
        if i==j:
            require(entry[1]==0,"real diagonal")
            diagonal.append(entry[0])
        squared[i][j]=norm(entry)
    minors={(i,j):diagonal[i]*diagonal[j]-squared[i][j] for i,j in PAIRS}
    # Coefficients of the full trilinear form, including the trace factor.
    return diagonal,[(squared[i][k] if i==j else 0) + minors.get((i,j),0)
                     for i,j,k in product(range(3),repeat=3)]


def simplex(witnesses):
    # Clear all denominators separately for the linear and cubic inequalities.
    forms=[]
    for d,c in witnesses:
        d=[x+RADIUS for x in d]
        c=[x-24*RADIUS for x in c]
        dp=lcm(*(x.denominator for x in d))
        cp=lcm(*(x.denominator for x in c))
        forms.append(([int(x*dp) for x in d],[int(x*cp) for x in c]))

    def tri(c,x,y,z):
        return sum(a*x[i]*y[j]*z[k] for a,(i,j,k) in zip(c,product(range(3),repeat=3)))

    def valid(vertices):
        for d,c in forms:
            if max(sum(a*b for a,b in zip(d,x)) for x in vertices) >= 0:
                continue
            if all(sum(tri(c,vertices[i],vertices[j],vertices[k])
                       for i,j,k in permutations(ijk)) > 0
                   for ijk in combinations_with_replacement(range(3),3)):
                return True
        return False

    def visit(v,depth):
        if valid(v):
            return 1
        require(depth<17,"spectrum cell without a certificate")
        a,b,c=v
        ab,bc,ca=([x+y for x,y in zip(l,r)] for l,r in ((a,b),(b,c),(c,a)))
        a,b,c=([2*x for x in t] for t in (a,b,c))
        return sum(visit(t,depth+1) for t in ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)))

    return visit(((1,0,0),(0,1,0),(0,0,1)),0)


def main():
    data=json.loads((ROOT/"spectra/example.json").read_text())
    rays=data["rays"][:10]
    for ids in arithmetic["BASES"][:4]:
        require(all(inner(rays[i],rays[j])==(0,0) for i,j in combinations(ids,2)),
                "nonorthogonal reference basis")
    result=simplex([make_form(rays,*form) for form in FORMS])
    require(result==19,"reference spectrum leaf count")
    print(f"Four reference bases, arbitrary fifth basis: {result} closed spectral triangles; joint radius {RADIUS}.")


if __name__=="__main__":
    main()
