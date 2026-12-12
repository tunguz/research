#!/usr/bin/env python3
"""Compare the nine constant-column words with three mixed-word C5 orbits."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"obstructions"))
from verify import exact, enclosure, projector, coefficients, error, positive_compression
from f3_geometry import O, Z, mul, plus

CENTER = (F(1,4),F(3,10),F(1,4),F(3,4))
CUTS = (
    ((1,0,0,2,2,1),(3861,-8512,3050,7900,-1256,-3325,762,10000,1337)),
    ((2,0,0,2,2,1),(4522,904,-5523,1800,325,-7735,-1212,10000,-116)),
    ((0,0,1,2,1,1),(-9718,8059,1057,4469,3071,-3771,-10000,2074,1317)),
)
CENTER_HERON = (F(189305122839557039,984685091953626001),
                F(150758059288575599,984685091953626001),
                F(2119825563119,11789670764881))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@lru_cache(maxsize=None)
def unitary(t):
    # At a point, all real and imaginary entries of the CKM chart are rational.
    c = exact.u_box_intervals("H_5_1", *((x,x) for x in t), 1)
    require(all(lo==hi for row in c for pair in row for lo,hi in pair), "CKM point enclosure")
    return tuple(tuple((re[0],im[0]) for re,im in row) for row in c)


@lru_cache(maxsize=None)
def heron(t):
    u = unitary(t)
    values = []
    for j in range(3):
        sq = [re*re+im*im for re,im in (row[j] for row in u)]
        require(sum(sq)==1, "invalid column norm")
        values.append(1-2*sum(x*x for x in sq))
    return tuple(values)


def heron_box(bounds, level=0):
    # f=1-2<u⊗u,P(u⊗u)>; the second pure partial of f is bounded by 160.
    penalty = 20*sum((b-a)**2 for a,b in bounds)
    if all(min(heron(t))>penalty for t in product(*bounds)):
        return 1
    require(level<4,"failed uniform Heron test")
    halves = [((a,(a+b)/2),((a+b)/2,b)) for a,b in bounds]
    return sum(heron_box(child,level+1) for child in product(*halves))


def cut_frames(t):
    U = [[tuple(enclosure((x,x)) for x in z) for z in row] for row in unitary(t)]
    z5 = [tuple(enclosure(z) for z in v) for v in exact.ALG["z5"]]
    bases = [[tuple(O if i==j else Z for i in range(3)) for j in range(3)]]
    bases += [[tuple(mul(z5[k*i % 5],U[i][j]) for i in range(3)) for j in range(3)] for k in range(5)]
    result = {}
    for word,_ in CUTS:
        for i,x in enumerate(word):
            if (i,x) in result:
                continue
            a,b = [bases[i][j] for j in range(3) if j!=x]
            ab = tuple(plus(y,z) for y,z in zip(a,b))
            aib = tuple(plus(y,(-z[1],z[0])) for y,z in zip(a,b))
            result[i,x] = tuple(projector(v) for v in (a,b,ab,aib))
    return result


def certify(radius, shifts, weights, expected, divisions):
    h = [tuple(v+(s if j<3 else 0) for j,v in enumerate(raw)) for (_,raw),s in zip(CUTS,shifts)]
    target = tuple(-sum(w*x[i] for x,w in zip(h,weights)) for i in range(3))
    require(all(type(w) is int and w>0 for w in weights) and target==expected and min(target)>0,
            "failed diagonal contradiction")
    knots = [[x-radius+2*radius*j/divisions for j in range(divisions+1)] if radius else [x] for x in CENTER]
    width = 4*(2*radius/divisions)**2/8
    tests = [(word,coefficients(form),error(form,width,True)) for (word,_),form in zip(CUTS,h)]
    for t in product(*knots):
        frames = cut_frames(t)
        for word,form,margin in tests:
            for i,x in enumerate(word):
                require(positive_compression(form,frames[i,x],margin),
                        f"compression failed at {t}, word {word}, slot {(i,x)}")
    return target


def main():
    require(heron(CENTER)==CENTER_HERON and min(CENTER_HERON)>0,"incorrect centre Heron values")
    leaves = heron_box(tuple((x-F(1,30),x+F(1,30)) for x in CENTER))
    exact_point = certify(F(0),(0,0,0),(4,3,3),(144,7159,1198),1)
    uniform = certify(F(1,150),(223,276,306),(115,98,100),(1336,1095,1511),4)
    expected = [{"sign":1, "bounds":[[str(x-F(1,150)),str(x+F(1,150))] for x in CENTER],
                 "method":"three_mixed_words"}]
    require(json.loads((HERE/"regions.json").read_text())==expected, "coverage region mismatch")
    print(f"Nine constant words have a three-POVM I/3 cover on the 1/30 box ({leaves} Heron subcells).")
    print(f"Three mixed-word orbits exclude every state at the centre, with gap {exact_point}.")
    print(f"The enlarged all-state contradiction holds on the closed 1/150 box, with gap {uniform}.")


if __name__=="__main__":
    main()
