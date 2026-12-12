#!/usr/bin/env python3
"""Replay the full-state word bounds using integers and rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("box_geometry", HERE.parents[1]/"round14/obstructions/verify.py")
box = importlib.util.module_from_spec(spec)
spec.loader.exec_module(box)
POINT = tuple(map(F, ("9/25","11/50","8/25","1/32")))
NAMES = ("G00","G11","Re01","Im01","Re02","Im02","Re12","Im12","G22")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def row(h):
    return [h[0]-h[2], h[1]-h[2], *(2*v for v in h[3:])]


def objective(j):
    if j == 8:
        return [-1,-1,0,0,0,0,0,0], 1
    return [int(i == j) for i in range(8)], 0


def check_cuts():
    cuts = json.loads((HERE/'cuts.json').read_text())['cuts']
    planes,_ = box.corners_at(POINT,1)
    for w,h in cuts:
        require(len(w)==6 and all(type(v) is int and 0<=v<3 for v in w),"bad cut word")
        require(len(h)==9 and all(type(v) is int for v in h),"bad cut normal")
        coeff = box.coefficients(h)
        require(all(box.positive_compression(coeff,planes[3*j+v],0) for j,v in enumerate(w)),
                "failed strict two-dimensional plane test")
    return [h for _,h in cuts]


def check_bounds(hs):
    data = json.loads((HERE/'bounds.json').read_text())
    require(set(data['coordinates']) == set(NAMES), "wrong coordinate list")
    for j,name in enumerate(NAMES):
        c,offset = objective(j)
        for side,sign in [('lower',1),('upper',-1)]:
            cert = data['coordinates'][name][side]
            value = F(cert['value'])
            weighted = [F(0)]*8
            constant = F(0)
            for i,m in cert['dual']:
                require(type(i) is int and 0<=i<len(hs) and F(m)>0, "invalid positive multiplier")
                h = hs[i]
                v = F(m)
                constant += v*h[2]
                for k,q in enumerate(row(h)):
                    weighted[k] += v*q
            require(weighted == [sign*q for q in c],"dual leaves a coordinate residual")
            require(sign*(offset-value) == constant,"incorrect optimal dual constant")
            # A feasible rational point shows this bound is attained by the cut polytope.
            x = list(map(F,cert['vertex']))
            require(len(x)==8 and offset+sum(a*b for a,b in zip(c,x))==value, "wrong exposed point")
            den = 1
            for q in x:
                den = lcm(den,q.denominator)
            xx = [int(q*den) for q in x]
            require(all(h[2]*den+sum(a*b for a,b in zip(row(h),xx))>=0 for h in hs),
                    "claimed outer-polytope vertex violates a cut")
    return data


def check_radius(hs):
    # The centered coordinates are G00-1/3,G11-1/3 and the six off-diagonal components.
    # Positive products of cuts majorize the squared Frobenius norm.
    mono = list(combinations_with_replacement(range(8),2))
    scale = 10**28  # cut factors have scale 1e8 and multipliers 1e12
    const = 0
    linear = [0]*8
    quad = [2*scale*int(i==j or (i,j)==(0,1)) for i,j in mono]
    terms = json.loads((HERE/'radius.json').read_text())
    for i,j,v in terms:
        require(all(type(q) is int for q in (i,j,v)) and 0<=i<=j<len(hs) and v>0,
                "invalid product assertion")
        a = [3*q for q in row(hs[i])]
        b = [3*q for q in row(hs[j])]
        s,t = sum(hs[i][:3]),sum(hs[j][:3])
        const += v*s*t
        for k in range(8):
            linear[k] += v*(s*b[k]+t*a[k])
        for k,(u,w) in enumerate(mono):
            quad[k] += v*(a[u]*b[w]+(a[w]*b[u] if u!=w else 0))
    # The polynomial accumulated above is the Frobenius norm squared plus
    # nonnegative products. Every centered coordinate has absolute value <=1.
    cap = F(const+sum(map(abs,linear))+sum(map(abs,quad)),scale)
    require(cap < F(59,500)**2, "Frobenius norm bound")
    require(F(2,3)*cap < F(9632,100000)**2, "spectral norm bound")
    return cap


def main():
    hs = check_cuts()
    check_bounds(hs)
    check_radius(hs)
    print(f"Verified {len(hs)} single-word cuts and 18 exact coordinate extrema of the outer polytope.")
    print("Every viable trace-one G satisfies ||G-I/3||_F < 0.118 and ||G-I/3||_op < 0.09632.")


if __name__ == '__main__':
    main()
