"""Replay the incidence identification, separator controls and exact scalar bounds."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "census digest")
    data = json.loads(raw)["shapes"]["6x7"]
    rows = [r for r in data["hypergraphs"] if r["ha_idx"] == 39]
    check(len(rows) == 1 and data["m"] == 6, "type identification")
    row = rows[0]
    bases = [set(basis) for basis in row["tris"]]
    shared = [sorted(i for i,b in enumerate(bases) if ray in b)
              for ray in range(len(row["fam"]))]
    check(shared == row["fam"], "shared-ray labels")
    check(len(bases) == 6 and all(len(b) == 3 for b in bases), "basis size")
    check(all(len(b & c) <= 1 for b,c in combinations(bases,2)), "duplicate bases")
    degrees = Counter(ray for basis in bases for ray in basis)
    centers = [b for b in bases if all(b & c for c in bases)]
    check(len(centers) == 1 and sorted(degrees[r]-1 for r in centers[0]) == [1,2,2],
          "central-basis incidence profile")
    check(row["total"] == sum(row["by_d"].values()) == 141107, "skeleton count")
    print("6x7 type 39: central profile (1,2,2), 141107 projective skeletons.")


# Gaussian integers keep the off-diagonal signs visible in the complex example.
def mul(z, w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def conj(z):
    return z[0], -z[1]


def inner(matrix, v, w):
    terms = [mul(mul(conj(v[i]), matrix[i][j]), w[j]) for i,j in product(range(3), repeat=2)]
    return tuple(map(sum, zip(*terms)))


def neg_adj(matrix):
    result = []
    for i in range(3):
        row = []
        for j in range(3):
            s,t = (k for k in range(3) if k != j)
            h,l = (k for k in range(3) if k != i)
            left = mul(matrix[s][h], matrix[t][l])
            right = mul(matrix[s][l], matrix[t][h])
            sign = (-1)**(i+j+1)
            row.append(tuple(sign*(a-b) for a,b in zip(left,right)))
        result.append(row)
    return result


def complex_control():
    zero, one = (0,0), (1,0)
    K = [[(-8,0), (3,-3), zero], [(3,3), (4,0), (-3,3)], [zero, (-3,-3), (-8,0)]]
    H = neg_adj(K)
    check([H[i][i] for i in range(3)] == [(50,0),(-64,0),(50,0)], "star cofactors")
    check(sum(H[i][i][0]*p for i,p in enumerate((1,2,1))) == -28,
          "negative witness at marginal (1,2,1)/4")
    I = [[one if i == j else zero for j in range(3)] for i in range(3)]

    def rotation(axis, z):
        a,b = sorted({0,1,2}-{axis})
        p,q = [zero]*3,[zero]*3
        p[a], p[b] = one, z
        q[a], q[b] = (-z[0],z[1]), one
        return [I[axis], p, q]

    bases = [I, rotation(0,one), rotation(0,(0,1)), rotation(1,(2,-1)),
             rotation(2,(0,1)), rotation(2,one)]
    for basis in bases:
        check(all(inner(I,v,w) == zero for v,w in combinations(basis,2)), "basis Gram matrix")
        expectations = [inner(K,u,u) for u in basis]
        check(all(im == 0 for _,im in expectations), "Hermitian form")
        j = next(i for i,(re,_) in enumerate(expectations) if re >= 0)
        v,w = [u for i,u in enumerate(basis) if i != j]
        av,av_im = inner(H,v,v)
        aw,aw_im = inner(H,w,w)
        re,im = inner(H,v,w)
        check(av_im == aw_im == 0 and min(av,aw) >= 0 and av*aw >= re*re+im*im,
              "positive semidefinite compression on selected ray complement")
    print("All six selected rays and dual compressions passed an exact complex control.")


def identities():
    h = F(1,3)
    # After clearing denominators these identities have degree at most four
    # per variable. Five distinct rational inputs suffice by interpolation.
    grid = [F(i,7) for i in range(1,6)]
    for s in grid:
        check((1-s*s)/2 - 2*(h*h+s*s) == F(5,2)*(h*h-s*s), "azimuth bound")
        d2 = (1-s)/(3-s)
        X2 = d2*(1+s)/(1-s)
        check(X2+2*d2 == 1 and X2*(1-s*s) == d2*(1+s)**2, "sign-cube geometry")
        check(4*d2/(1-d2) == 2*(1-s), "tilt bound")
        q = (1+s)/(1-s)
        check((1+s)/2-q*(1-s)/2 == 0, "diagonal separator threshold")

    for d,t,r in product(grid, repeat=3):
        L = (1+r)*t-(r-1)*d
        check(r*(d-t)+L == d+t, "trace factorization")
        N = (d+t)*L
        expanded = -(r-1)*d*d+2*d*t+(1+r)*t*t
        check(N == expanded, "concavity")
    for r in grid:
        t = F(1,2)
        def threshold(d):
            return (d+t)*((1+r)*t-(r-1)*d)/(r*(1-t*t))
        check(threshold(t) == 4/(3*r) and threshold(1) == 3/r-1, "zone endpoints")
        check(threshold(1)-threshold(t) == (5-3*r)/(3*r), "endpoint ordering")
    for x,y in product(grid, repeat=2):
        # The tilt bound is 1-u <= y/(2x²). Check the resulting quotient
        # after multiplying out, which includes parameter values where it has a pole.
        f = y/(2*x*x)
        check(x*f*(4*x*x-y) == x*y*(2-f), "tilt contribution")
    print("Azimuth, sign-cube, dual trace, zone endpoint and tilt identities passed.")


def thresholds():
    diag = F(2)+F(9,8)
    upper_b = diag/(4+diag)
    sum_min = (1-upper_b)/upper_b
    check(upper_b == F(25,57) and sum_min == F(32,25), "uniform b bound")
    check(2/sum_min == F(25,16) < F(5,3), "allowed p_b/p_a for the zone")
    lo, ratio = F(3,5),F(9,8)
    check(sum_min-lo == F(17,25) and F(4,3)*(sum_min-lo)**2 > lo, "lower y bound")
    check(3/(4*lo) == F(5,4) < ratio**2, "upper x/y bound")
    check(4*lo-1 > 0 and 4*lo-ratio > 0, "positive denominators")
    # For z >= lo and q>0 with 4*lo>q, z/(4z-q) <= lo/(4*lo-q)
    # follows by multiplying out: q*(z-lo) >= 0.
    left = lo/(4*lo-1)
    right = ratio*lo/(4*lo-ratio)
    check(left == F(3,7) and right == F(9,17) and left+right == F(114,119) < 1,
          "strict contradiction")
    print("Any viable marginal would require 1 <= 114/119. All-state exclusion passed.")


if __name__ == "__main__":
    census()
    complex_control()
    identities()
    thresholds()
