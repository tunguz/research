"""Replay the type 6 exclusion and the disjoint-pair overlap bound for type 3."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
SCALE = 10**6


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095",
          "wrong incidence census")
    rows = {r["ha_idx"]: r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    for label, shared, total in [(3, (0,1), 514182), (6, (1,2), 1511788)]:
        row = rows[label]
        bases = [set(b) for b in row["tris"]]
        indices = [{i for i, b in enumerate(bases) if ray in b} for ray in shared]
        check(len(bases)==5 and row["total"]==total and all(len(s)==2 for s in indices)
              and indices[0] & indices[1]==set(), "disjoint double rays")
        if label==6:
            s,u,v = 0,1,2
            for parent,other,child,other_child in [(0,1,3,2),(1,0,2,3)]:
                a,b = (u,v) if parent==0 else (v,u)
                check({s,a}<=bases[parent] and {s,b}<=bases[other]
                      and a in bases[other_child] and b in bases[child], "two orientations")
                w, = bases[other]-{s,b}
                for h,x in product(bases[child]-{b},bases[4]):
                    word = {a,w,h,x}
                    check(all(word & basis for basis in bases), "chosen four-ray word")
        print(f"Type {label}: pair {shared}, {total:,} skeletons.")


def algebra():
    # Both sides after substitution are polynomials of degree <=4 in each input.
    grid = [Q(i,6) for i in range(1,6)]
    for v, a, b in product(grid, repeat=3):
        p, A, B = v*v, a*a, b*b
        d = a-v*b
        bound3 = 2*A+2*(1-B)*(1-p)+2*a*d+d*d
        check(bound3-4 == 5*A+(3*p-2)*B-4*v*a*b-(2+2*p), "disjoint-pair expansion")
        bound6 = 2*d*d+(1-p)*(1-B)+A+2*d*a
        check(bound6-2 == 5*A+(3*p-1)*B-6*v*a*b-(1+p), "type 6 expansion")
    for v,t in product(grid, repeat=2):
        p = v*v
        check(2*(5+(3*p-2)*t*t-4*v*t)-(6+6*p)*(1+t*t)
              == 2*(2-3*p-5*t*t-4*v*t), "type 3 imbalance")
    p = Q(3,20)
    check(16*p*(6-3*p)-(1-3*p)**2*(7-3*p)**2==Q(54719,160000)>0,
          "analytic endpoint")
    # The coefficient used to substitute m >= 2/[3(1+t^2)] is positive.
    check(5-2-4*Q(1,2)>0 and Q(1,5)<Q(1,2)**2, "positive multiplier")


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def four_score(u,w,h,x):
    a = abs(dot(u,w)*dot(h,x))
    b = abs(dot(u,h)*dot(w,x))
    c = abs(dot(u,x)*dot(w,h))
    return a*a+b*b+c*c+a*b+b*c+c*a


def rotation_control():
    # A rational general-position fifth basis and an asymmetric child rotation.
    v,w,s = [(1,0,0),(0,1,0),(0,0,1)]
    u = (Q(5,13),Q(12,13),0)
    pair = [(0,Q(3,5),Q(4,5)),(0,Q(4,5),Q(-3,5))]
    coeff = (1,2,3)
    basis = [tuple(int(i==j)-Q(2*coeff[i]*coeff[j],14) for i in range(3)) for j in range(3)]
    check(all(dot(x,y)==int(i==j) for i,x in enumerate(basis) for j,y in enumerate(basis)),
          "orthonormal control")
    k = dot(u,w)
    for x in basis:
        H, Aroot, C = abs(dot(w,x)), abs(dot(u,x)), dot(s,x)**2
        score = sum(four_score(u,w,h,x) for h in pair)
        check(score >= k*k*(3*H*H+C)+Aroot**2+2*k*H*Aroot, "conditional two-outcome average")


def state_radius():
    e = Q(1,1000)
    f, q = 12*e, 24*e
    lo,hi = Q(1,6)-q, (1+3*f)/5
    check(lo==Q(107,750) and hi==Q(259,1250) and lo>Q(3,8)**2, "perturbed p interval")
    s_max = (1+3*f-3*lo)/(2*Q(3,8))
    l_max = (2+9*f+6*q-9*lo)/(3-3*hi/2)
    l_min = 2*(1-s_max)
    check(s_max==Q(304,375) and l_min==Q(142,375)>l_max==Q(2420,6723), "incompatible row imbalance")
    check(6*Q(1,6000)==12*Q(1,12000)==e, "radii")
    print("Type 6: all rotations excluded on joint bound 6*marginal distance + 12*projector distance <= 1/1000.")


def sqrt_down(x):
    """Lower bound for sqrt(x) on the millionth grid, with exact floor."""
    return Q(isqrt((SCALE*SCALE*x.numerator)//x.denominator), SCALE)


def imbalance_caps(p0,p1,N):
    sl,su = sqrt_down(p0), sqrt_down(p1)+Q(1,SCALE)
    slopes = []
    for i in range(1,21):
        t = Q(i,20)
        c,s = (1/t+t)/2,(1/t-t)/2
        check(c*c-s*s==1 and s>=0, "tangent multiplier")
        A = 3+3*p0-4*su*c
        B = 7-3*p1+4*sl*s
        if A>0:
            check(B>=0, "imbalance multiplier sign")
            slopes.append((A,B))
    caps = []
    for i in range(N+1):
        dl,dh = Q(i,N), min(Q(i+1,N),1-p0)
        if dl>dh:
            caps.append(None)
            continue
        rad = p0*(1-dh*dh/(1-p0))
        upper = min(1-p0, 1-sqrt_down(rad), *((4+4*p1-B*dl)/A for A,B in slopes))
        if upper<dl:
            caps.append(None)
            continue
        caps.append(-((-upper.numerator*SCALE)//upper.denominator))
    return caps


def three_columns():
    N = 128
    worst = 0
    for k in range(8):
        p0 = Q(2,15)+Q(k,480)
        caps = imbalance_caps(p0,p0+Q(1,480),N)
        for i in range(N+1):
            for j in range(min(i,N-i)+1):
                if caps[i] is None or caps[j] is None:
                    continue
                for tail in caps[i+j:i+j+3]:
                    if tail is not None:
                        worst = max(worst,caps[i]+caps[j]+tail)
    check(Q(2,15)+Q(8,480)==Q(3,20) and worst==1996915<2*SCALE,"three-column envelope")
    print(f"Type 3: sum of two unit row energies <= {worst}/{SCALE} on [2/15,3/20]; p < 2/15.")


if __name__ == "__main__":
    census()
    algebra()
    rotation_control()
    state_radius()
    three_columns()
