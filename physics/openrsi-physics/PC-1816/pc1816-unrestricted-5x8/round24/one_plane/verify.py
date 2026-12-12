"""Exact population-box proof with two free companion bases and a free fifth POVM."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


P = F(1, 3)
EPS = P**2
T = (1-EPS)/2
S = 1-2*T**2
D = (1+T)/(1-T)
K = 1/D


def obstruction(alo, ahi, qlo, qhi):
    blo = max(F(0), 1-ahi-qhi)
    bhi = 1-alo-qlo
    if bhi < 0:
        return "simplex"

    # z is the w population; c is |G_{+-}|^2 in the plane of u and w.
    zlo = qlo**2/EPS
    if qlo > EPS:
        zlo += qlo**5/EPS**2
    if zlo > 1-qlo:
        return "anchor"
    clo = max(F(0), zlo-max(ahi, bhi))**2
    if D*alo**2 > bhi or blo**2 > K*(1-blo):
        return "quadratic"

    if D*alo > bhi:
        coefficient = (D*alo-bhi)*(D-1) + D*qlo
        lower = D**2*alo**3 + blo**3 - D*ahi*bhi + coefficient*clo
        if lower > 0:
            return "rank two"

    if blo > K*(1-blo):
        lower = blo**3 + K**2*(alo**3 + qlo**3 + alo*qlo) - K*bhi*(1-blo)
        if lower > 0:
            return "rank three"
    return None


def cover():
    counts = {}
    stack = [(F(0), F(1), F(0), F(1), 0)]
    while stack:
        al,ah,ql,qh,depth = stack.pop()
        reason = obstruction(al,ah,ql,qh)
        if reason:
            counts[reason] = counts.get(reason, 0) + 1
            continue
        require(depth < 42, f"unclosed population box {(al,ah,ql,qh)}")
        if ah-al >= qh-ql:
            mid = (al+ah)/2
            stack.extend([(al,mid,ql,qh,depth+1),(mid,ah,ql,qh,depth+1)])
        else:
            mid = (ql+qh)/2
            stack.extend([(al,ah,ql,mid,depth+1),(al,ah,mid,qh,depth+1)])
    return counts


def check_cubics():
    path = Path(__file__).resolve().parents[2] / "round23/fifth/verify.py"
    spec = spec_from_file_location("round23_cubics", path)
    prior = module_from_spec(spec)
    spec.loader.exec_module(prior)
    for triple in combinations_with_replacement(range(9), 3):
        a,b,q,x,y,r,s,h,l = [triple.count(i) for i in range(9)]
        g = prior.realify([[a,x,r],[x,b,h],[r,h,q]], [[0,y,s],[-y,0,l],[-s,-l,0]])
        c = x*x+y*y
        first, second = r*r+s*s, h*h+l*l
        cross = r*(x*h-y*l)+s*(x*l+y*h)
        total = a+b+q
        # Check the general rank-two identity at the two coefficient ratios used.
        for d,e in [(13,5),(9,1)]:
            outside = d*d*a*first + e*e*b*second - 2*d*e*cross
            diagonal = d*d*a**3+e*e*b**3-d*e*a*b*total
            penalty = ((d*a-e*b)*(d-e)+d*e*q)*c
            require(prior.cubic(g,(-d,e,0)) == diagonal+penalty+outside, "rank-two identity")

        # Negative direction in slot 2 (population b), positive block (a,q).
        k,d = 5,13
        trace_block = a+q
        norm_cross = c+second
        block_quad = a*c+q*second+2*cross
        diagonal = d*d*b**3+k*k*(a**3+q**3)+(k*k*a*q-k*d*b*trace_block)*total
        correction = k*k*(2*trace_block-b)*first
        correction += (k*k-2*k*d)*block_quad+((d*d-k*d)*b+k*d*trace_block)*norm_cross
        require(prior.cubic(g,(k,-d,k)) == diagonal+correction, "rank-three identity")


def main():
    require(0 < T <= S < 1 and S == (1+EPS)*(1+T)-1, "zone widths and overlaps")
    require((D,K) == (F(13,5),F(5,13)) and F(2,3)**2 > K/3, "cap and spectral constants")
    check_cubics()
    counts = cover()
    require(sum(counts.values()) == 1455, "population partition fingerprint")
    print(f"PASS one restricted anchor plane, slope <= 1/3, {sum(counts.values())} closed rational boxes: {counts}")


if __name__ == "__main__":
    main()
