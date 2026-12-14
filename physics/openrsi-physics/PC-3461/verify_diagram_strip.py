"""Exact rational checks for the explicit upper strip in TRANSITION_DIAGRAM.md.

This adapts the drift inequality of ORDER_PHASE.md. It checks the new
arithmetic bounds, independent of the stable cap interval computations.
"""

from fractions import Fraction as F
from functools import lru_cache

cut = F(121, 4096)
seed = (1 + cut**2) / 3
floor = F(43895589, 1000000000)
rho = F(99999879, 100000000)
threshold = F(33375, 100000)
bound = F(49505, 1000000)
groups = tuple((F(r,10000), F(w,10)) for r,w in [
    (50,6), (100,11), (150,19), (200,27), (250,33), (285,46),
    (320,53), (345,64), (370,71), (390,81), (410,89), (440,115),
    (460,130), (470,140), (480,150), (490,255), (494,465), (495,800)
]) + ((bound,140),)
alpha = F(54915, 100000)
omega = F(182555, 100000)
C = alpha * omega
p0 = F(17,10)
shift = F(6, 100)
high_start = (4 + shift) / 12
# Left endpoint, right endpoint, initial derivative of Gamma, slope there.
segments = [(F(j,100),F(j+4,100),F(73,100)+F(j,500),F(1,5))
            for j in range(0,80,4)]
segments += [(F(a,100),F(b,100),F(h,100),F(k,100)) for a,b,h,k in [
    (80,105,89,0),(105,130,89,-64),(130,170,73,-27)]]
B0 = (1,0,F(30,100),0,F(2,100),0,F(75,1000))


def hom(m):
    return 8*m**3*(1-m)**2*(1-2*m)


def level(n):
    return hom((1 - F(10, 3*(n+3)*(n+4)-8))/3)


@lru_cache(None)
def potential(r, g):
    return 6*g - 4 + r/g**3 + floor*g**3/r**2


def potential_dg(r, g):
    return 6 - 3*r/g**4 + 3*floor*g**2/r**2


# Polynomials as coefficient tuples, starting at degree zero.
def mul(*polys):
    out = (F(1),)
    for poly in polys:
        q = [F(0)]*(len(out)+len(poly)-1)
        for i, x in enumerate(out):
            for j, y in enumerate(poly):
                q[i+j] += x*y
        out = q
    return tuple(out)


def add(*polys):
    q = [F(0)]*max(map(len, polys))
    for p in polys:
        for j, y in enumerate(p):
            q[j] += y
    return tuple(q)


def bernstein(poly, segment):
    from math import comb
    c,d,_,_ = segment
    assert len(poly) <= 18
    q = [(d-c)**j*sum(poly[k]*comb(k,j)*c**(k-j)
                      for k in range(j,len(poly))) for j in range(len(poly))]
    return tuple(sum(q[j]*F(comb(i,j), comb(17,j))
                     for j in range(min(i+1,len(q)))) for i in range(18))


def base(g, factor, segment):
    c,d,h,k = segment
    B = B0
    B1 = tuple((i+1)*v for i,v in enumerate(B[1:]))
    B2 = tuple((i+1)*v for i,v in enumerate(B1[1:]))
    Q = (6*g-2,0,F(-1,2))
    V = (F(35,2)*g - F(5,2),0,F(-35,16))
    T = add(mul((0,0,0,0,F(1,16)),B1,B1), mul(V,B,B),
            mul((0,F(-1,2)),Q,B,B1), mul((0,0,F(-1,4)),Q,B,B2),
            mul((0,0,F(1,4)),Q,B1,B1))
    correction = mul((-1,),add((1,),mul((h-k*c,k),Q)),B)
    left = add(mul((alpha/omega,), T), correction)
    right = add((C,),correction)
    cross = mul((-alpha*(3*g-1),),B1)
    return tuple(zip(*(bernstein(mul(factor,p),segment) for p in [left,right,cross])))


def split(row):
    # de Casteljau for a midpoint, with a common positive numerator scale.
    lo, hi = [], []
    while row:
        shift = len(row)-1
        lo.append(tuple(x << shift for x in row[0]))
        hi.append(tuple(x << shift for x in row[-1]))
        row = [(a+d,b+e,c+f) for (a,b,c),(d,e,f) in zip(row,row[1:])]
    return lo, hi[::-1]


def positive(row, depth=0):
    if all(a>0 and b>0 and a*b>c*c for a,b,c in row):
        return 1
    if depth == 9:
        return 0
    lo,hi = split(row)
    nlo = positive(lo, depth+1)
    if not nlo:
        return 0
    nhi = positive(hi, depth+1)
    return nlo+nhi if nhi else 0


def integers(row):
    from math import lcm
    den = lcm(*(x.denominator for triple in row for x in triple))
    return [tuple(x.numerator*(den//x.denominator) for x in triple)
            for triple in row]


def data(segment):
    return (base(0, (0,0,0,4), segment), base(1, (0,0,0,4), segment),
            bernstein(B0, segment), bernstein(mul((0,0,4), B0), segment))


coefficients = list(map(data,segments))


@lru_cache(None)
def linear(g,i):
    A0,A1,_,_ = coefficients[i]
    return tuple(tuple(x+(y-x)*g for x,y in zip(a,b)) for a,b in zip(A0,A1))


def low(r, weight, a, b, depth=0):
    if r:
        D = potential(r,a)
        M = weight*r*D
    else:
        D = max(F(0),6*b - 4 + 2*rho/(3*b))
        M = small_bound(a,b)
    if D > p0**2:
        return 1
    for i,(_,_,B1,B2) in enumerate(coefficients):
        if D > segments[i][1]**2: continue
        for g in (a,b):
            row=[]
            for (x,y,z),v,w in zip(linear(g,i), B1, B2):
                drift = M*(D*v+w)
                row.append((x+drift,y+drift,z))
            if not positive(integers(row)):
                assert depth < 26, (r,a,b,g,i)
                m = (a+b)/2
                return low(r, weight, a, m, depth+1) + low(r, weight, m, b, depth+1)
    return 1


def small_bound(a,b):
    A = 6*b*b-4*b
    vals=[]
    prev=0
    for r,m in groups:
        lo,hi=prev/b**2,r/a**2
        for _ in range(16):
            z=(lo+hi)/2
            if A+2*z-floor/z**2 > 0:
                hi=z
            else:
                lo=z
        vals.append(m*a*(A*hi + lo**2 + floor/hi))
        prev=r
    return max(0,min(vals))


def high(r, weight, a, b, c, d):
    # g in [a,b], 1/|p| in [c,d]. Minimize the quadratic in z analytically.
    D = potential(r, a)
    if D*c**2 > 1:
        return True
    B = sum(z*p0**j for j,z in enumerate(B0))
    Bp = sum(j*z*p0**(j-1) for j,z in enumerate(B0) if j)
    w0 = omega/B
    beta0 = p0**2*Bp/(4*B)
    assert 0 < beta0 < F(35,8)*p0
    k0 = alpha*w0
    T = (12*b-4-shift)/(1-shift*d**2) - weight*r*D*(1 + D*c*c/4)/d
    tau = T*(d**2 if T >= 0 else c**2)
    if k0 <= tau:
        return False
    V = F(25, 4) - F(35, 4)*b
    A = F(35,8) - (F(35,8)*p0-beta0)*(c if T >= 0 else d)
    return k0*(V-T*A**2/(k0-d**2*T))-w0**2*tau > 0


def cover(test, r, weight, a, b, c, d, depth=0):
    if test(r, weight, a, b, c, d):
        return 1
    assert depth < 58, (test.__name__, r, weight, a, b, c, d)
    if 12*(b-a) > d-c:
        mid = (a+b)/2
        return (cover(test, r, weight, a, mid, c, d, depth+1)
                + cover(test, r, weight, mid, b, c, d, depth+1))
    mid = (c+d)/2
    return (cover(test, r, weight, a, b, c, mid, depth+1)
            + cover(test, r, weight, a, b, mid, d, depth+1))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to check all inequalities.")
    K = hom(seed)
    assert floor < K
    assert hom((1-F(8731,10**7))/3) < K
    assert level(58) < K < level(59)
    assert floor > hom(F(1, 3))*rho**3
    print(f"K dagger = {K} lies strictly between K58 and K59.")

    # Upper bound on R at its maximum.
    gmax = F(10011, 30000)
    assert 2*hom(F(1, 3))*gmax**6 < bound**3
    g0 = F(3336633, 10000000)
    assert potential_dg(bound, g0) < 0 and (3*gmax-1)**2 >= 1-rho
    assert potential(bound, g0) + (gmax-g0)*potential_dg(bound, g0) > 0

    # Common pointwise and piecewise derivative bounds.
    assert 6*F(1,10)-4+2*rho/(3*F(1,10)) > p0**2
    assert high_start > threshold
    left = F(332,1000)
    assert left**2 < rho/9
    assert 6*left - 4 + 2*rho/(3*left) > 0
    assert segments[0][0] == 0 and segments[-1][1] == p0
    assert all(a[1] == b[0] for a,b in zip(segments,segments[1:]))
    assert 3*floor*threshold**2 > (6-6*groups[0][0])*bound**2
    g = threshold
    for gtest in (F(332,1000),g):
        for seg in segments:
            assert positive(integers(base(gtest,(1,),seg))), (gtest,seg)
    lower = low(None,None,F(1,10),F(332,1000))
    upper = 0
    total = 0
    prev = 0
    for r, weight in groups:
        assert r > prev
        assert 2*floor*g**6 > r**3
        assert 6*g-4+2*r/g**3-floor*g**3/r**2 < 0
        assert potential(r, g) > 0 and potential_dg(r, g) > 0
        lower += low(r, weight, g, F(1))
        upper += cover(high, r, weight, high_start, F(1), F(0), 1/p0)
        total += 2*(r-prev)*weight
        prev = r
    assert prev == bound
    print(f"Verified phase bounds on {lower} G intervals and {upper} reciprocal-p boxes.")

    # Integration of 2/(p**2 - shift) by geometric expansion in p**(-2).
    ratio = shift/p0**2
    tail = (4/p0)*(sum(ratio**i/(2*i+1) for i in range(8))
                   + ratio**8/(17*(1-ratio)))
    integral = 2*sum((d-c)*h + k*(d-c)**2/2 for c,d,h,k in segments)
    assert integral == F(26868,10000) and tail < F(23695,10000)
    intercept = integral + tail + total
    assert total == F(5854,10000) and intercept < F(5642,1000)
    print("Length < 0.54915 pi (n+1) + 5.642.")
    ell_upper = 56*alpha*F(22, 7) + intercept

    # Lower length using the weighted average estimate in ORDER_PHASE.md.
    b = F(874, 10**6)
    m = (1-b)/3
    assert hom(m) < K
    a = 2*m/(3*(1-m)) + 2*m/(3*(1-2*m))
    assert F(998, 1000)**2 < a < 1
    pi_lower = F(31415, 10000)
    V = F(32, 3)/pi_lower**2 - 1
    B_upper = b + 3*m*V*(1-a)/(1+F(998, 1000))**2
    assert B_upper < b*F(10508, 10000)
    assert ell_upper < F(8287,80)
    assert F(8287,80)**2*b*F(10508,10000) < pi_lower**2
    assert ell_upper**2 * B_upper < pi_lower**2
    print("n <= 55 contradicts the weighted mean length bound.")
    assert 58*alpha*F(31416,10000) + F(5642,1000) < F(105772,1000) < F(10632,100)
    print("n <= 57 contradicts the length bound of PHASE_LOWER.md.")

    # A second cutoff between K dagger and K_59.
    b = F(854,10**6)
    assert K < hom((1-b)/3) < level(59)
    assert 1 + 4/b < F(27,10)**9
    assert F(107502,1000)**2*b*(1+9*b**2) < F(314159,100000)**2
    assert 59*alpha*F(31416,10000) + F(5642,1000) < F(107497,1000)
    print("M_58 < K_hom((1-0.000854)/3) < K_59.")


if __name__ == "__main__":
    main()
