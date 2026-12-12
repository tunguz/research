"""Rational verification of the piecewise phase estimate in ORDER_PHASE.md."""

from fractions import Fraction as F
from functools import lru_cache

K = F(26,625)
R = F(1,15)
rho = F(491,500)
r = F(3,2)
S = F(3,4)
gc = F(4,1)/12 + S/12
assert gc == F(19,48)
assert K > F(32,729)*rho**3


@lru_cache(None)
def endpoint(g):
    return 6*g - 4 + R/g**3 + K*g**3/R**2


@lru_cache(None)
def product_floor(a,b):
    """Lower bound for min_{g in [a,b], 0<z<=R} z D(g,z)."""
    A, B, C = 6*a-4, 1/b**3, K*a**3
    # Convex lower envelope A*z+B*z^2+C/z.
    if A+2*B*R-C/R**2 <= 0:
        return max(0,A*R+B*R**2+C/R)
    lo,hi = F(0),R
    for _ in range(14):
        m = (lo+hi)/2
        if A+2*B*m-C/m**2 <= 0:
            lo = m
        else:
            hi = m
    assert lo > 0
    return max(0, A*(lo if A >= 0 else hi)+B*lo**2+C/hi)


def low(a,b,c,d):
    # a <= G <= b and c <= |p| <= d.
    D = 6*a-4+2*rho/(3*b)
    if a >= gc:
        D = max(D,endpoint(a))
    if D > d**2:
        return True
    V = F(35,2)*a - F(5,2) - F(35,16)*d**2
    Q = 6*b-2-c**2/2
    gap = min(F(7,6),F(21,50)*V)-1-F(5,4)*(d if Q >= 0 else c)*Q
    if gap > 0:
        return True
    # H = U_s. Use |H| >= D/|p| * (1 + D/(4p^2)) when D>0.
    return gap + 12*product_floor(a,b)*(1+max(D,0)/(4*d**2))/d > 0


def high(a,b,c,d):
    # a <= G <= b and c <= 1/|p| <= d.
    D = endpoint(a)
    if D*c**2 > 1:
        return True
    T = (12*b-4-S)/(1-S*d**2)-12*R*D*(1+c**2*D/4)/d
    K0 = F(7,6)
    tau = T*(d**2 if T >= 0 else c**2)
    if K0 <= tau:
        return False
    V = F(25,4)-F(35,4)*b
    A = F(35,8)*(1-r*(c if T >= 0 else d))
    return K0*(V-T*A**2/(K0-d**2*T))-F(25,9)*tau > 0


def certify(test,a,b,c,d,depth=0):
    if test(a,b,c,d):
        return 1
    if depth >= 48:
        raise AssertionError((test.__name__,a,b,c,d))
    if 6*(b-a) > d-c:
        m = (a+b)/2
        return certify(test,a,m,c,d,depth+1)+certify(test,m,b,c,d,depth+1)
    m = (c+d)/2
    return certify(test,a,b,c,m,depth+1)+certify(test,a,b,m,d,depth+1)


def main():
    # Algebraic prerequisites on the range of G.
    assert 2*rho/(3*F(1,10))-4 > r**2
    assert R**3 < 2*K*gc**6
    assert endpoint(gc) > 0
    assert 6-3*R/gc**4+3*K*gc**2/R**2 > 0
    assert 6*gc-4+2*R/gc**3-K*gc**3/R**2 < 0
    # The derivative in g of the last expression stays negative.
    assert 6-6*R/F(1,2)**4 < 0
    assert 6-3*K*F(1,2)**2/R**2 < 0
    nl = certify(low,F(1,10),F(1),F(0),r)
    nh = certify(high,gc,F(1),F(0),1/r)
    print(f"Verified the phase inequalities on {nl} lower and {nh} upper boxes.")
    tail = F(8,3)*(sum(F(1,3**i*(2*i+1)) for i in range(6))
                   + F(3,2)*F(1,3**6*13))
    assert tail < F(61,20)
    # Threshold B > (2/5)*b_n at every n>=2.
    # Positive value, derivative and second derivative at n=2.
    p2 = F(157,50)**2
    A = F(11,5)
    B = A + F(45,16) + F(61,20) + F(8,5)
    assert 82*p2 > 4*(2*A+B)**2
    assert 33*p2 > 8*A*(2*A+B)
    assert 3*p2 > 4*A**2


if __name__ == "__main__":
    main()
