"""Rational bounds for UPPER_DISCRIMINANT.md. Run with assertions enabled."""

from fractions import Fraction as Q
from itertools import product

from verify_ads_canonical import I, parts


def potential():
    for z, e in product(parts(0, "0.5", 48), parts("-0.04", "0.04", 4)):
        u = I("-0.001", 0)
        m = (1 + z) / 3
        a = 3*m / (4-2*m)
        b = a*a/6 + Q(1, 8)
        rho = Q(1, 2) - a/3
        v = (6*m, 2-2*m, 2-4*m, -4)
        c = [w+2*b for w in (rho, 1-3*rho, 3*rho-2, 0)]
        f = [w-2*a for w in (1, -3, 3, 0)]
        terms = [v[j]*(c[j]*u+f[j]*e).exponential() for j in range(4)]

        def moment(i, j):
            return sum(val*(ci**i)*(fi**j) for val, ci, fi in zip(terms, c, f))

        moment(2, 0).within(0, "1.1")
        moment(0, 2).within("9.4", 23)
        moment(2, 1).within("-1.1", "1.1")
        moment(1, 2).within("-5.1", "5.1")
        moment(0, 3).within(-73, 73)
    print("PASS 192 potential boxes, including both limiting m values")


def axis():
    h = Q(1, 36)  # upper bound for sqrt(M_i)
    v = h*h/2  # upper bound for z M_i
    t = Q(".08")
    assert Q(1, 4) + 6*(1+2*t)/(1-t)**2 < 9
    c = t*9/2
    assert (1 + c*t)/(t*(1-c)-v) < 21
    assert Q("1.8")*21*v < Q(".019")
    assert Q(".019")+v < min(Q(".15")**2, Q(".16")**2/Q("1.16"))
    assert 9*Q("4.019") - 48*Q(".28") < 23
    assert 21*v/4 + Q(23, 6)*Q("1.148")/Q(".968")**2 < Q("4.8")
    assert Q("5.48")/Q(".52") < 11
    e = Q(".04")
    assert (1-e)*(Q("4.7")*e**2-v-Q(".55")*v**2*e) > 11*v
    assert 11/(1-e) + 1 < 3*Q("4.2")
    assert Q(".55")**2*h**4/36 < 4*(Q("9.4")/6-Q("1.55"))*Q(".01")
    assert (Q("1.1")*e+Q("2.55")*Q("1.66")**2)/3 < 3
    assert Q("4.2")+3*h**2+Q(".01")*h**2 < Q("1.55")*Q("1.66")**2
    assert (Q("1.1")*(1+e)+Q("2.55")*Q("1.66")**2)*h*h/2 < Q(".01")
    assert (Q(".55") + Q(".55")*e)*h*h < Q(".01")
    assert Q("11.5")*Q(".4")**2 < Q("1.99")
    print("PASS axis bounds, angular energy and curvature bootstrap")


def variation():
    h, d = Q(1, 36), Q(".71")
    assert d*d > Q(1, 2)
    ee, mm, zz, peak = map(Q, [".565", "1.56", ".58", "1.66"])
    assert zz*zz > Q(1, 3)
    assert Q("11.5")/Q("1.99") < 6 and 3/Q("1.99") < Q("1.51")
    assert 6*ee**2 + Q("1.51")/3 < mm**2
    # If ||E|| >= ee sqrt(M_i), then ||M|| / ||E|| <= mm h/ee.
    assert (Q("9.4")/6-Q("1.01")/2-Q(".55")*h**3*mm/(12*ee))*ee**2 > Q(1, 3)
    assert Q("1.44")**2 > 2*Q("1.02")/Q(".99")
    assert 6*zz*Q("1.44") < Q("5.05")
    # Riccati input coefficients for L, 1, T
    assert Q("1.1")/Q("3.96") < Q(".28")
    coef = (Q("1.1")*d*h+Q("5.1")*peak)/Q("3.96")
    assert coef*peak < Q("3.7") and coef*d*d < Q("1.4")
    # Angular forcing coefficients for L, T and the Taylor remainder
    assert d*(Q("1.1")*mm*h+Q("5.1")*ee)/6 < Q(".37")
    assert d*d*(Q("5.1")*mm*h+73*ee)/6 < Q("3.6")
    assert (d*Q(".55")*mm*h**2+Q("36.5")*peak*ee)/6 < Q("5.8")
    # Strict upper solution for the three simultaneous inequalities
    L, Y, T = Q("2.96"), Q(".004"), Q(".187")
    assert 2 + Q("1.02")*Y + Q("5.05")*T < L
    assert h*h*(Q(".28")*L+Q("3.7")+Q("1.4")*T) < Y
    assert zz*Y+Q(".37")*h*h*L+h*(Q("3.6")*T+Q("5.8")) < T
    assert L*h**3/Q(".4") < Q(".001")
    print("PASS weighted virial, linear response and both projection tests")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    potential()
    axis()
    variation()
