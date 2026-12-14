"""Replay EXTENDED_STRIP.md. Requires Python, SymPy, and Clang C++20."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_stable_corridor as corridor
import verify_ads_canonical as canonical


D_MAX, Z = Q(".0792"), Q(".00627")
LOW, HIGH = Q(1, 256), Q(81, 1024)**2


def sqrt_up(x):
    assert x >= 0
    return Q(isqrt(int(x * 10**16)) + 1, 10**8)


def exp_up(x):
    assert 0 <= x <= 1
    return corridor.exp_lower(x) + Q(2, factorial(25))


def potential():
    corridor.source("canonical.py")
    canonical.equations()
    assert Q(".0039") < LOW < HIGH < Z and HIGH < D_MAX**2
    assert 6 - 8*(1 + Z)/3 > Q("1.82")**2
    assert 6 - 8*(1 + LOW)/3 < Q("1.826")**2
    I, parts = canonical.I, canonical.parts
    limits = [
        ("-.063", ".0126", ".056", (
            (".72", ".87"), ("17.14", "23.4"), (".41", ".47"),
            (".85", "1.1"), ("-1.4", "-.16"), (-68, -35))),
        ("-.0126", ".0001", ".0095", (
            (".786", ".82"), ("19.38", "20.5"), (".43", ".47"),
            (".92", 1), (-1, "-.6"), (-55, -49))),
    ]
    assert 2*Q(".35")**7/factorial(7) < Q(".00000026")

    def exp(t):
        t.within("-.35", ".35")
        p = I(1)
        for j in range(6, 0, -1):
            p = 1 + p*t/j
        return p + I("-.00000026", ".00000026")

    for left, right, emax, ranges in limits:
        for q, u, e in product(parts(".0039", ".00627", 6),
                               parts(left, right, 8), parts(-Q(emax), emax, 12)):
            m = (1+q)/3
            a = 3*m/(4-2*m)
            b = a*a/6 + Q(1, 8)
            rho = Q(1, 2) - a/3
            v = (6*m, 2-2*m, 2-4*m, -4)
            c = [x+2*b for x in (rho, 1-3*rho, 3*rho-2, 0)]
            f = [y-2*a for y in (1, -3, 3, 0)]
            w = [v[j]*exp(c[j]*u+f[j]*e) for j in range(4)]
            for (i, j), limits_ij in zip(
                    [(2, 0), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)], ranges):
                moment = sum(val*(ci**i)*(fi**j) for val, ci, fi in zip(w, c, f))
                moment.within(*limits_ij)
            (6*m*(1-m)/(2-m)).within(".802", ".804")
    print("PASS both potential boxes", flush=True)


def barriers():
    d, z = D_MAX, Z
    # Verify the simultaneous endpoint substitutions in z/d and z^2/d.
    assert Q(81, 1024) < z/d and Q(81, 1024)**3 < z*z/d
    assert Q("1.8") > 3*Q("3.5")*d
    e = Q(".056")
    assert (Q(".55")*z*10)**2 < 4*Q(".01")*Q(".17")
    assert Q(".55")*10*z+Q(".52")*e < Q(".064")
    assert (Q("1.1")*e+Q(".47")*z*12/2)/2 < Q(".04")
    assert (Q("1.1")*10*z+Q("1.4")*e+Q(".75")*Q(".87")*e)/2 < Q(".093")
    # Axis and t >= 1 comparison.
    for energy in (Q("1.04")*(47+Q("46.8")/d), 2*Q("4.084")*10*Q("8.042")+20):
        assert energy*z*z/Q("8.55") < e*e and energy*z/Q("8.55") < 1
    assert 1/(1-Q(".75")*z*Q("1.47")) < Q("1.007")
    assert Q("1.47")*Q("1.007") < Q("1.481")
    assert Q(".75")*z*Q("1.32")*Q("1.481") < Q(".0095")
    assert (2*Q("1.32")*Q("1.033")+2*Q("1.007"))/Q("8.55") < Q(".56")
    C, R, f, E = Q("6.1"), Q("1.32"), Q(".56"), Q("1.85")
    assert Q(".001")*C + z*(Q(".04")*C**2 + Q(".14")*Q("1.007")**2*C*E
        + Q("2.9")*f*E + Q(".75")*R*(R+Q("1.1"))*f) < Q(".065")
    # Backward estimate at R <= 3.5 and comparison near infinity.
    R, A, B = Q("3.5"), Q("1.132"), Q(".14")
    assert 1/(1-Q(".75")*z*44/Q("8.55")) < Q("1.026")
    assert Q(".75")*z*Q("1.2")*Q("2.2")*Q("16.4")*Q("1.026")/Q("8.55") < Q(".025")
    assert (2*A/(3*B))**2*A/3 < Q("3.5")**2
    assert Q("8.08") < A/B < Q("8.09")
    for j in range(809):
        l, h = Q(j, 100), Q(j+1, 100)
        f = sqrt_up(A-B*l)
        v = max(0, (7*f+2*Q("1.026")-Q(".35")*l)/Q("8.4"))
        w = sqrt_up(h*v)
        assert A-1-Q(".01")*h > z*(Q(".04")*h*h + Q(".14")*Q("1.026")**2*h*w
            + Q("2.9")*v*w + Q(".75")*R*(R+Q("1.065"))*v)
        assert h+Q(".016")+Q(".343")*Q("1.452")*(h*f+Q(".481"))+Q(".011") < Q("8.9")
    # R from 3.5 to 1.8/d.
    r = Q("1.8")
    assert (2*r*d*Q("6.3")+Q("2.86")*z)/Q("8.4") < Q(".466")**2
    for j in range(-17, 1000):
        l, h = Q(j, 100), Q(j+1, 100)
        assert h - Q(".2")*max(0, l)**2 + Q(".04")*z*max(-l,h)**3 + (
            Q(".14")*(h+Q(".17"))**2*d*Q(".466")) < Q("1.46")
    assert corridor.exp_lower(2*Q(".294")) > (R+1)/(R-1)
    assert corridor.exp_lower(Q(".149")/d) > r/(R*d)
    assert Q("1.09")*(Q(".324")*Q(".149")+Q(".09")*r*r) < Q(".372")
    assert Q("1.46")*Q(".294")+Q("2.86")*d*(
        Q(".162")*Q(".294")+Q("1.09")*Q(".09")*r) < Q(".481")
    assert exp_up(Q(".372")) < Q("1.452")
    assert (R+Q(".481"))*Q("1.452") < Q("5.79")
    assert Q("5.79")+Q(".15")*(2*r*Q("5.79")+Q("2.86")*d) < 9
    assert Q(".294")+Q(".3")*Q("1.09")*Q(".149") < Q(".343")
    assert Q(".15")*Q("2.86")*d*Q(".294") < Q(".011")
    assert exp_up(Q(".303")*Q(".038")+Q(".141")*Q(".063")) < Q("1.022")
    assert (Q("1.022")*z)**2*(2*r*9/d + Q("2.86"))/3 < Q(".085")**2
    assert (1+LOW)/3/exp_up(Q(".4")*Q(".063")+Q(".038")) > Q(1,3)-Q(".023")
    assert (1+Z)/3*exp_up(Q(".038")) < Q(1,3)+Q(".023")
    assert exp_up(2*(Q(".038")+Q(".101")*Q(".063"))) < Q("1.095")
    print("PASS forward barriers, reverse comparison and quarter-cut bounds", flush=True)


def tangent():
    d, z = D_MAX, Z
    assert 1-2*Q(".82")/6 > Q(".726")
    assert (d*(2+Q("2.4")*Q("1.09")))**2 < 12*Q("9.69")*Q(".035")**2
    assert Q(".14")*d < Q(".0111")
    assert Q("1.033")+Q(".0111")*(2+Q("2.4")*Q("1.09")) < Q("1.09")
    assert Q("1.007")**2*(Q(".75")+Q(".0111")*Q("4.48"))**2 < Q(".935")-Q(4,15)
    assert Q("1.09")/Q(".75") < Q("1.454")
    assert Q("1.454")*2/Q(".75") < Q("1.97")**2
    assert Q("1.454")*Q(".48") < Q(".84")**2
    assert (1+Q("1.2")/Q(".75"))*Q("1.09")/3 < Q(".98")**2
    assert Q("3.23")*Q(".61")**2 > (Q(".98")**2 + Q(".035") +
        Q("2.2")*d*Q(".98")*Q(".61")+z/12*Q("1.97")**2)
    for j in range(-100, 0):
        lo, hi = Q(j, 100), Q(j+1, 100)
        e = sqrt_up(2*(2+Q("1.5")*hi)/Q("9.69"))
        assert 1+lo/2 - d*(2+55*e)/(12*Q("1.82")) > Q(".42")
    assert exp_up(Q(".18")*2/Q(".75")) < Q("1.62")
    assert (Q(".25")*Q("1.97")+Q("11.03")*Q(".61"))/Q("1.82") < 4
    assert z*Q("2.58")/(2*Q("1.82")) < Q(".0045")
    assert d*Q("2.58")/(6*Q(".42")) < Q(".084")
    assert (d*Q("2.58")/6)**2 < Q(".038")**2*Q(".84")
    # Triple order M_i B_1, sqrt(M_i) times initial angular variation,
    # M_i times initial R variation. All substitutions are nonnegative.
    class Triple:
        def __init__(self,*vals):
            self.x = [Q(v) for v in vals]

        def __add__(self,b):
            return Triple(*(x+y for x,y in zip(self.x,b.x)))

        def __rmul__(self,k):
            return Triple(*(Q(k)*x for x in self.x))

        def check(self,y):
            assert all(a <= b for a,b in zip(self.x,y.x))

    B,N,R = Triple(1,0,0),Triple(0,1,0),Triple(0,0,1)
    z=Q('.00627')
    A=(1/(1-Q('.009')*Q('2.34')))*(R + Q('.82')*B + Q('.009')*(Q('1.10')*N+Q('.084')*B))
    C2=Q('1.10')*N+Q('2.34')*A+Q('.084')*B
    Ci=N+Q('1.08')*A+Q('.038')*B
    B2=B+(2*Q('.7')*z)*Ci
    D=Q('1.62')*(Q('.44')*B+4*C2+Q('.96')*A+Q('.85')*B2)
    T=Q('.7')*(N+Ci)+Q('.60')*(D+Q('.75')*(Q('.71')*A+Q('1.11')*Ci))
    r=1/(1-2*z*T.x[0])
    Y=D.x[0]*r*Triple(1,2*z*T.x[1],2*z*T.x[2])+D.x[1]*N+D.x[2]*R
    assert r > 0
    Y.check(Triple(23, 10, 23))
    print("PASS tangent constants", flush=True)


def angle():
    def level(z):
        m = (1 + z)/3
        return 8*m**3*(1-m)**2*(1-2*m)

    def resonance(n):
        return level(-Q(10, 3*(n+3)*(n+4)-8))

    K = level(HIGH)
    assert max(Q(".043"), resonance(19)) < K < resonance(20)
    assert level(Q(0)) - K > Q("2.56")*(level(Q(0))-level(LOW))
    print(f"PASS K19 < {K} < K20", flush=True)


def inner():
    s = corridor.inner()
    # d = gamma throughout. No variable lambda or extra faces.
    s = s[:s.index("  tasks.push_back({all")] + s[s.index("  std::atomic<size_t>"):]
    for old, new in [
        ("I all(16. / 128, 16. / 128);", ""),
        ("i = 0; i < 16; i++", "i = 16; i < 18; i++"),
        ("I(j * .875, .875)", "I(j * 1., 1.)"),
        ("21 * e.m", "23 * e.m"),
        ("9 * sqrtd(e.m)", "10 * sqrtd(e.m)"),
        ("b / 8.4", "b / 8.3"),
        ("m * f + .14 * g", "m * f + .16 * g"),
        ("double h = .03125", "double h = .015625"),
        ("3.5; j++)", "4.5; j++)"),
    ]:
        s = corridor.change(s, old, new)
    return corridor.change(s, ".0061", ".0095", 2)


def exterior():
    s = corridor.exterior()
    for old, new in [
        (".016 || z.hi() < -.016", ".023 || z.hi() < -.023"),
        (".045 || w.hi() < -.045", ".09 || w.hi() < -.09"),
        ("A.mag() < .06", "A.mag() < .09"),
        ("I e = -.5 * log1p(G", """I ht = G * L / (m * L0) - 1;
    if (ht.lo() > .095 || ht.hi() < -.095)
      return true;
    I e = -.5 * log1p(G"""),
        ("if (-u.lo() < .03906)", "if ((-u - 10 * h).hi() < 0)"),
        (".mag() < .02734", ".mag() < (2 * root(h * root(h))).lo()"),
        ("t.hi() < -.0378", "(t + 9.52*h).hi() < 0"),
        ("u.hi() < -.0378", "(u + 9.52*h).hi() < 0"),
        (".025 || e.hi() < -.025", "(.467*root(h)).hi() || e.hi() < -(.467*root(h)).hi()"),
        ("p.lo() > .0021", "p.lo() > .0055"),
        (".00260 * r", "12 * h * root(h) * r"),
        ("I(1. / 512, 1. / 512)", "I((6561.+4096.)/2097152., (6561.-4096.)/2097152.)"),
    ]:
        s = corridor.change(s, old, new)
    return s


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    angle()
    barriers()
    tangent()
    potential()
    with TemporaryDirectory(prefix="extended-strip-") as td:
        for name, program, args in (("exterior", exterior(), []), ("inner", inner(), ["4"])):
            out = Path(td) / name
            src = out.with_suffix(".cpp")
            src.write_text(program)
            run([*corridor.FLAGS, str(src), "-o", str(out)], check=True)
            run([str(out), *args], check=True)


if __name__ == "__main__":
    main()
