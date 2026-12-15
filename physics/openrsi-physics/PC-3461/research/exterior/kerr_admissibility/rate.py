"""Evaluate the dual kinetic norm on the constrained negative trial by Arb.

Use rational arithmetic for trial interpolation and integrate a holomorphic
continuation of the real quadratic form (ordinary squares, no conjugations).
No eigenvector or eigenvalue is read.
"""
from fractions import Fraction
from pathlib import Path
from flint import acb, arb, ctx, fmpq, fmpq_poly
import sympy as sy

TRIAL = Path(__file__).resolve().parents[1]/"kerr_variation"/"trial.txt"


def angles():
    mu, j, ell = sy.symbols("mu j ell")
    q = 1-mu**2
    P = (3*mu**2-1)/2
    V = 3*mu*q
    assert sy.expand((V*j/6).diff(mu)+P*j) == 0
    assert sy.expand((3*q**2*(ell+j/12)/4+mu*V*j/12).diff(mu)+V*ell+mu*P*j/2) == 0
    assert [sy.integrate(15*z, (mu,-1,1)) for z in (P**2,V**2/q,q**2)] == [6,36,16]


def dual_norm(x, data):
    s = fmpq(7,5)
    d = s*s*(1+2*s)
    e = 2*d*s*(1+s)**2
    X, Y = x/4, x+d/x
    f = 4*(x-s)**2*(x+1+2*s)/x
    u, v = 1/(2*x), (1-d/x**2)/(2*Y)
    k = 2*u+v
    W = e/(2*X**2*Y**2)
    g = Y/(8*X**2)
    H = 2/X-g+12-W
    (m,mp),(b,bp),(D,_),(j,_),(ell,_) = data
    # Exact reduced coefficient of the shift, avoiding large-R cancellation.
    z = 1/x
    T = -168*(5859375 + 27000000*z + 85203125*z**2 + 67032000*z**3
              + 294079625*z**4 - 115279213*z**6) / (125*(125+931*z**2)*(375+931*z**2))
    S = (2*W*(j+2*b)-(2*H+12/X)*m+4*f*(u-v)*bp-2*k*f*mp
         -g*(8*b+24*D)+16*b/X)
    L = -S/T
    a = m + 6*L/k
    metric = X*Y*(4*a**2+24*b**2+12*(f*X*L**2+Y*D**2/X))
    stream = e*(j**2/(3*Y)+3*(ell+j/12)**2/X)
    return 2*(metric+stream)/(5*f)


def interpolate(rows):
    coeffs = []
    for i in range(5):
        p = fmpq_poly([1])
        for k in range(5):
            if i != k:
                p *= fmpq_poly([-k,4])/(i-k)
        coeffs.append(p)
    return [sum(y*p for y,p in zip(column,coeffs)) for column in zip(*rows)]


def panel(n, polys):
    h = fmpq(2)**(n-14) if n < 26 else (fmpq(7,5)+4096)*2**(n-26)
    x0 = fmpq(7,5)+h if n < 26 else h
    def value(t, analytic):
        # Rational arithmetic expressions extend to complex balls.
        x = x0+h*t
        data = []
        for i, p in enumerate(polys):
            v, w = acb(0), acb(0)
            for r in reversed(p.coeffs()):
                w, v = t*w+v, t*v+r
            w /= h
            if i < 3:
                v, w = v/x**2, (w-2*v/x)/x**2
            data.append((v,w))
        return h*dual_norm(x, data)
    v = acb.integral(value,0,1,abs_tol=1e-10,rel_tol=1e-10)
    assert v.is_finite() and v.imag.contains(0)
    return v.real


def check(filename, energy_floor, cap, rate_floor):
    angles()
    ctx.prec = 180
    table = [[fmpq(v.numerator,v.denominator) for v in map(Fraction,row.split())]
             for row in TRIAL.with_name(filename).read_text().splitlines()]
    print(filename)
    assert len(table)==105 and all(len(r)==5 for r in table)
    assert table[0]==[0]*5 and table[-1]==[1,0,0,0,0]
    inward = sum(panel(n,interpolate(table[4*n:4*n+5])) for n in range(26))
    print("compact panels", inward, flush=True)
    outward = sum(panel(26+n, [fmpq_poly([100-n,-1])/100] + [fmpq_poly([0])]*4)
                  for n in range(100))
    c2 = inward + outward
    print("outer panels", outward)
    print("c^2", c2)
    print("conditional rate, using a >", energy_floor, (arb(energy_floor)/c2).sqrt())
    assert 0 < c2 < arb(cap)
    assert arb(energy_floor) > arb(rate_floor)**2 * arb(cap)


if __name__ == "__main__":
    check("trial.txt", "0.0014", "252000000", "0.0000023")
    check("rate.txt", "0.000950887", "1992.772", "0.0006907")
