"""Exact algebra checks for PHASE_COORDINATES.md and BOUNDED_DEFICIT.md."""

import sympy as s


def phase_equations():
    y, a = s.symbols("y a")
    A = 1-y**2
    j = s.Function("j", positive=True)(y)
    F = s.Function("F")(y)
    d = s.diff(j, y)/j
    B = (1+a)*A*j**2

    def Dx(f):
        return s.diff(f, y)/j

    def D(f):
        return -s.diff(A*s.diff(f, y), y)

    assert s.cancel(Dx(Dx(B))-(1+a)*(-2+3*s.diff(A, y)*d+2*A*(s.diff(d, y)+d**2))) == 0
    assert s.simplify((Dx(Dx(B))+2)/2+a
                      -(1+a)*s.diff(A**s.Rational(3, 2)*s.diff(j, y), y)/(s.sqrt(A)*j)) == 0
    assert s.cancel(Dx(B*Dx(F))-(1+a)*(-D(F)+A*d*s.diff(F, y))) == 0
    # A source q in y for the second log variable becomes q/j^2 in x.
    assert s.cancel(Dx(Dx(F))-(s.diff(F, y, 2)-d*s.diff(F, y))/j**2) == 0
    V = s.diff(A*d, y)/2+A*d**2/4
    v = s.sqrt(j)*F
    assert s.simplify(s.sqrt(j)*(D(F)-A*d*s.diff(F, y))-D(v)-V*v) == 0
    print("PASS phase coordinate and conjugation")


def mean_equation():
    b, F, U, k = s.symbols("b F U k")
    m = (1-b)/3
    alpha, beta = 2*(1-m), 2*(1-2*m)
    B = 3-4*m/alpha-4*m/beta
    x, y, z = b*F, b*(U-3*F), b*(3*F-2*U)+k
    R = lambda t: s.exp(t)-1-t
    combined = 2*(s.exp(y)-1+2*m/alpha*(s.exp(x)-1))
    combined += s.exp(z)-1+4*m/beta*(s.exp(x)-1)
    target = k-B*b*F+(3-B)*R(x)+2*R(y)+R(z)
    assert s.cancel(combined-target) == 0
    assert s.limit(B/b, b, 0) == s.Rational(15, 2)
    K = m**3*alpha**2*beta
    assert s.limit((1-729*K/32)/b**2, b, 0) == s.Rational(15, 4)
    quad = 3*F**2/2+(U-3*F)**2+(3*F-2*U)**2/2
    assert s.expand(quad.subs(U, 5*F/2)) == 15*F**2/4
    assert s.expand(quad.subs(U, 0)) == 15*F**2
    print("PASS exact mean and limiting quadratic form")


def oscillator():
    x, k = s.symbols("x k")
    B = s.Function("B", positive=True)(x)
    B1, B2, B3, B4 = [s.diff(B, x, i) for i in range(1, 5)]
    C = B1*B3-B2**2/2-2*k/s.sqrt(B)

    def Ds(f):
        return s.sqrt(B)*s.diff(f, x)

    def reduce(f):
        return s.simplify(f.subs(B4, -k/B**s.Rational(3, 2)))

    assert reduce(s.diff(C, x)) == 0
    assert reduce(Ds(Ds(B2))-B2**2/4-C/2) == 0
    assert reduce(Ds(Ds(s.sqrt(B)))-B2*s.sqrt(B)/2) == 0
    # The energy integrates using the derivative of B B'''.
    assert reduce(C+B2**2/2+k/s.sqrt(B)-s.diff(B*B3, x)) == 0
    D, E = s.symbols("D E")
    cubic = (1-x**2)*(D-E*x)
    assert s.simplify(C.subs({k: 0, B: cubic}).doit()+2*D**2+6*E**2) == 0
    print("PASS first integral, scalar oscillator, Jacobi and affine limit")


def periods():
    q, Q, d, y, v = s.symbols("q Q d y v", real=True)
    speed = (d-q)*(1-(d**2+d*q+q**2)/3)
    assert s.expand(s.diff(speed, q)-(q**2-1)) == 0
    assert s.expand(speed-speed.subs(q, Q)-(q-Q)*((q**2+Q*q+Q**2)/3-1)) == 0
    crossing = (1+d)**2*(1-y)*(1+y-(1+d)*(1+y+y**2)/3)
    assert s.expand(speed.subs(q, (1+d)*y-1)-crossing) == 0
    P = v*s.sqrt(1-v/3)
    assert s.expand(speed-P.subs(v, 1+d)**2+P.subs(v, 1+q)**2) == 0
    # These numerators have the indicated signs throughout -1<v<2.
    for j, rhs in enumerate((1-v/2, (v-4)/12, (v-6)/72), start=1):
        assert s.simplify(s.diff(P, v, j)*(1-v/3)**s.Rational(2*j-1, 2)-rhs) == 0
    print("PASS period and equal-speed identities")


if __name__ == "__main__":
    phase_equations()
    mean_equation()
    oscillator()
    periods()
