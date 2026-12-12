"""Exact algebra for AFFINE_SIGN.md. The lobe comparison is analytic."""

import sympy as s


def check_primitive():
    u, A, I = s.symbols("u A I")
    B = u**3-u**2+A*u-I
    R = B.diff(u)
    f, g = B*u, 3*u*R-5*B
    for j in (2, 1, 0, -1):
        f, g = (s.expand((j-4)*R*f+B*(f.diff(u)+g)),
                s.expand(j*R*g+B*g.diff(u)-(28*u-6)*f))
    factor = 4*(3*A-2*I)*B**2
    assert s.expand(f-factor*B) == 0
    assert s.expand(g-3*factor*R) == 0
    x, b, a = s.symbols("x b a")
    m = (1-b)/3
    assert s.expand(B.subs({A: m**2-a**2+2*m*(1-2*m),
                            I: (m**2-a**2)*(1-2*m), u: m+a*x})
                    - a**2*(1-x**2)*(b-a*x)) == 0
    print("PASS affine fourth primitive")


def check_cubic():
    # Differentiation in s modulo the two second-order equations.
    h, k, y, v, p, r, j = s.symbols("h k y v p r j")
    V = s.Rational(10, 3)-35*p/4

    def deriv(u):
        return s.expand(k*u.diff(h)+3*p*h*u.diff(k)/4
                        + v*u.diff(y)-V*y*u.diff(v)
                        + r*u.diff(p)+j*u.diff(r))

    w = (138*p-80)*k-39*r*h/2
    left = (h*v-5*k*y)*(5*y*y-4*deriv(deriv(y*y)))
    # The whole difference is an exact derivative.
    boundary = (h*(5-8*V)*y**3/3 - 8*h*y*v*v
                + 24*k*y*y*v - 6*p*h*y**3)
    assert s.expand(left-8*w*y**3/9-deriv(boundary)) == 0
    test = y**3
    assert s.expand(deriv(deriv(deriv(deriv(test))))
                    +10*deriv(V*deriv(test))+(9*V**2+3*deriv(deriv(V)))*test) == 0
    print("PASS cubic variation and symmetric cube equation")


def check_reduction():
    z, H, b, d, f = s.symbols("z H b d f")
    p = z*z+2*b/3
    V = s.Rational(10, 3)-35*p/4

    def deriv(u):
        result = (-H*u.diff(z)-2*z*(z*z+b)*u.diff(H)
                  -f*(H-d)*u.diff(f)/(2*z))
        return s.expand(s.expand(result).subs(H**2, z**4+2*b*z*z+d*d))

    def op(u):
        return s.expand(deriv(deriv(deriv(deriv(u))))
                        +10*deriv(V*deriv(u))+(9*V**2+3*deriv(deriv(V)))*u)

    assert s.expand(deriv(deriv(f))-3*p*f/4) == 0
    assert s.expand(deriv(p)*f-4*z*z*deriv(f)+2*d*z*f) == 0
    N0 = s.Matrix([[100-1000*b/3+832*b*b/3-48*d*d, (200-320*b)*d/3],
                    [(160*b-50)*d, 100-200*b+64*b*b-208*d*d]])
    N1 = s.Matrix([[320*b-400, -320*d], [240*d, -320*b-400]])
    pair = s.Matrix([[deriv(f), z*f]])
    result = pair*(N0+z*z*N1)
    for i in range(2):
        assert s.expand(result[i]-op(pair[i])) == 0
    delta = 25-16*b*b+12*d*d
    assert s.expand(N1.det()-6400*delta) == 0
    coeff = s.Matrix([92*b-80, 39*d])+N0*N1.inv()*s.Matrix([-60, 0])
    C1 = 5*(325-270*b-264*b*b+128*b**3+(198-144*b)*d*d)/delta
    C2 = 2025*d/(2*delta)
    assert s.cancel(coeff[0]+C1) == 0
    assert s.cancel(coeff[1]-C2) == 0
    print("PASS parity reduction and both symmetric cube tests")


def check_bounds():
    t, x = s.symbols("t x")
    B = (1-x*x)*(1-t*x)
    u = (1-t*x)**(-s.Rational(7, 2))
    op = -B*u.diff(x, 2)-4*B.diff(x)*u.diff(x)-14*B.diff(x, 2)*u/3
    assert s.simplify(op/u-s.Rational(28, 3)+7*t*t*(1-x*x)/(4*(1-t*x))) == 0
    for b, d, bound in ((s.Rational(2, 5), s.Rational(2, 5), s.Rational(1, 2)),
                        (s.Rational(3, 10), s.Rational(20, 89), s.Rational(1, 4))):
        assert 0 < 405*d < 2*bound*(325-270*b-264*b**2)
    print("PASS ground-state test and weight inequalities")


if __name__ == "__main__":
    check_primitive()
    check_cubic()
    check_reduction()
    check_bounds()
