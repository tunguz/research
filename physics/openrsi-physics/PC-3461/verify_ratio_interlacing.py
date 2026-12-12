"""Exact constants for RATIO_INTERLACING.md. Limits of the modes are analytic."""

import sympy as s


def check_scaling():
    b, t, u = s.symbols("b t u")
    m, a = (1-b)/3, b*t
    lower, upper = m-a, m+a
    A = lower*upper+2*m*(1-2*m)
    I = lower*upper*(1-2*m)
    D = 3*A-2*I
    assert D.subs(b, 0) == s.Rational(25, 27)
    K = 8*m*(m**2-a**2)*(1-2*m)*((1-m)**2-a**2)
    Kstar = s.Rational(32, 729)
    Kupper = K.subs({b: -u, t: 0})
    assert s.expand(Kupper-K.subs({b: u/2, t: -1})) == 0
    assert s.simplify(s.diff(Kupper, u, 2).subs(u, 0)/Kstar+s.Rational(15, 2)) == 0
    assert s.simplify(s.diff(K, b, 2).subs(b, 0)/Kstar+15*(1+3*t*t)/2) == 0
    assert s.simplify(2*s.diff(Kupper, u, 2).subs(u, 0)/Kstar+15) == 0
    print("PASS affine tilt and upper homogeneous scaling")


def check_normalization():
    l = s.symbols("l", positive=True)
    b = 10/(3*l*(l+1)-8)
    omega = s.sqrt(s.Rational(10, 3))
    A = 1300*s.sqrt(2)/(3*s.sqrt(3)*s.pi)
    C = 6*A/(5*omega**10)

    # Even Legendre degree, hence odd order.
    derivative = -s.sqrt(2*l+1)*s.prod(l+j for j in range(-2, 4))/48
    Wi = (2*b)**3*derivative
    assert s.simplify(s.limit(Wi/s.sqrt(l), l, s.oo)+omega**6*s.sqrt(2)/6) == 0
    sigma = C*s.sqrt(2)/3*Wi/(l-3)
    assert s.simplify(s.limit(-15*b*b*sigma*l**s.Rational(9, 2)/2, l, s.oo)-A) == 0
    print("PASS homogeneous calibration of the affine first variation")


def check_gain():
    omega = s.sqrt(s.Rational(10, 3))
    A = 1300*s.sqrt(2)/(3*s.sqrt(3)*s.pi)
    C = 6*A/(5*omega**10)
    C0 = 3*omega/s.pi
    Wi = -5*omega**4/9
    B = 1/(3*s.sqrt(2))
    ratio_derivative = -C*Wi*B*s.pi/(2*omega)
    assert s.simplify(ratio_derivative-13*s.sqrt(10)/100) == 0
    gain = s.simplify(15*ratio_derivative**2/(8*C0))
    assert s.simplify(gain-169*s.sqrt(30)*s.pi/16000) == 0
    assert s.simplify(15*omega*gain/s.pi) == s.Rational(507, 320)
    print("PASS ratio gain and prescribed-ratio threshold gain")


if __name__ == "__main__":
    check_scaling()
    check_normalization()
    check_gain()
