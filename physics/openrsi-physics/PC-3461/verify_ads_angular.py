"""Exact checks of the polynomial adjoint and angular gap identities."""

import sympy as sp


def check(label, expression):
    value = sp.cancel(expression)
    if value != 0:
        raise ArithmeticError(f"{label} failed: {sp.factor(value)}")


def adjoint():
    l, h, z = sp.symbols("l h z")
    b = 1-l-h
    c = l*h*b
    d = l*h+b*(l+h)
    q = z**3-z**2+d*z-c
    check("affine Q", q-(z-l)*(z-h)*(z-b))
    check("affine P", z*(sp.diff(q, z)-q/z+2*z*(1-z))-z**2-c)

    chi = 3*h**2*l-h**2+3*h*l**2-4*h*l+2*h-l**2+l-1
    T = (z-h)**2*(l*(h+1)*(h+l-1)*(c*h+2*(c-d*h)*z)+h**2*chi*z**2)
    U = sp.cancel((2*sp.diff(q, z)*T-q*sp.diff(T, z))/z)
    V = sp.expand(10*T-sp.diff(U, z))
    assert U.is_polynomial(z)
    check("affine adjoint remainder", sp.diff(V, z, 4))
    g, u, v = sp.symbols("g u v")
    R = (l-h)*(l-b)
    p = R*u+2*g*(1-g)
    K = 2*g*p*(R**2*v+2*(1-g)*(p-g))
    ref = {g: l, u: 1, v: 0}
    check("affine K", K.subs(ref)-4*c*(d-c))
    for multiplier, variable in [(U, v), (V, u), (-sp.diff(V, z), g)]:
        check("right boundary", multiplier.subs(z, h))
        check("left boundary", multiplier.subs(z, l) -
              h**2*(h-l)*sp.diff(K, variable).subs(ref))


def gap():
    w, y, d, s = sp.symbols("w y d s")
    check("angular square", (w-1)**2*(2*w+1)/w**2 - (1/w**2+2*w-3))
    check("moment square", (d*y-1)**2/y-(d**2*y-2*d+1/y))
    C = 1+s**2/3
    check("moment", 1+s**2-2*s*s/3-C)
    check("mean square root", ((1+s)**3-(1-s)**3)/(6*s)-C)

    m, a = sp.symbols("m a")
    b = 1-3*m
    p = 2*m*(1-m)
    # x coefficient of delta(P) = 2m*a for an affine perturbation.
    check("affine P tilt", (-2*b+2-4*m)*a-2*m*a)
    check("affine P logarithm", 2*m*a/p-a/(1-m))
    l, h = m-a, m+a
    c, d = l*h*(1-l-h), l*h+(1-l-h)*(l+h)
    check("affine K formula", 4*c*(d-c)-8*m*(m*m-a*a)*(1-2*m)*((1-m)**2-a*a))


def affine_length():
    z, c, k, y = sp.symbols("z c k y", positive=True)
    t = z-c/z
    L = (z**2+c)/z**2
    p, q = 6*z**3/(z**2+c), k*z**3/(z**2+c)**3
    H = 1/z
    dt = lambda f: sp.cancel(sp.diff(f, z)/L)
    check("angular coordinate", sp.diff(t, z)-L)
    check("H first derivative", dt(H)+1/(z**2+c))
    check("H second derivative", dt(dt(H))-2*q/k)
    check("Cauchy equality", (p*H)**3*k-6**3*q/H**3)
    check("speed", p**3*q*L**6-216*k)
    D = -sp.diff(t.subs(z, 1/y), y)
    check("inverse derivative", D-y**(-2)-c)
    U = -sp.diff(D, y)
    check("concavity weight", (1/(3*U**sp.Rational(2, 3)*y))**3-y**3/108)


if __name__ == "__main__":
    adjoint()
    gap()
    affine_length()
    print("AdS angular identities verified exactly")
