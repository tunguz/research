"""Checks for INTERIOR_ENDS.md and INTERIOR_SEPARATION.md. Requires SymPy."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check(expr):
    residual = sp.factor(sp.cancel(expr))
    assert residual == 0, residual


def angular():
    # z=1/H, U=-dD/dH, D=-dt/dH. The letters ka, k are cube roots.
    z, u, D, ka, k, a, g, p = sp.symbols("z u D ka k a G P", positive=True)
    dt_dz = D / z**2
    U = 2 * z**3 * u**3
    q = ka**3 * U / (2 * D**3)
    check(q * (z * dt_dz)**3 - (ka * u)**3)
    dt_ds = a * p / g
    check(k / p * z * dt_ds - k * a * z / g)
    check(6 * g**2 / p * dt_ds / z - 6 * a * g / z)
    check((u - 1)**2 * (u + 2) - (u**3 - 3 * u + 2))
    m = sp.Symbol("m")
    check(sp.Rational(1, 8) - m * (1 - 2*m) - 2 * (m - sp.Rational(1, 4))**2)
    bound = (sp.sqrt(sp.Rational(1, 8)) + sp.Rational(1, 4))**2 + sp.Rational(3, 32)
    assert sp.simplify(bound < sp.Rational(1, 2)) is sp.true


def endpoints():
    G, H, B, C, Q, R, W, V = sp.symbols("G H B C Q R W V")
    # H=G', B=G'', C=G''', V=W'
    potential = 28 * G - 6
    data = {G: H, H: B, B: C, Q: R, R: 6 * G - 2,
            W: V, V: -(4 * R * V + potential * W) / Q}

    def diff(expr):
        return sp.cancel(sum(expr.diff(k)*v for k, v in data.items()))

    check(diff(W**2 + Q * V**2 / potential)
          + (7 * R * potential + Q * diff(potential)) * V**2 / potential**2)
    gamma = 2 * G**2 * (1 - G) + R * G * H + Q * G * B - Q * H**2
    p = R * H + 2 * G * (1 - G)
    D = R**2 * B + 2 * (1 - G) * (p - G)
    check(gamma.subs(Q, 0) - G * p)
    dg = diff(gamma)
    check(dg.subs(Q, 0) - 2 * G * (H + R * B))
    # Q (log GP)' has x derivative R gamma'/gamma at the axis.
    J = R * dg.subs(Q, 0)/(G * p) + 2 - 4 * G
    check(J * G * p**2 - 2 * G * p * D)
    # Terminal affine solution G=h x, Q=k x-x^2+h x^3
    x, h, k = sp.symbols("x h k")
    q = k * x - x**2 + h * x**3
    check(gamma.subs({G: h * x, H: h, B: 0, Q: q, R: q.diff(x)}) - h**2 * x**2)


def affine_intersection():
    g, c, x, p, K = sp.symbols("g c x p K")
    q = x + (3 * g - 1) * x**2 + c * x**3
    G = g + c * x
    P = 2 * G * (1 - G) + c * q.diff(x) - q * c**2 / G
    flux = 2 * c / G + P.diff(x) / P
    check(flux.diff(c).subs(c, 0) - (2 - g) / (g * (1 - g)))
    mode = -sp.Rational(10, 3) * (K / (2 * g * p) - 2 * (1 - g) * (p - g))
    check(mode.diff(p) - sp.Rational(10, 3) * (K / (2 * g * p**2) + 2 * (1 - g)))


if __name__ == "__main__":
    angular()
    endpoints()
    affine_intersection()
    print("Angular factors, constant, mode energy, cap and affine intersection verified.")
