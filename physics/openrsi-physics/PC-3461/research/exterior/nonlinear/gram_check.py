"""Exact reduction check on Kerr and numerical test of the Gram residual.

Run from this directory with assertions enabled. The independent symbolic
calculation keeps the horizon size, both base coordinates and spin variable
relation exact. The array implementation is tested separately.
"""
import numpy as np
import sympy as sp
from gram import einstein, normalized


def kerr(s, x, u):
    """Kerr in time T = m a t and original base coordinates x=r^2, u=cosθ."""
    m = 2*s*(1+s)**2
    d = s**2*(1+2*s)
    e = m*d
    B = (x-s)**2*(x+1+2*s)
    h = 1-u**2
    C = sp.Matrix([[1, 0, 0], [0, 1, u/2], [0, 0, 1]])
    K = sp.Matrix([[(-x-1+m/x)/e, -1/x], [-1/x, x+d/x]])
    G = C.T * sp.diag(K, x*h/4) * C
    return G, x/4, B, h


def exact():
    s, x, u = sp.symbols('s x u')
    G, f, B, h = kerr(s, x, u)
    def check(entries):
        for entry in entries:
            if sp.cancel(entry) != 0:
                raise ArithmeticError(sp.factor(entry))
    coords = (x, u)
    w = (B, h)
    inv = G.inv().applyfunc(sp.factor)
    A = [(inv*G.diff(v)).applyfunc(sp.factor) for v in coords]
    n = [f.diff(v)/(2*f) for v in coords]
    sig = [b.diff(v)/(2*b) for v, b in zip(coords, w)]
    check([a.trace()-2*t for a, t in zip(A, sig)])
    # Coordinate T=ma*t multiplies the mixed (time,angle) entries by ma.
    # sqrt(-det(G)) is correspondingly divided by ma.
    e = 2*s**3*(1+s)**2*(1+2*s)
    check([B*A[0][0,1]+2*e, B*A[0][0,2]+u*e])
    # The two square-root weights in ∂z and ∂θ enter through their squares.
    div = sum((b*(a.diff(v)+2*t*a) for a, b, v, t in zip(A, w, coords, sig)),
              sp.zeros(3))
    check(div-8*f*sp.eye(3))
    scalar = 4*f - sum(b*(q.diff(v)+2*t*q)
                       for b, q, v, t in zip(w, n, coords, sig))
    for i in range(2):
        for j in range(i, 2):
            # Divide each row by the signed square-root Jacobian factors.
            res = (n[i]*sig[j]+n[j]*sig[i]-sig[i].diff(coords[j])
                   - sp.trace(A[i]*A[j])/4)
            if i == j:
                res += scalar/w[i]-sig[i]**2
            check([res])
    print('PASS  exact Kerr–AdS₅, Gram and three base equations for arbitrary s')


def numeric_kerr():
    s = sp.Rational(7, 5)
    x, u = sp.symbols('x u')
    G, f, B, h = kerr(s, x, u)
    h = sp.diag(f/B, f/h)
    def jet(field):
        return sp.lambdify((x, u), (field, [field.diff(v) for v in (x, u)],
                                 [[field.diff(v, t) for t in (x, u)]
                                  for v in (x, u)]), 'numpy')
    tests = [(a, b) for a in (1.6, 2., 5., 53.) for b in (-.94, -.23, .49)]
    def transform(field):
        fn = jet(field)
        return tuple(map(np.asarray,zip(*(fn(*p) for p in tests))))
    g, q = transform(G), transform(h)
    res = normalized(g[0], q[0], *einstein(*g, *q))
    err = max(abs(b).max() for b in res)
    assert err < 1.e-9, err
    print('PASS  array Kerr residual, max component', err)
    # Keep Kerr G, change only the overall base scale by a factor of two.
    # The resulting residual is 2g in every orthonormal frame.
    shifted = tuple(2*a for a in q)
    a,b = normalized(g[0], shifted[0], *einstein(*g, *shifted))
    assert abs(a-2*np.diag([-1,1,1])).max() < 1.e-9
    assert abs(b-2*np.eye(2)).max() < 1.e-9
    print('PASS  manufactured nonzero residual in orthonormal frame')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Leave Python assertions enabled.')
    exact()
    numeric_kerr()
