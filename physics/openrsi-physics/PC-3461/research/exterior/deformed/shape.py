"""Quadratic polar equations in a moving equal-spin reference."""
import sys
from pathlib import Path
from functools import lru_cache

import sympy as p

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import response as eq

t, R = eq.t, eq.R
D = eq.D
tr = p.trace
br = eq.comm
mu = p.Symbol("mu")


def dot(A):
    return t * (1-t) * A.diff(t) + (t**3/3-R) * A.diff(R)


def tf(A):
    return A - tr(A) * p.eye(3)/3


def current(A):
    return dot(A) + (1+t)*A - br(D, A)


class Seed:
    """Single primary ell and its self-coupling, with no first-order spin split."""

    def __init__(self, ell, k1, s1=0):
        self.ell = ell
        self.L = ell*(ell+1)
        self.degrees = range(2, 2*ell+1, 2)
        self.s = s = p.Rational(self.L-6, 10)
        self.s1 = s1
        self.h = 1 + 3*s
        self.xi = (1-t)/self.h
        self.Z, self.C = [a.subs(eq.s, s) for a in eq.operators()]
        self.Y = eq.closed_form().subs(eq.s, s)
        Y, Z, C = self.Y, self.Z, self.C
        self.P = V = (dot(Y) + br(Z-D, Y)).applyfunc(p.cancel)
        self.k1 = k1
        assert p.cancel(dot(k1) + tr(Z*Y)/2) == 0
        assert p.cancel((self.L-2)*k1.subs({t: 0, R: 0})
                        - self.h * tr(C*Y).subs({t: 0, R: 0})) == 0
        assert ((1-t)*Y*Y).applyfunc(p.cancel).subs(
            {t: 1, R: p.Rational(1, 3)}).is_zero_matrix

        self.driven = (tf(C*Y*Y)/2 - current(br(V, Y))/2 - dot(k1)*V
                       + tr(V*Y)*Z/4 - self.L*self.xi*k1*Y).applyfunc(p.cancel)
        a = p.cancel(-tr(Y*Y)/4)
        self.lapse = (2*a*tf(C) - ((2+t)*a-dot(a))*Z).applyfunc(p.cancel)
        assert all(p.denom(x).is_Integer for x in [*self.driven, *self.lapse])

        H = p.legendre(ell, mu)
        b = p.symbols("b:" + str(ell))
        poly = (H.diff(mu)**2 - sum(b[i]*p.legendre(j, mu).diff(mu, 2)
                                    for i, j in enumerate(self.degrees))).as_poly(mu)
        solution = p.solve(poly.all_coeffs(), b)
        self.angular = {}
        for i, j in enumerate(self.degrees):
            basis = p.legendre(j, mu)
            f = p.integrate(H**2*basis, (mu, -1, 1))*(2*j+1)/2
            self.angular[j] = f, solution[b[i]]

    @lru_cache(None)
    def system(self, j):
        v = p.Matrix(p.symbols("v:18"))
        U, Q = [p.Matrix(3, 3, v[i:i+9]) for i in (0, 9)]
        Z, C = self.Z, self.C
        A = p.Matrix(list(Q-br(Z-D, U)) + list(-(1+t)*Q + br(D, Q)
                     + j*(j+1)*self.xi*U + tr(Z*U)*Z/2 + tf(C*U))).jacobian(v)
        c, b = self.angular[j]
        source = c*self.driven + b*self.lapse
        if j == self.ell:
            source -= 10*self.s1*self.xi*self.Y
        F = p.Matrix([0]*9 + list(source)).applyfunc(p.cancel)
        return A.applyfunc(p.expand), F

    def horizon(self, j):
        A, F = self.system(j)
        A0 = A.subs(t, 0)
        F0 = F.subs({t: 0, R: 0})
        assert all(q <= 0 for q in A0.charpoly().as_poly().ground_roots())
        if j == self.ell:
            null, = A0.T.nullspace()
            assert (null.T*F0)[0] == 0
            assert (null.T*p.Matrix([0]*9 + list(self.Y.subs({t: 0, R: 0}))))[0] != 0
            # Fix the amplitude convention at quadratic order.
            return A0.col_join(p.eye(18)[4, :]).gauss_jordan_solve(
                (-F0).col_join(p.zeros(1, 1)))[0]
        return -A0.inv() * F0
