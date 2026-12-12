#!/usr/bin/env python3
"""Exact multivariate polynomials with Gaussian-rational coefficients (standard library only).

Variables are REAL: by default the nine real coordinates of a Hermitian 3x3 matrix
    B = [[d0, a01 + i b01, a02 + i b02],
         [a01 - i b01, d1, a12 + i b12],
         [a02 - i b02, a12 - i b12, d2]].
A polynomial is a dict  monomial(tuple of 9 exponents) -> (re, im)  with re, im int or Fraction.
Complex conjugation therefore conjugates the coefficients only.
"""
from fractions import Fraction

NAMES = ['d0', 'd1', 'd2', 'a01', 'b01', 'a02', 'b02', 'a12', 'b12']
NV = len(NAMES)
ZERO_MONO = (0,) * NV


def _norm(c):
    if isinstance(c, Fraction) and c.denominator == 1:
        return c.numerator
    return c


class Poly:
    __slots__ = ('t',)

    def __init__(self, terms=None):
        self.t = {}
        if terms:
            for m, (re, im) in terms.items():
                if re != 0 or im != 0:
                    self.t[m] = (_norm(re), _norm(im))

    # ---- constructors
    @staticmethod
    def const(re, im=0):
        return Poly({ZERO_MONO: (re, im)})

    @staticmethod
    def var(k):
        m = [0] * NV
        m[k] = 1
        return Poly({tuple(m): (1, 0)})

    # ---- basic ops
    def is_zero(self):
        return not self.t

    def copy(self):
        p = Poly()
        p.t = dict(self.t)
        return p

    def __add__(self, o):
        r = dict(self.t)
        for m, (a, b) in o.t.items():
            if m in r:
                c, d = r[m]
                c, d = c + a, d + b
                if c == 0 and d == 0:
                    del r[m]
                else:
                    r[m] = (c, d)
            else:
                r[m] = (a, b)
        p = Poly()
        p.t = r
        return p

    def __neg__(self):
        p = Poly()
        p.t = {m: (-a, -b) for m, (a, b) in self.t.items()}
        return p

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            if o == 0:
                return Poly()
            p = Poly()
            p.t = {m: (_norm(a * o), _norm(b * o)) for m, (a, b) in self.t.items()}
            return p
        r = {}
        for m1, (a, b) in self.t.items():
            for m2, (c, d) in o.t.items():
                m = tuple(x + y for x, y in zip(m1, m2))
                re = a * c - b * d
                im = a * d + b * c
                if m in r:
                    e, f = r[m]
                    r[m] = (e + re, f + im)
                else:
                    r[m] = (re, im)
        p = Poly()
        p.t = {m: (_norm(a), _norm(b)) for m, (a, b) in r.items() if a != 0 or b != 0}
        return p

    __rmul__ = __mul__

    def scale(self, re, im=0):
        return self * Poly.const(re, im)

    def conj(self):
        p = Poly()
        p.t = {m: (a, -b) for m, (a, b) in self.t.items()}
        return p

    def re(self):
        p = Poly()
        p.t = {m: (a, 0) for m, (a, b) in self.t.items() if a != 0}
        return p

    def im(self):
        p = Poly()
        p.t = {m: (b, 0) for m, (a, b) in self.t.items() if b != 0}
        return p

    def __eq__(self, o):
        return (self - o).is_zero()

    def degree(self):
        return max((sum(m) for m in self.t), default=-1)

    def is_homogeneous(self):
        return len({sum(m) for m in self.t}) <= 1

    def leading(self):
        """Lex-leading monomial (with respect to the variable order)."""
        return max(self.t)

    def divexact(self, g):
        """Return q with self == q*g, or None if g does not divide self (lex division)."""
        if g.is_zero():
            return None
        lm_g = g.leading()
        a, b = g.t[lm_g]
        den = a * a + b * b
        inv = (Fraction(a, 1) / den, Fraction(-b, 1) / den)
        rem = self.copy()
        q = Poly()
        while not rem.is_zero():
            lm = rem.leading()
            if any(x < y for x, y in zip(lm, lm_g)):
                return None
            c, d = rem.t[lm]
            coef = (c * inv[0] - d * inv[1], c * inv[1] + d * inv[0])
            mono = tuple(x - y for x, y in zip(lm, lm_g))
            term = Poly({mono: coef})
            q = q + term
            rem = rem - term * g
        return q

    # ---- serialisation
    def to_json(self):
        out = []
        for m in sorted(self.t):
            a, b = self.t[m]
            out.append([list(m), str(a), str(b)])
        return out

    @staticmethod
    def from_json(lst):
        p = Poly()
        for m, a, b in lst:
            a, b = Fraction(a), Fraction(b)
            if a != 0 or b != 0:
                p.t[tuple(m)] = (_norm(a), _norm(b))
        return p

    def __repr__(self):
        if not self.t:
            return '0'
        parts = []
        for m in sorted(self.t, reverse=True):
            a, b = self.t[m]
            mon = '*'.join(f'{NAMES[k]}^{e}' if e > 1 else NAMES[k] for k, e in enumerate(m) if e)
            co = f'({a}{"+" if b >= 0 else "-"}{abs(b)}i)' if b != 0 else f'{a}'
            parts.append(co + ('*' + mon if mon else ''))
        return ' + '.join(parts)


# ---------------------------------------------------------------- the matrix B
def matB():
    v = [Poly.var(k) for k in range(NV)]
    i = Poly.const(0, 1)
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = v
    B01 = a01 + i * b01
    B02 = a02 + i * b02
    B12 = a12 + i * b12
    return [[d0, B01, B02], [B01.conj(), d1, B12], [B02.conj(), B12.conj(), d2]]


def matmul(X, Y):
    return [[X[r][0] * Y[0][c] + X[r][1] * Y[1][c] + X[r][2] * Y[2][c] for c in range(3)] for r in range(3)]


def matvec(X, v):
    return [X[r][0] * v[0] + X[r][1] * v[1] + X[r][2] * v[2] for r in range(3)]


def adjugate(X):
    def m(r1, r2, c1, c2):
        return X[r1][c1] * X[r2][c2] - X[r1][c2] * X[r2][c1]
    # adj = transpose of cofactor matrix
    C = [[m(1, 2, 1, 2), -m(1, 2, 0, 2), m(1, 2, 0, 1)],
         [-m(0, 2, 1, 2), m(0, 2, 0, 2), -m(0, 2, 0, 1)],
         [m(0, 1, 1, 2), -m(0, 1, 0, 2), m(0, 1, 0, 1)]]
    return [[C[c][r] for c in range(3)] for r in range(3)]


def det3(X):
    return (X[0][0] * (X[1][1] * X[2][2] - X[1][2] * X[2][1])
            - X[0][1] * (X[1][0] * X[2][2] - X[1][2] * X[2][0])
            + X[0][2] * (X[1][0] * X[2][1] - X[1][1] * X[2][0]))


def cross(x, y):
    return [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]


def conjv(v):
    return [p.conj() for p in v]


def herm(x, y):
    """x^* y."""
    return x[0].conj() * y[0] + x[1].conj() * y[1] + x[2].conj() * y[2]


def unit(i):
    return [Poly.const(1) if k == i else Poly() for k in range(3)]


class Algebra:
    """Variable matrix X (Hermitian PD).  mode 'B': K acts as X;  mode 'A': K acts as X^{-1}.

    M(n) is a positive multiple of the coordinate matrix of K^n:
      mode B: X^n (n > 0), adj(X)^|n| (n < 0);   mode A: adj(X)^n (n > 0), X^|n| (n < 0).
    Positive atoms (all > 0 for PD X): d_i = X_ii, m_ij principal 2x2 minors, det,
    q_i = (X^2)_ii, n_ij principal 2x2 minors of X^2, p_i = (adj(X)^2)_ii.
    """

    def __init__(self, mode='B'):
        self.mode = mode
        self.B = matB()
        self.A = adjugate(self.B)
        self.pos = {1: self.B}
        self.neg = {1: self.A}
        X = self.B
        X2 = matmul(X, X)
        A2 = matmul(self.A, self.A)
        self.pos[2] = X2
        self.neg[2] = A2

        def mnr(Y, i, j):
            return Y[i][i] * Y[j][j] - Y[i][j] * Y[j][i]
        self.atoms = {
            'd0': X[0][0], 'd1': X[1][1], 'd2': X[2][2],
            'm01': mnr(X, 0, 1), 'm02': mnr(X, 0, 2), 'm12': mnr(X, 1, 2),
            'det': det3(X),
            'q0': X2[0][0], 'q1': X2[1][1], 'q2': X2[2][2],
            'n01': mnr(X2, 0, 1), 'n02': mnr(X2, 0, 2), 'n12': mnr(X2, 1, 2),
            'p0': A2[0][0], 'p1': A2[1][1], 'p2': A2[2][2],
        }

    def _pow(self, n):
        while n not in self.pos:
            k = max(self.pos)
            self.pos[k + 1] = matmul(self.pos[k], self.B)
        return self.pos[n]

    def _adjpow(self, n):
        while n not in self.neg:
            k = max(self.neg)
            self.neg[k + 1] = matmul(self.neg[k], self.A)
        return self.neg[n]

    def M(self, n):
        if n == 0:
            return None
        if self.mode == 'A':
            n = -n
        if n > 0:
            return self._pow(n)
        return self._adjpow(-n)

    def apply(self, n, v):
        X = self.M(n)
        if X is None:
            return v
        return matvec(X, v)

    def atom_product(self, names):
        p = Poly.const(1)
        for nm in names:
            p = p * self.atoms[nm]
        return p
