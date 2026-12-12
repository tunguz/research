#!/usr/bin/env python3
"""Independent exact model of mubF6_s5:000|001|002|004|010 (claim C3 stress check).

Written from scratch (does not import the track's lib).  All Alice rays are
Eisenstein-integer vectors (entries in Z[w], w = exp(2 pi i/3)) after removing
the 1/sqrt(3) normalisation of the Fourier columns, so incidences (orthogonality,
proportionality) are decided EXACTLY.  Special lines = conj(a x b) for every pair
of non-proportional Alice rays (exact, deduplicated by proportionality).

Hermitian 3x3 matrices with entries in Q(w) are encoded as 9 rationals:
  [H00, H11, H22, Re H01, s H01, Re H02, s H02, Re H12, s H12]
where an entry is  r + i*sqrt(3)*s  (r, s rational).
"""
import itertools
from fractions import Fraction as Fr

import numpy as np

W = np.exp(2j * np.pi / 3)


# ---------------------------------------------------------------- Z[w] arithmetic, x = (a, b) = a + b w
def emul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def esub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def econj(x):
    a, b = x
    return (a - b, -b)


def eiszero(x):
    return x[0] == 0 and x[1] == 0


def ec(x):
    return complex(x[0] + x[1] * W)


def ers(x):
    """(r, s) with x = r + i sqrt(3) s, exact rationals (x may have Fraction parts)."""
    a, b = x
    return (Fr(a) - Fr(b) / 2, Fr(b) / 2)


ONE = (1, 0)
ZERO = (0, 0)
Z6 = (1, 1)          # exp(i pi/3) = 1 + w


def epow(x, k):
    r = ONE
    for _ in range(k):
        r = emul(r, x)
    return r


def vdot(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = eadd(s, emul(econj(a), b))
    return s


def cross(a, b):
    return (esub(emul(a[1], b[2]), emul(a[2], b[1])),
            esub(emul(a[2], b[0]), emul(a[0], b[2])),
            esub(emul(a[0], b[1]), emul(a[1], b[0])))


def vconj(a):
    return tuple(econj(x) for x in a)


def perp(a, b):
    return vconj(cross(a, b))


def proportional(u, v):
    return all(eiszero(x) for x in cross(u, v))


def norm2(u):
    n = vdot(u, u)
    assert n[1] == 0
    return n[0]


def vc(u):
    return np.array([ec(x) for x in u])


# ---------------------------------------------------------------- configuration
EXPS = [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 1, 0)]
NAME = 'mubF6_s5:000|001|002|004|010'


def build_config(exps=EXPS):
    """Settings: std basis, then diag(z6^e) F for e in exps; outcome j = column j
    of diag(z6^e) F with F_ij = w^(ij)/sqrt(3) (normalisation dropped)."""
    bases = [[tuple(ONE if i == k else ZERO for i in range(3)) for k in range(3)]]
    for e in exps:
        B = []
        for j in range(3):
            B.append(tuple(emul(epow(Z6, e[i]), epow((0, 1), (i * j) % 3)) for i in range(3)))
        bases.append(B)
    return bases


class Model:
    def __init__(self, bases):
        self.bases = bases
        self.m = len(bases)
        self.rays = [v for B in bases for v in B]
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        # exact checks: orthonormal bases, pairwise distinct rays across settings
        for B in bases:
            for a, b in itertools.combinations(B, 2):
                assert eiszero(vdot(a, b))
        self.distinct = all(not proportional(self.rays[s], self.rays[t])
                            for s, t in itertools.combinations(range(len(self.rays)), 2))
        fix = [[0] * 3 for _ in range(self.m)]
        for i, w in enumerate(self.words):
            for x, o in enumerate(w):
                fix[x][o] |= 1 << i
        self.fix = fix
        # special lines
        lines = []
        for s, t in itertools.combinations(range(len(self.rays)), 2):
            a, b = self.rays[s], self.rays[t]
            if proportional(a, b):
                continue
            p = perp(a, b)
            if not any(proportional(p, q) for q in lines):
                lines.append(p)
        self.lines = lines
        self.line_inc = [[s for s, a in enumerate(self.rays) if eiszero(vdot(a, v))] for v in lines]
        self.line_mask = []
        for inc in self.line_inc:
            mk = 0
            for s in inc:
                x, o = self.slot[s]
                mk |= fix[x][o]
            self.line_mask.append(mk)
        # planes a^perp, one per distinct Alice ray (all rays distinct here)
        self.plane_ray = list(range(len(self.rays)))
        self.plane_mask = []
        for s in self.plane_ray:
            mk = 0
            for t, b in enumerate(self.rays):
                if proportional(self.rays[s], b):
                    x, o = self.slot[t]
                    mk |= fix[x][o]
            self.plane_mask.append(mk)
        # exact basis of a^perp: the other two rays of a's basis
        self.plane_basis = []
        for s in self.plane_ray:
            x, o = self.slot[s]
            self.plane_basis.append([self.bases[x][oo] for oo in range(3) if oo != o])

    def gens_containing(self, mask):
        L = [i for i, mk in enumerate(self.line_mask) if mk & mask == mask]
        P = [i for i, mk in enumerate(self.plane_mask) if mk & mask == mask]
        return L, P


# ---------------------------------------------------------------- Hermitian encodings
def herm9_outer(u):
    """u u^dagger / |u|^2 as 9 exact rationals."""
    n = Fr(norm2(u))
    out = []
    for i in range(3):
        d = emul(u[i], econj(u[i]))
        assert d[1] == 0
        out.append(Fr(d[0]) / n)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        r, s = ers(emul(u[i], econj(u[j])))
        out += [r / n, s / n]
    return out


def herm9_from_entries(H):
    """H: 3x3 list of (r, s) pairs (exact)."""
    out = [H[0][0][0], H[1][1][0], H[2][2][0]]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        out += [H[i][j][0], H[i][j][1]]
    return out


IDENT9 = [Fr(1), Fr(1), Fr(1), Fr(0), Fr(0), Fr(0), Fr(0), Fr(0), Fr(0)]


def herm9_to_complex(h):
    s3 = np.sqrt(3.0)
    H = np.zeros((3, 3), dtype=complex)
    H[0, 0], H[1, 1], H[2, 2] = float(h[0]), float(h[1]), float(h[2])
    k = 3
    for i, j in ((0, 1), (0, 2), (1, 2)):
        H[i, j] = float(h[k]) + 1j * s3 * float(h[k + 1])
        H[j, i] = np.conj(H[i, j])
        k += 2
    return H
