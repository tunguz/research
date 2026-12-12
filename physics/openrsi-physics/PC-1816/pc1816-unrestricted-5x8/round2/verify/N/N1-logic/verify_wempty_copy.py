#!/usr/bin/env python3
"""STANDALONE EXACT checker for the W-emptiness certificates of track N.
Standard library only (fractions); no floating point is used in any check.

Claim certified for each entry (lib, idx):
  with Alice's projective measurements given (as steered rays) by the bases
  idx of library lib, NO shared two-qutrit state (pure or mixed, any Schmidt
  rank) and NO choice of Bob POVMs, with any number of Bob settings, gives a
  game that the quantum strategy wins with probability 1 while no classical
  strategy does.

Certificate: words w_1..w_r (one outcome per Alice setting) and Hermitian
3x3 matrices H_1..H_r such that
  (a) H_j is positive semidefinite on the plane a^perp of every ray a of w_j,
  (b) S = -(H_1 + ... + H_r) is positive definite.
Proof.  Let G >= 0, G != 0 be the Alice-side operator of the steered picture
(G = transpose of Alice's reduced state for a pure state; a mixed state is
replaced by a pure component, whose support only shrinks).  If some Bob
setting y excludes w_j, refine its effects into rank-one terms b b^dag
(sum = G); each term annihilates some ray a of w_j, i.e. b lies in a^perp, so
b^dag H_j b >= 0 by (a); summing, tr(G H_j) >= 0.  If every w_j were excluded
by some setting, tr(G (H_1+...+H_r)) >= 0, contradicting (b) (tr(G S) > 0).
So some w_j is excluded by no Bob setting: Alice answering by w_j and Bob, on
each setting y, by an outcome b_y whose effect has positive overlap with every
ray of w_j (it exists because w_j is not excluded by y) wins every question
pair that has positive quantum probability, i.e. wins the game (whose
predicate is the support of the quantum distribution) with certainty.

Fields.  e57: entries of rays and H in Q(omega), omega = exp(2 pi i/3),
stored as [p, q] = p + q*omega.  real2, gauss2: Q(i), [p, q] = p + q*i.
u12: rays in Z[zeta], zeta = exp(i pi/6) (coordinates on 1, zeta, zeta^2,
zeta^3, zeta^4 = zeta^2 - 1), H entries in Q(i) stored as [p, q] = p + q*i
(i = zeta^3); real elements of Q(zeta) are a + b*sqrt(3) (exact sign test).

Library reconstruction (exact, mirrors search/library_sweep.py):
  e57   : entries in {0} u {6th roots of unity}, in the order 0, 1, e^{i pi/3}, ...
  u12   : entries in {0} u {12th roots of unity}, in the order 0, zeta^0..zeta^11,
  gauss2: entries in {0, 1, -1, i, -i, 1+i, 1-i, -1+i, -1-i},
  real2 : entries in {0, 1, -1, 2, -2};
rays = nonzero vectors of itertools.product(vals, repeat=3) up to scalar
multiples (first representative kept, exact proportionality test); bases =
triples i<j<k of pairwise orthogonal rays (exact Hermitian inner product),
in lexicographic order.  Words index the outcomes in the order of the
basis triple.

Usage: python3 -B verify_wempty.py results/wcerts.json [more files...]
"""
import itertools
import json
import sys
from fractions import Fraction


class Q:
    """p + q*tau with tau = omega (tau^2 = -1 - tau) or tau = i (tau^2 = -1)."""
    __slots__ = ('p', 'q', 'eis')

    def __init__(self, p, q=0, eis=False):
        self.p = Fraction(p)
        self.q = Fraction(q)
        self.eis = eis

    def __add__(self, o):
        return Q(self.p + o.p, self.q + o.q, self.eis)

    def __sub__(self, o):
        return Q(self.p - o.p, self.q - o.q, self.eis)

    def __neg__(self):
        return Q(-self.p, -self.q, self.eis)

    def __mul__(self, o):
        if self.eis:
            return Q(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p - self.q * o.q, True)
        return Q(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p, False)

    def conj(self):
        if self.eis:
            return Q(self.p - self.q, -self.q, True)
        return Q(self.p, -self.q, False)

    def iszero(self):
        return self.p == 0 and self.q == 0

    def isreal(self):
        return self.q == 0

    def nonneg(self):
        assert self.isreal()
        return self.p >= 0

    def pos(self):
        assert self.isreal()
        return self.p > 0

    def zero_like(self):
        return Q(0, 0, self.eis)

    def one_like(self):
        return Q(1, 0, self.eis)

    def __eq__(self, o):
        return self.p == o.p and self.q == o.q and self.eis == o.eis

    def __hash__(self):
        return hash((self.p, self.q, self.eis))


class Z12:
    """c0 + c1 z + c2 z^2 + c3 z^3, z = exp(i pi/6), z^4 = z^2 - 1."""
    __slots__ = ('c',)

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c = (Fraction(c0), Fraction(c1), Fraction(c2), Fraction(c3))

    def __add__(self, o):
        return Z12(*[a + b for a, b in zip(self.c, o.c)])

    def __sub__(self, o):
        return Z12(*[a - b for a, b in zip(self.c, o.c)])

    def __neg__(self):
        return Z12(*[-a for a in self.c])

    def __mul__(self, o):
        a, b = self.c, o.c
        d = [0] * 7
        for i in range(4):
            if a[i] == 0:
                continue
            for j in range(4):
                if b[j] != 0:
                    d[i + j] += a[i] * b[j]
        # x^4 = x^2 - 1, x^5 = x^3 - x, x^6 = -1
        return Z12(d[0] - d[4] - d[6], d[1] - d[5], d[2] + d[4], d[3] + d[5])

    def conj(self):
        c0, c1, c2, c3 = self.c
        return Z12(c0 + c2, c1, -c2, -c1 - c3)

    def iszero(self):
        return all(x == 0 for x in self.c)

    def isreal(self):
        return self.c[2] == 0 and self.c[1] == -2 * self.c[3]

    def _ab(self):
        assert self.isreal()
        return self.c[0], -self.c[3]          # value a + b*sqrt(3)

    def nonneg(self):
        a, b = self._ab()
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return a == 0 and b == 0
        if a >= 0:
            return a * a >= 3 * b * b
        return 3 * b * b >= a * a

    def pos(self):
        return self.nonneg() and not self.iszero()

    def zero_like(self):
        return Z12()

    def one_like(self):
        return Z12(1)

    def __eq__(self, o):
        return self.c == o.c


FIELD_NAME = {'e57': 'Q(omega)', 'gauss2': 'Q(i)', 'real2': 'Q(i)', 'u12': 'Q(zeta12), H in Q(i)'}


def h_entry(lib, p, q):
    p, q = Fraction(p), Fraction(q)
    if lib == 'e57':
        return Q(p, q, True)
    if lib in ('gauss2', 'real2'):
        return Q(p, q, False)
    if lib == 'u12':
        return Z12(p, 0, 0, q)                 # p + q*i, i = zeta^3
    raise ValueError(lib)


def lib_values(lib):
    if lib == 'e57':
        # [0] + [exp(2 pi i k/6) for k in 0..5]; exp(i pi/3) = 1 + omega, exp(2 pi i/3) = omega, ...
        pq = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
        return [Q(p, q, True) for p, q in pq]
    if lib == 'gauss2':
        pq = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
        return [Q(p, q, False) for p, q in pq]
    if lib == 'real2':
        return [Q(p, 0, False) for p in (0, 1, -1, 2, -2)]
    if lib == 'u12':
        zk = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, 1, 0), (0, -1, 0, 1),
              (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1), (1, 0, -1, 0), (0, 1, 0, -1)]
        return [Z12()] + [Z12(*c) for c in zk]
    raise ValueError('library %s not supported by the exact checker' % lib)


def herm(u, v):
    s = u[0].zero_like()
    for a, b in zip(u, v):
        s = s + a.conj() * b
    return s


def proportional(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if not (u[i] * v[j] - u[j] * v[i]).iszero():
                return False
    return True


_CACHE = {}


def library(lib):
    if lib in _CACHE:
        return _CACHE[lib]
    vals = lib_values(lib)
    rays = []
    for v in itertools.product(vals, repeat=3):
        if all(x.iszero() for x in v):
            continue
        v = list(v)
        if not any(proportional(v, r) for r in rays):
            rays.append(v)
    n = len(rays)
    orth = [[herm(rays[i], rays[j]).iszero() for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    _CACHE[lib] = (rays, bases)
    return rays, bases


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def plane(a):
    """Two Hermitian-orthogonal nonzero vectors spanning a^perp (exact)."""
    ac = [x.conj() for x in a]
    one, zero = a[0].one_like(), a[0].zero_like()
    for k in range(3):
        e = [one if i == k else zero for i in range(3)]
        u = cross(ac, e)
        if not all(x.iszero() for x in u):
            v = cross(ac, [x.conj() for x in u])
            return u, v
    raise ValueError('zero ray')


def form(H, u, v):
    s = u[0].zero_like()
    for i in range(3):
        for j in range(3):
            s = s + u[i].conj() * H[i][j] * v[j]
    return s


def psd_on(H, u, v):
    a = form(H, u, u)
    c = form(H, v, v)
    b = form(H, u, v)
    det = a * c - b * b.conj()
    assert a.isreal() and c.isreal() and det.isreal()
    return a.nonneg() and c.nonneg() and det.nonneg()


def check_entry(c):
    lib, idx = c['lib'], c['idx']
    assert c['field'] == FIELD_NAME[lib], 'field mismatch'
    rays, bases = library(lib)
    m = len(idx)
    assert len(set(idx)) == m and all(0 <= b < len(bases) for b in idx)
    al = [[rays[k] for k in bases[b]] for b in idx]
    # sanity: each Alice setting is an orthogonal basis (exact)
    for B in al:
        for i in range(3):
            assert not herm(B[i], B[i]).iszero()
            for j in range(i + 1, 3):
                assert herm(B[i], B[j]).iszero()
    assert len(c['words']) == len(c['H']) >= 1
    zero = al[0][0][0].zero_like()
    S = [[zero for _ in range(3)] for _ in range(3)]
    for w, Hs in zip(c['words'], c['H']):
        assert len(w) == m and all(o in (0, 1, 2) for o in w)
        H = [[h_entry(lib, p, q) for p, q in row] for row in Hs]
        for i in range(3):
            for j in range(3):
                assert H[i][j] == H[j][i].conj(), 'H not Hermitian'
                S[i][j] = S[i][j] - H[i][j]
        for x in range(m):
            a = al[x][w[x]]
            u, v = plane(a)
            assert herm(a, u).iszero() and herm(a, v).iszero() and herm(u, v).iszero()
            assert not herm(u, u).iszero() and not herm(v, v).iszero()
            assert psd_on(H, u, v), ('H not PSD on a^perp', lib, idx, w, x)
    m1 = S[0][0]
    m2 = S[0][0] * S[1][1] - S[0][1] * S[1][0]
    m3 = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1]) - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
          + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0]))
    for mm in (m1, m2, m3):
        assert mm.isreal() and mm.pos(), ('-(sum H) not positive definite', lib, idx)
    return True


def main():
    if not __debug__:
        raise SystemExit('run without -O (assertions are the checks)')
    files = sys.argv[1:]
    if not files:
        raise SystemExit(__doc__)
    total = 0
    bylib = {}
    for fn in files:
        data = json.load(open(fn))
        entries = data['certificates'] if isinstance(data, dict) else data
        for c in entries:
            check_entry(c)
            total += 1
            key = (c['lib'], len(c['idx']))
            bylib[key] = bylib.get(key, 0) + 1
    for k in sorted(bylib):
        print('  %s, %d Alice bases: %d certified' % (k[0], k[1], bylib[k]))
    print('verified W-emptiness certificates:', total)


if __name__ == '__main__':
    main()
