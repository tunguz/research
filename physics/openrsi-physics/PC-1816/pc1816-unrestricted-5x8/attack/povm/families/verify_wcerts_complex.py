#!/usr/bin/env python3
"""Standard-library exact re-check of the complex W-emptiness certificates
(data/wcert_complex.json, produced by wcert_complex.py).

For each certified configuration:
  1. the stored ring bases (coordinates p + q*tau in Q(i) or Q(omega)) are
     orthogonal bases (exact Hermitian inner products), and every stored ray
     matches a ray of the configuration file (numerical bookkeeping check;
     the configuration file is built from the seed by make_configs.py);
  2. every H_j is Hermitian with entries in Q(tau), PSD on the complex plane
     perpendicular to each ray of word w_j (exact 2x2 compressions),
  3. -(sum_j H_j) is positive definite (exact leading minors).
Run:  python3 -B verify_wcerts_complex.py
"""
import cmath
import json
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


class Q:
    __slots__ = ('p', 'q', 'eis')

    def __init__(self, p, q=0, eis=False):
        self.p, self.q, self.eis = Fraction(p), Fraction(q), eis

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
        return Q(self.p - self.q, -self.q, True) if self.eis else Q(self.p, -self.q, False)

    def zero(self):
        return self.p == 0 and self.q == 0

    def __eq__(self, o):
        return self.p == o.p and self.q == o.q

    def to_complex(self):
        t = cmath.exp(2j * cmath.pi / 3) if self.eis else 1j
        return float(self.p) + float(self.q) * t


def herm(u, v, eis):
    s = Q(0, 0, eis)
    for a, b in zip(u, v):
        s = s + a.conj() * b
    return s


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def plane(a, eis):
    ac = [x.conj() for x in a]
    for k in range(3):
        e = [Q(int(i == k), 0, eis) for i in range(3)]
        u = cross(ac, e)
        if not all(x.zero() for x in u):
            return u, cross(ac, [x.conj() for x in u])
    raise ValueError


def form(H, u, v, eis):
    s = Q(0, 0, eis)
    for i in range(3):
        for j in range(3):
            s = s + u[i].conj() * H[i][j] * v[j]
    return s


def main():
    certs = json.load(open(os.path.join(HERE, 'data', 'wcert_complex.json')))
    cfgs = {c['name']: c for c in json.load(open(os.path.join(HERE, 'data', 'cfg_complex_S5_Wempty.json')))}
    n_ok = 0
    for name, c in sorted(certs.items()):
        if not c.get('ok'):
            continue
        eis = c['field'] == 'Q(omega)'
        rb = [[[Q(Fraction(p), Fraction(q), eis) for p, q in v] for v in B] for B in c['ring_bases']]
        # 1. orthogonal bases, nonzero rays
        for B in rb:
            for i in range(3):
                assert not herm(B[i], B[i], eis).zero()
                for j in range(i + 1, 3):
                    assert herm(B[i], B[j], eis).zero(), name
        # bookkeeping: rays match the configuration file (numerically, as rays)
        al = cfgs[name]['alice']
        flo = [[[complex(*z) for z in v] for v in B] for B in al]
        rays = [[[z.to_complex() for z in v] for v in B] for B in rb]
        def same(u, v):
            nu = sum(abs(x) ** 2 for x in u) ** .5
            nv = sum(abs(x) ** 2 for x in v) ** .5
            return abs(abs(sum(x.conjugate() * y for x, y in zip(u, v))) - nu * nv) < 1e-6 * nu * nv
        allflo = [v for B in flo for v in B]
        for B in rays:
            for v in B:
                assert any(same(v, u) for u in allflo), name
        # 2./3. certificate
        Hs = [[[Q(Fraction(p), Fraction(q), eis) for p, q in row] for row in H] for H in c['H']]
        S = [[Q(0, 0, eis) for _ in range(3)] for _ in range(3)]
        for H, w in zip(Hs, c['words']):
            assert len(w) == len(rb)
            for i in range(3):
                for j in range(3):
                    assert H[i][j] == H[j][i].conj()
                    S[i][j] = S[i][j] - H[i][j]
            for x, o in enumerate(w):
                a = rb[x][o]
                u, v = plane(a, eis)
                assert herm(a, u, eis).zero() and herm(a, v, eis).zero()
                al_, cl_, bl_ = form(H, u, u, eis), form(H, v, v, eis), form(H, u, v, eis)
                det = al_ * cl_ - bl_ * bl_.conj()
                assert al_.q == 0 and cl_.q == 0 and det.q == 0
                assert al_.p >= 0 and cl_.p >= 0 and det.p >= 0, (name, w, x)
        m1 = S[0][0]
        m2 = S[0][0] * S[1][1] - S[0][1] * S[1][0]
        m3 = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1]) - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
              + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0]))
        for mm in (m1, m2, m3):
            assert mm.q == 0 and mm.p > 0, name
        n_ok += 1
    print('verified complex W-emptiness certificates:', n_ok)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main()
