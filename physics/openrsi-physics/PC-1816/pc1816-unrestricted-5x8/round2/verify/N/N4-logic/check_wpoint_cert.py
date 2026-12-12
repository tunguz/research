#!/usr/bin/env python3
"""STANDALONE EXACT checker (standard library only, no floating point) for
wpoint_cert_e57_1-4-11-12-16-17.json.

Claim: for the E57 Alice configuration idx (steered rays = library vectors, the
library being all nonzero vectors with entries in {0} u {6th roots of unity}, up
to scalars, in itertools.product order; bases = orthogonal triples i<j<k in
lexicographic order, as in search/library_sweep.py), the matrix
G0 = diag(G0_diag) lies in W: for EVERY word w (one outcome per Alice basis) there
are PSD matrices P_1..P_r with P_t a_{x_t} = 0 for a ray a_{x_t} of w and
sum_t P_t = G0.  Then one Bob setting with effects P_t (steered picture) excludes
w, so every single word is excludable at G0 and W is non-empty: with one Bob
setting per word the configuration gives a pseudo-telepathy game at the pure
state whose Alice marginal is G0^T (so the configuration is NOT dead at every
state).

Checks: entries in Q(omega) exactly; every P Hermitian, all principal minors >= 0
(PSD), P a = 0 for the declared ray a of the word; sum of the P's equals G0; all
3^m words present.
Usage: python3 -B check_wpoint_cert.py wpoint_cert_e57_1-4-11-12-16-17.json"""
import itertools
import json
import sys
from fractions import Fraction


class W:
    """p + q*omega, omega^2 = -1 - omega."""
    __slots__ = ('p', 'q')

    def __init__(self, p, q=0):
        self.p, self.q = Fraction(p), Fraction(q)

    def __add__(s, o):
        return W(s.p + o.p, s.q + o.q)

    def __sub__(s, o):
        return W(s.p - o.p, s.q - o.q)

    def __mul__(s, o):
        return W(s.p * o.p - s.q * o.q, s.p * o.q + s.q * o.p - s.q * o.q)

    def conj(s):
        return W(s.p - s.q, -s.q)

    def zero(s):
        return s.p == 0 and s.q == 0

    def __eq__(s, o):
        return s.p == o.p and s.q == o.q


def e57_library():
    vals = [W(0), W(1), W(1, 1), W(0, 1), W(-1), W(-1, -1), W(0, -1)]   # 0, exp(i pi k/3), k = 0..5
    # sanity: each nonzero value is a 6th root of unity (|v|^2 = 1, v^6 = 1)
    for v in vals[1:]:
        assert v * v.conj() == W(1)
        p = W(1)
        for _ in range(6):
            p = p * v
        assert p == W(1)
    rays = []

    def prop(u, v):
        return all((u[i] * v[j] - u[j] * v[i]).zero() for i in range(3) for j in range(i + 1, 3))

    for v in itertools.product(vals, repeat=3):
        if all(t.zero() for t in v):
            continue
        if not any(prop(list(v), r) for r in rays):
            rays.append(list(v))

    def herm(u, v):
        s = W(0)
        for a, b in zip(u, v):
            s = s + a.conj() * b
        return s

    n = len(rays)
    orth = [[herm(rays[i], rays[j]).zero() for j in range(n)] for i in range(n)]
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if orth[i][j]
             for k in range(j + 1, n) if orth[i][k] and orth[j][k]]
    return rays, bases


def det2(M, i, j):
    return M[i][i] * M[j][j] - M[i][j] * M[j][i]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def nonneg_real(z):
    assert z.q == 0, 'not real'
    return z.p >= 0


def main():
    if not __debug__:
        raise SystemExit('run without -O')
    d = json.load(open(sys.argv[1]))
    assert d['lib'] == 'e57'
    rays, bases = e57_library()
    assert len(rays) == 57 and len(bases) == 22
    idx = d['idx']
    m = len(idx)
    al = [[rays[k] for k in bases[b]] for b in idx]
    g = [Fraction(t) for t in d['G0_diag']]
    assert sum(g) == 1 and all(t > 0 for t in g)
    G0 = [[W(g[i]) if i == j else W(0) for j in range(3)] for i in range(3)]
    seen = set()
    for entry in d['words']:
        w = tuple(entry['word'])
        assert len(w) == m and all(o in (0, 1, 2) for o in w)
        assert w not in seen
        seen.add(w)
        S = [[W(0) for _ in range(3)] for _ in range(3)]
        assert entry['terms']
        for x, Pser in entry['terms']:
            assert 0 <= x < m
            P = [[W(Fraction(p), Fraction(q)) for p, q in row] for row in Pser]
            a = al[x][w[x]]
            for i in range(3):
                for j in range(3):
                    assert P[i][j] == P[j][i].conj(), 'not Hermitian'
            # PSD: all principal minors >= 0
            for i in range(3):
                assert nonneg_real(P[i][i])
            for i, j in ((0, 1), (0, 2), (1, 2)):
                assert nonneg_real(det2(P, i, j))
            assert nonneg_real(det3(P))
            # P a = 0
            for i in range(3):
                s = W(0)
                for j in range(3):
                    s = s + P[i][j] * a[j]
                assert s.zero(), 'P does not annihilate the ray'
            for i in range(3):
                for j in range(3):
                    S[i][j] = S[i][j] + P[i][j]
        for i in range(3):
            for j in range(3):
                assert S[i][j] == G0[i][j], ('sum != G0', w)
    assert len(seen) == 3 ** m, 'missing words'
    print('EXACT: G0 = diag(%s) lies in W for e57 %s: all %d words excludable at G0' % (', '.join(d['G0_diag']), idx, len(seen)))


if __name__ == '__main__':
    main()
