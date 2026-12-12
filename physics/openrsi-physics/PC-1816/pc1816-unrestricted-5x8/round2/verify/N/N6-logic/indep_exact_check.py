#!/usr/bin/env python3
"""Independent EXACT re-check (verifier N6-logic) of the E57 seven-basis
W-emptiness certificates of track N.

Independence from track N's verify_wempty.py:
  * rays are NOT rebuilt from scratch: they are taken from the numerical
    library actually used by the classification (core.alice_from ->
    search/library_sweep.py), and converted to exact Eisenstein form by
    dividing by the first nonzero coordinate and snapping each coordinate to
    {0, +-1, +-w, +-w^2} (w = exp(2 pi i/3)); the snapping error is asserted
    to be < 1e-9, so the exact rays are the classification's rays;
  * own arithmetic for Q(w): elements stored as (a, b) = a + b*w with
    Fractions, w^2 = -1 - w, written independently;
  * condition (a) "H PSD on a^perp" tested WITHOUT choosing a basis of the
    plane: P = (a^dag a) I - a a^dag (a positive multiple of the projector on
    a^perp, exact), M = P H P, and M is PSD iff ALL principal minors of M
    (1x1, 2x2, 3x3) are >= 0 (Hermitian matrix criterion);
  * condition (b) "-(sum H) positive definite" tested by all three leading
    principal minors > 0 AND, as a redundant check, all principal minors > 0.
Also checks: the certificate's idx is one of the 644 job orbits and is
classified W = 'empty'; words have 7 entries in {0,1,2}.
Usage: python indep_exact_check.py CERTFILE [max_entries]
"""
import json
import os
import sys
from fractions import Fraction as F
from itertools import combinations

ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)
import numpy as np  # noqa: E402
import core  # noqa: E402

W = np.exp(2j * np.pi / 3)


class E:
    """a + b w, w = exp(2 pi i / 3), w^2 = -1 - w."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = F(a)
        self.b = F(b)

    def __add__(s, o):
        return E(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return E(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        # (a + b w)(c + d w) = ac + (ad + bc) w + bd w^2 = (ac - bd) + (ad + bc - bd) w
        return E(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a - s.b * o.b)

    def cj(s):
        # conj(w) = w^2 = -1 - w
        return E(s.a - s.b, -s.b)

    def real(s):
        return s.b == 0

    def val(s):
        return complex(float(s.a) + float(s.b) * W)

    def z(s):
        return s.a == 0 and s.b == 0


SNAP = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]   # 0, 1, -1, w, -w, w^2, -w^2


def snap(zc):
    best = None
    for a, b in SNAP:
        d = abs(zc - (a + b * W))
        if best is None or d < best[0]:
            best = (d, a, b)
    assert best[0] < 1e-9, ('snap failed', zc, best)
    return E(best[1], best[2])


def exact_ray(v):
    v = np.asarray(v, dtype=complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    r = v / v[k]
    return [snap(r[i]) for i in range(3)]


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(3)), E(0)) for j in range(3)] for i in range(3)]


def det2(M, i, j):
    return M[i][i] * M[j][j] - M[i][j] * M[j][i]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def principal_minors(M):
    out = [M[i][i] for i in range(3)]
    out += [det2(M, i, j) for i, j in combinations(range(3), 2)]
    out.append(det3(M))
    return out


def proj(a):
    n = sum((x.cj() * x for x in a), E(0))
    return [[(n if i == j else E(0)) - a[i] * a[j].cj() for j in range(3)] for i in range(3)]


def main():
    fn = sys.argv[1]
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    data = json.load(open(fn))
    ents = data['certificates'] if isinstance(data, dict) else data
    jobs = {tuple(j['idx']) for j in json.load(open(os.path.join(ANY, 'results', 'jobs_e57_seven.json')))}
    cls = {}
    for l in open(os.path.join(ANY, 'results', 'classify_e57_seven.jsonl')):
        r = json.loads(l)
        cls[tuple(r['idx'])] = r['W']
    nok = 0
    seen = set()
    stats = {'max_den': 0, 'max_num': 0, 'nwords': {}}
    for c in ents[:cap]:
        assert c['lib'] == 'e57'
        idx = tuple(c['idx'])
        assert len(idx) == 7 and idx in jobs and cls[idx] == 'empty' and idx not in seen
        seen.add(idx)
        alice = core.alice_from('e57', list(idx))
        rays = [[exact_ray(a) for a in B] for B in alice]
        # exact orthonormality of each basis (orthogonality)
        for B in rays:
            for i in range(3):
                for j in range(i + 1, 3):
                    assert sum((B[i][k].cj() * B[j][k] for k in range(3)), E(0)).z()
        S = [[E(0) for _ in range(3)] for _ in range(3)]
        for w, Hs in zip(c['words'], c['H']):
            assert len(w) == 7 and all(o in (0, 1, 2) for o in w)
            H = [[E(p, q) for p, q in row] for row in Hs]
            for row in Hs:
                for p, q in row:
                    for t in (F(p), F(q)):
                        stats['max_den'] = max(stats['max_den'], t.denominator)
                        stats['max_num'] = max(stats['max_num'], abs(t.numerator))
            for i in range(3):
                for j in range(3):
                    d = H[i][j] - H[j][i].cj()
                    assert d.z(), 'not Hermitian'
                    S[i][j] = S[i][j] - H[i][j]
            for x in range(7):
                a = rays[x][w[x]]
                P = proj(a)
                M = matmul(matmul(P, H), P)
                for mnr in principal_minors(M):
                    assert mnr.real() and mnr.a >= 0, ('PSD on plane fails', idx, w, x)
        lead = [S[0][0], det2(S, 0, 1), det3(S)]
        for mnr in lead + principal_minors(S):
            assert mnr.real() and mnr.a > 0, ('-sum H not PD', idx)
        nw = len(c['words'])
        stats['nwords'][nw] = stats['nwords'].get(nw, 0) + 1
        nok += 1
        if nok % 50 == 0:
            print('checked', nok, flush=True)
    print(json.dumps({'file': fn, 'certificates_checked_exactly': nok, 'distinct_orbits': len(seen), 'stats': stats}))


if __name__ == '__main__':
    main()
