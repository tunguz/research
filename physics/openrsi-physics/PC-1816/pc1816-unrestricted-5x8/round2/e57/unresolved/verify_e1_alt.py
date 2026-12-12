#!/usr/bin/env python3
"""Second, independently written exact verifier for track E1 (same data files
as verify_e1.py, different code and arithmetic).

  * Arithmetic in Z[w], w = exp(2 pi i/3): pairs (a, b) = a + b w, w^2 = -1 - w.
    The data's x + y sqrt(-3) is converted with sqrt(-3) = 1 + 2w.
  * Lines are deduplicated by normalising (divide by the first nonzero
    coordinate, exact field inverse in Q(w)), not by cross products.
  * Plane bases a^perp = span{(-conj a2, conj a1, 0), (-conj a3, 0, conj a1)}.
  * PSD of a 2x2 Hermitian block is tested by trace >= 0 and det >= 0.
  * Closed sets are enumerated depth first with an explicit stack.
  * No rank shortcut: every minimal target must be covered by a matrix
    certificate (Tr H < 0, nonnegative on all eligible generators).
Part II: tight duals checked in the same arithmetic; the positive
combination and the rank are checked with Fractions over the real basis
(1, w) -> (Re, Im/(sqrt3/2)) coordinates.
Usage: python3 verify_e1_alt.py [cert_P435.json | cert_P42.json | cert_I41.json | cert_I36.json | cert_I.json] [cert_W.json]
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr


def m(a, b):
    # (a0 + a1 w)(b0 + b1 w) = a0b0 + (a0b1 + a1b0) w + a1b1 w^2,  w^2 = -1 - w
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def p(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def c(a):
    # conj(a0 + a1 w) = a0 + a1 w^2 = (a0 - a1) - a1 w
    return (a[0] - a[1], -a[1])


def real_value(a):
    """a must be real (a1 == 0); return its value."""
    assert a[1] == 0
    return a[0]


def norm(a):
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def inv(a):
    n = norm(a)
    cc = c(a)
    return (Fr(cc[0], n), Fr(cc[1], n))


Z0 = (0, 0)
ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]    # exp(i pi k/3) in the (1, w) basis


def herm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    def e(x, y):
        return (x + y, 2 * y)          # x + y sqrt(-3) = x + y(1 + 2w)
    H = [[(h00, 0), e(x01, y01), e(x02, y02)],
         [None, (h11, 0), e(x12, y12)],
         [None, None, (h22, 0)]]
    for i in range(3):
        for j in range(i):
            H[i][j] = c(H[j][i])
    return H


def form(H, u, v):
    s = Z0
    for i in range(3):
        if u[i] == Z0:
            continue
        t = Z0
        for j in range(3):
            t = p(t, m(H[i][j], v[j]))
        s = p(s, m(c(u[i]), t))
    return s


def psd2(H, B):
    k11 = real_value(form(H, B[0], B[0]))
    k22 = real_value(form(H, B[1], B[1]))
    k12 = form(H, B[0], B[1])
    det = k11 * k22 - norm(k12)
    return k11 + k22 >= 0 and det >= 0


def configuration(bases):
    rays = [tuple(ZETA[k % 6] for k in r) for B in bases for r in B]
    nset = len(bases)
    words = list(itertools.product(range(3), repeat=nset))
    def dot(u, v):
        s = Z0
        for x, y in zip(u, v):
            s = p(s, m(c(x), y))
        return s
    # perpendiculars
    def perp(a, b):
        x = (p(m(a[1], b[2]), neg(m(a[2], b[1]))), p(m(a[2], b[0]), neg(m(a[0], b[2]))),
             p(m(a[0], b[1]), neg(m(a[1], b[0]))))
        return tuple(c(t) for t in x)
    def normal_form(v):
        k = next(i for i in range(3) if v[i] != Z0)
        iv = inv(v[k])
        out = []
        for t in v:
            q = m(t, iv)
            out.append((Fr(q[0]), Fr(q[1])))
        return tuple(out)
    lines = {}
    for i, j in itertools.combinations(range(len(rays)), 2):
        v = perp(rays[i], rays[j])
        assert dot(v, rays[i]) == Z0 and dot(v, rays[j]) == Z0
        nf = normal_form(v)
        if nf not in lines:
            lines[nf] = v
    gens = []
    for v in lines.values():
        inc = [s for s in range(len(rays)) if dot(v, rays[s]) == Z0]
        msk = 0
        for wi, w in enumerate(words):
            if any(w[s // 3] == s % 3 for s in inc):
                msk |= 1 << wi
        gens.append(('L', v, msk))
    for s, a in enumerate(rays):
        B = [(neg(c(a[1])), c(a[0]), Z0), (neg(c(a[2])), Z0, c(a[0]))]
        assert all(dot(b, a) == Z0 for b in B)
        msk = 0
        for wi, w in enumerate(words):
            if w[s // 3] == s % 3:
                msk |= 1 << wi
        gens.append(('P', B, msk))
    return rays, words, gens


def ok_of(H, gens):
    ok = 0
    for g, (kind, v, msk) in enumerate(gens):
        if kind == 'L':
            good = real_value(form(H, v, v)) >= 0
        else:
            good = psd2(H, v)
        if good:
            ok |= 1 << g
    return ok


def part1(d):
    t0 = time.time()
    rays, words, gens = configuration(d['bases'])
    print('alt: %d generators (%d lines)' % (len(gens), sum(1 for g in gens if g[0] == 'L')))
    pos = {w: i for i, w in enumerate(words)}
    S = [pos[tuple(w)] for w in d['test_set']]
    wts = [int(x) for x in d.get('weights', [1] * len(S))]
    U = int(d['U']) if 'U' in d else int(d['k']) - 1
    nbyte = (len(S) + 7) // 8
    tables = []
    for j in range(nbyte):
        tab = []
        for byte in range(256):
            s = 0
            for t in range(8):
                if (byte >> t) & 1 and 8 * j + t < len(S):
                    s += wts[8 * j + t]
            tab.append(s)
        tables.append(tab)
    unit = all(x == 1 for x in wts)
    def weight(T):
        if unit:
            return bin(T).count('1')
        s = 0
        j = 0
        while T:
            s += tables[j][T & 255]
            T >>= 8
            j += 1
        return s
    # restricted masks (bit b <-> S[b])
    rm = []
    for kind, v, msk in gens:
        r = 0
        for b, wi in enumerate(S):
            if (msk >> wi) & 1:
                r |= 1 << b
        rm.append(r)
    oks = []
    for h in d['certs']:
        assert h[0] + h[1] + h[2] < 0
        oks.append(ok_of(herm(h), gens))
    top = (1 << len(S)) - 1
    visited = {top}
    stack = [top]
    nmin = 0
    uniq = list(set(rm))
    while stack:
        T = stack.pop()
        child_big = False
        for r in uniq:
            T2 = T & r
            if T2 != T and weight(T2) > U:
                child_big = True
                if T2 not in visited:
                    visited.add(T2)
                    stack.append(T2)
        if child_big:
            continue
        nmin += 1
        E = 0
        for g, r in enumerate(rm):
            if T & r == T:
                E |= 1 << g
        assert any(E & ~o == 0 for o in oks), 'uncovered target'
    print('alt PART I: %d closed sets with test weight > %d, %d minimal, all covered by certificates;'
          ' bound total/U = %d/%d (%.0fs)' % (len(visited), U, nmin, sum(wts), U, time.time() - t0))
    return len(visited), nmin


def part2(d):
    rays, words, gens = configuration(d['bases'])
    tot = [Fr(0)] * 9
    rows = []
    for it in d['tight']:
        h = it['H']
        assert sum(h[:3]) == 0
        H = herm(h)
        for x, o in enumerate(it['word']):
            a = rays[3 * x + o]
            B = [(neg(c(a[1])), c(a[0]), Z0), (neg(c(a[2])), Z0, c(a[0]))]
            assert psd2(H, B)
        cw = Fr(it['c'])
        assert cw > 0
        tot = [t + cw * x for t, x in zip(tot, h)]
        rows.append([Fr(x) for x in h])
    assert all(t == 0 for t in tot)
    # rank by fraction elimination (column order reversed, to differ from verify_e1)
    R = [list(reversed(r)) for r in rows]
    rk = 0
    for col in range(9):
        piv = next((i for i in range(rk, len(R)) if R[i][col] != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        for i in range(rk + 1, len(R)):
            f = R[i][col] / R[rk][col]
            if f:
                R[i] = [x - f * y for x, y in zip(R[i], R[rk])]
        rk += 1
    assert rk == 8
    print('alt PART II: %d tight duals verified, positive combination zero, rank 8' % len(rows))



def part3(d):
    """Weighted pair certificate (independent implementation)."""
    t0 = time.time()
    rays, words, gens = configuration(d['bases'])
    pos = {w: i for i, w in enumerate(words)}
    S = [pos[tuple(w)] for w in d['test_set']]
    wts = [int(x) for x in d['weights']]
    U = int(d['U'])
    oks = []
    for h in d['certs']:
        assert h[0] + h[1] + h[2] < 0
        oks.append(ok_of(herm(h), gens))
    bad = set()
    for i, j in d['incompatible_pairs']:
        E = 0
        for g, (kind, v, msk) in enumerate(gens):
            if (msk >> S[i]) & 1 and (msk >> S[j]) & 1:
                E |= 1 << g
        assert any(E & ~o == 0 for o in oks), 'pair without certificate'
        bad.add(frozenset((i, j)))
    n = len(S)
    # all maximal cliques of the complement graph by Bron-Kerbosch (no pivot), track max weight
    nb = {v: {u for u in range(n) if u != v and frozenset((u, v)) not in bad} for v in range(n)}
    best = [0]
    maximal = []
    def bk(R, P, X, wR):
        if not P and not X:
            best[0] = max(best[0], wR)
            maximal.append(sorted(R))
            return
        for v in list(P):
            bk(R | {v}, P & nb[v], X & nb[v], wR + wts[v])
            P = P - {v}
            X = X | {v}
    bk(set(), set(range(n)), set(), 0)
    heavy = set()
    for Q in maximal:
        if sum(wts[v] for v in Q) <= U:
            continue
        # all subsets of the maximal clique Q that are minimal with weight > U
        for r in range(1, len(Q) + 1):
            for sub in itertools.combinations(Q, r):
                ws = sum(wts[v] for v in sub)
                if ws > U and all(ws - wts[v] <= U for v in sub):
                    heavy.add(sub)
    for K in heavy:
        E = 0
        for g, (kind, v, msk) in enumerate(gens):
            if all((msk >> S[i]) & 1 for i in K):
                E |= 1 << g
        assert any(E & ~o == 0 for o in oks), 'heavy clique without certificate'
    print('alt PART III: %d pairs certified, max clique weight %d, %d minimal heavy cliques certified, U = %d, '
          'bound %d/%d (%.0fs)' % (len(bad), best[0], len(heavy), U, sum(wts), U, time.time() - t0))


def part4(d):
    """I/3 in W: exact excluding POVMs for all words (independent implementation)."""
    rays, words, gens = configuration(d['bases'])
    done = set()
    def conv(pq):
        return (pq[0] + pq[1], 2 * pq[1])      # p + q sqrt(-3) -> (1, w) basis
    for it in d['words']:
        w = tuple(it['word'])
        assert w not in done
        done.add(w)
        S = [[(Fr(0), Fr(0)) for _ in range(3)] for _ in range(3)]
        for vec, cs in it['terms']:
            v = tuple(conv((int(a), int(b))) for a, b in vec)
            cw = Fr(cs)
            assert cw > 0
            hit = False
            for x, o in enumerate(w):
                a = rays[3 * x + o]
                s = Z0
                for vi, ai in zip(v, a):
                    s = p(s, m(c(vi), ai))
                if s == Z0:
                    hit = True
            assert hit
            for i in range(3):
                for j in range(3):
                    e = m(v[i], c(v[j]))
                    S[i][j] = (S[i][j][0] + cw * e[0], S[i][j][1] + cw * e[1])
        for i in range(3):
            for j in range(3):
                assert S[i][j] == ((1 if i == j else 0), 0)
    assert len(done) == len(words)
    print('alt PART IV: %d words, each with an exact excluding POVM at G = I (sum = I)' % len(done))

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    fI = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'cert_P435.json')
    fW = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, 'cert_W.json')
    dI = json.load(open(fI))
    if 'incompatible_pairs' in dI:
        part3(dI)
    else:
        part1(dI)
    part2(json.load(open(fW)))
    fM = sys.argv[3] if len(sys.argv) > 3 else os.path.join(here, 'cert_member.json')
    if os.path.exists(fM):
        part4(json.load(open(fM)))
    print('alt: ALL VERIFIED')
