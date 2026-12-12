#!/usr/bin/env python3
"""Standalone exact verifier for track E1: the E57 six-basis orbit
[10,11,12,14,16,19] (six fixed projective Alice measurements) admits no
pseudo-telepathy game with fewer than 44 Bob settings (cert_P435.json), for
ANY shared two-qutrit state and arbitrary finite Bob POVMs.

Standard library only; all arithmetic is exact in Z[sqrt(-3)] (pairs of
Python integers (p, q) meaning p + q*sqrt(-3)).

Usage:  python3 verify_e1.py [cert_P435.json | cert_P42.json | cert_I41.json | cert_I36.json | cert_I.json] [cert_W.json]
(the first argument selects Part I or Part III by its content; Part II always runs;
 Part IV runs on cert_member.json, or on a third argument, if present)

MODEL (steered convention; see pc1816-variable-state/PROOF.md section 1).
Alice measures six fixed orthonormal bases; their steered rays a are the
18 vectors listed in the data files (entries zeta^k, zeta = exp(i pi/3)).
A pure shared state gives one PSD matrix G = transpose(rho_A), Tr G = 1, and
every Bob setting y decomposes G = sum_b F(y,b), F(y,b) PSD.  Setting y
EXCLUDES the Alice word w (one ray per basis) iff every nonzero F(y,b)
annihilates some ray of w.  A perfect game without perfect classical
strategy needs every word excluded by some Bob setting (a surviving word is a
deterministic classical strategy that wins on the quantum support).  Mixed
states reduce to their pure components.

Refining each F(y,b) into rank-one terms u u^dag keeps all exclusions; each u
annihilating rays of every word of a set T is (up to scale) either a common
perpendicular of two distinct Alice rays (a 'line'; finitely many), or lies in
a^perp for a ray a contained in every word of T (a 'plane'), or T is empty.
Hence: one Bob setting excludes T at G  ==>  G in C(T) = cone{v v^dag : lines
v hit by every word of T} + sum{PSD(a^perp) : planes with a in every word}.
E(T) denotes this set of eligible generators.

PART I (cert_I*.json, G = I): a test set S of words with positive integer
weights (default 1) and a threshold U (default k-1).  Claim: for every
POVM-excludable T at G = I, weight(T cap S) <= U.  Proof checked here:
  * enumerate ALL intersections of generator masks restricted to S that have
    weight > U (breadth first from S; every such intersection is reached
    through supersets, which also have weight > U);
  * for every inclusion-minimal one, T, show I is not in cone(E(T)):
    either the generator vectors of E(T) span at most a plane (then the cone
    contains only matrices supported on that plane), or a certificate H with
    Tr H < 0 is nonnegative on every generator of E(T) (v^dag H v >= 0 for
    lines; the 2x2 compression to a^perp PSD for planes), so Tr(H X) >= 0 for
    every X in cone(E(T)) while Tr(H I) < 0.
  * Monotonicity: if T' is excludable with weight(T' cap S) > U, the closure
    of T' cap S contains a minimal T, and E(T) contains E(T'), so T would be
    excludable.  Contradiction.
  Consequence: at G = I every Bob setting excludes weight at most U of S, so
  at least ceil(weight(S)/U) settings are needed, and the fractional cover by
  Bob POVMs is at least weight(S)/U.  Data files: cert_I.json (72 words,
  U = 5: >= 15), cert_I36.json (36 words, U = 1: >= 36), cert_I41.json (41
  words, U = 1: >= 41).

PART III (cert_P42.json, G = I): weighted test set (90 words, weights 1,5,6,1
on four word orbits, total 252), U = 6, and a list of word pairs each
certified NOT jointly excludable (rank test or a certificate H covering the
pair's eligible generators).  An excludable T meets S in a set containing no
listed pair (its eligible generators lie inside the pair's), i.e. in a clique
of the complementary graph; the exact maximum clique weight is <= 6.  Hence
>= 252/6 = 42 settings and fractional cover >= 42.  If the maximum clique
weight exceeds U (cert_P435.json: 126 words, weights 4,20,24,4,1, U = 24),
every inclusion-minimal clique of weight > U is enumerated and must itself be
certified (its eligible generators covered by a certificate); every heavier
pairwise-compatible set contains one.  cert_P435.json gives >= 1044/24 = 43.5,
i.e. >= 44 settings.

PART II (cert_W.json, any state): matrices H_w for 18 words w with Tr H_w = 0
and H_w PSD on all six planes a^perp, a in w; positive rationals c_w with
sum c_w H_w = 0; the H_w span the 8-dimensional traceless space.  If word w
is excludable at G then Tr(H_w G) >= 0.  So if every word is excludable at
G = I/3 + Z (Tr Z = 0), then Tr(H_w Z) >= 0 for all w; since the H_w
positively span the traceless space, -Z = sum d_w H_w with d_w >= 0 and
-Tr(Z^2) >= 0, so Z = 0.  Hence W = {G : every word excludable} is contained
in {I/3}: only the maximally entangled state can host a game, and Part I/III
applies there (G = I/3 is a positive multiple of I; cones are scale
invariant).  Global complex conjugation maps the problem to itself, so it
does not matter whether the listed vectors are read as steered rays or as
Alice's outcome vectors.

PART IV (cert_member.json): for every one of the 729 words an explicit Bob
POVM at G = I that excludes it (vectors orthogonal to a ray of the word,
rational weights, summing exactly to I).  So I/3 is in W, and W = {I/3}.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction

# ---------------- exact arithmetic in Z[sqrt(-3)] ----------------


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(a, b):
    return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cj(a):
    return (a[0], -a[1])


ZERO = (0, 0)
# 2 * zeta^k, zeta = exp(i pi / 3) = (1 + sqrt(-3)) / 2
TWO_ZETA = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


def is_zero(a):
    return a[0] == 0 and a[1] == 0


def vdot(u, v):
    """u^dag v."""
    s = ZERO
    for x, y in zip(u, v):
        s = add(s, mul(cj(x), y))
    return s


def cross(a, b):
    return (sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0])))


def vconj(v):
    return tuple(cj(x) for x in v)


def parallel(u, v):
    return all(is_zero(c) for c in cross(u, v))


def is_nonzero_vec(v):
    return any(not is_zero(x) for x in v)


def hermitian(h):
    """[h00,h11,h22,x01,y01,x02,y02,x12,y12] -> 3x3 matrix of pairs."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    H = [[(h00, 0), (x01, y01), (x02, y02)],
         [(x01, -y01), (h11, 0), (x12, y12)],
         [(x02, -y02), (x12, -y12), (h22, 0)]]
    return H


def quad(H, u, v):
    """u^dag H v."""
    Hv = [ZERO, ZERO, ZERO]
    for i in range(3):
        s = ZERO
        for j in range(3):
            s = add(s, mul(H[i][j], v[j]))
        Hv[i] = s
    return vdot(u, Hv)


def psd_on_plane(H, B):
    """2x2 compression B^dag H B (B = two vectors spanning the plane) is PSD."""
    k11 = quad(H, B[0], B[0])
    k22 = quad(H, B[1], B[1])
    k12 = quad(H, B[0], B[1])
    assert k11[1] == 0 and k22[1] == 0
    if k11[0] < 0 or k22[0] < 0:
        return False
    det = k11[0] * k22[0] - (k12[0] * k12[0] + 3 * k12[1] * k12[1])
    return det >= 0


def nonneg_on_line(H, v):
    q = quad(H, v, v)
    assert q[1] == 0
    return q[0] >= 0


# ---------------- the configuration ----------------


def build(bases_exp):
    rays = []
    slot = []
    for x, B in enumerate(bases_exp):
        assert len(B) == 3
        for o, r in enumerate(B):
            rays.append(tuple(ZERO if k is None else TWO_ZETA[k % 6] for k in r))
            slot.append((x, o))
    m = len(bases_exp)
    # orthonormality (up to the common norm): rays of one basis orthogonal
    for x in range(m):
        for o1, o2 in itertools.combinations(range(3), 2):
            assert is_zero(vdot(rays[3 * x + o1], rays[3 * x + o2])), 'basis %d not orthogonal' % x
    # distinct rays
    for i, j in itertools.combinations(range(len(rays)), 2):
        assert not parallel(rays[i], rays[j]), 'repeated ray'
    cross_orth = sum(1 for i, j in itertools.combinations(range(len(rays)), 2)
                     if slot[i][0] != slot[j][0] and is_zero(vdot(rays[i], rays[j])))
    words = list(itertools.product(range(3), repeat=m))
    widx = {w: i for i, w in enumerate(words)}
    contains = []          # contains[s] = bitmask of words containing ray s
    for s, (x, o) in enumerate(slot):
        msk = 0
        for i, w in enumerate(words):
            if w[x] == o:
                msk |= 1 << i
        contains.append(msk)
    # lines: common perpendiculars of pairs of distinct rays
    lines = []
    for i, j in itertools.combinations(range(len(rays)), 2):
        v = vconj(cross(rays[i], rays[j]))          # v^dag a = (a_i x a_j) . a = 0
        assert is_nonzero_vec(v)
        if not any(parallel(v, u) for u in lines):
            lines.append(v)
    gens = []   # (kind, vectors spanning, mask)
    for v in lines:
        inc = [s for s in range(len(rays)) if is_zero(vdot(v, rays[s]))]
        assert len(inc) >= 2
        msk = 0
        for s in inc:
            msk |= contains[s]
        gens.append(('line', [v], msk, inc))
    e = [((2, 0), ZERO, ZERO), (ZERO, (2, 0), ZERO), (ZERO, ZERO, (2, 0))]
    for s, a in enumerate(rays):
        cands = [vconj(cross(a, ek)) for ek in e]
        cands = [c for c in cands if is_nonzero_vec(c)]
        B = None
        for c1, c2 in itertools.combinations(cands, 2):
            if not parallel(c1, c2):
                B = [c1, c2]
                break
        assert B is not None
        for b in B:
            assert is_zero(vdot(b, a))
        gens.append(('plane', B, contains[s], [s]))
    return {'rays': rays, 'slot': slot, 'words': words, 'widx': widx, 'gens': gens,
            'cross_orth': cross_orth, 'nlines': len(lines)}


def ok_mask(H, gens):
    ok = 0
    for g, (kind, vecs, msk, inc) in enumerate(gens):
        if kind == 'line':
            good = nonneg_on_line(H, vecs[0])
        else:
            good = psd_on_plane(H, vecs)
        if good:
            ok |= 1 << g
    return ok


def spans_at_most_plane(vecs):
    """True iff the complex span of vecs has dimension <= 2."""
    base = None
    for u in vecs:
        if not is_nonzero_vec(u):
            continue
        if base is None:
            base = [u]
            continue
        if len(base) == 1:
            if not parallel(base[0], u):
                base.append(u)
            continue
    if base is None or len(base) < 2:
        return True
    c = cross(base[0], base[1])        # c . x = 0 (bilinear) for x in span(base)
    for u in vecs:
        s = ZERO
        for ci, ui in zip(c, u):
            s = add(s, mul(ci, ui))
        if not is_zero(s):
            return False
    return True


# ---------------- Part I ----------------


def part_I(data):
    t0 = time.time()
    cfg = build(data['bases'])
    gens, words, widx = cfg['gens'], cfg['words'], cfg['widx']
    print('configuration: %d rays, %d words, %d lines, %d planes, cross-setting orthogonal pairs %d'
          % (len(cfg['rays']), len(words), cfg['nlines'], len(gens) - cfg['nlines'], cfg['cross_orth']))
    S = [tuple(w) for w in data['test_set']]
    assert len(set(S)) == len(S)
    # optional positive integer weights; claim: every excludable T has weight(T cap S) <= U
    wts = [int(x) for x in data.get('weights', [1] * len(S))]
    assert len(wts) == len(S) and all(x > 0 for x in wts)
    U = int(data['U']) if 'U' in data else int(data['k']) - 1
    assert U >= 1
    TOTAL = sum(wts)
    classes = {}
    for b, x in enumerate(wts):
        classes[x] = classes.get(x, 0) | (1 << b)
    classes = list(classes.items())
    def wsum(T):
        return sum(x * bin(T & msk).count('1') for x, msk in classes)
    # index words of S as bits 0..|S|-1
    sidx = [widx[w] for w in S]
    def restrict(msk):
        r = 0
        for b, wi in enumerate(sidx):
            if (msk >> wi) & 1:
                r |= 1 << b
        return r
    rmask = [restrict(g[2]) for g in gens]
    distinct = sorted(set(rmask))
    FULL = (1 << len(S)) - 1
    # certificates
    certs = []
    for h in data['certs']:
        H = hermitian(h)
        tr = h[0] + h[1] + h[2]
        assert tr < 0, 'certificate with nonnegative trace'
        certs.append(ok_mask(H, gens))
    order = sorted(range(len(certs)), key=lambda i: -bin(certs[i]).count('1'))
    certs_sorted = [certs[i] for i in order]
    print('certificates: %d, all with Tr H < 0; OK masks computed exactly (%.1fs)' % (len(certs), time.time() - t0))
    # breadth-first enumeration of closed sets with >= k words
    seen = {FULL}
    frontier = [FULL]
    nclosed = 1
    nmin = nrank = ncert = 0
    last = 0
    while frontier:
        nxt = []
        for T in frontier:
            minimal = True
            for m in distinct:
                T2 = T & m
                if T2 == T:
                    continue
                if wsum(T2) > U:
                    minimal = False
                    if T2 not in seen:
                        seen.add(T2)
                        nxt.append(T2)
            if wsum(T) <= U:
                continue
            if not minimal:
                continue
            nmin += 1
            E = [g for g in range(len(gens)) if (T & ~rmask[g]) == 0]
            vecs = [v for g in E for v in gens[g][1]]
            if spans_at_most_plane(vecs):
                nrank += 1
                continue
            Emask = 0
            for g in E:
                Emask |= 1 << g
            hit = None
            for i in range(last, len(certs_sorted)):
                if (Emask & ~certs_sorted[i]) == 0:
                    hit = i
                    break
            if hit is None:
                for i in range(0, last):
                    if (Emask & ~certs_sorted[i]) == 0:
                        hit = i
                        break
            assert hit is not None, 'UNCERTIFIED minimal target %s' % hex(T)
            last = hit
            ncert += 1
        nclosed += len(nxt)
        frontier = nxt
    print('closed subsets of S with weight > %d: %d; inclusion-minimal: %d (%d rank-deficient, %d certified)'
          % (U, len(seen), nmin, nrank, ncert))
    print('PART I VERIFIED: every Bob POVM setting at G = I excludes test words of total weight at most %d'
          ' (test set: %d words, total weight %d); >= %d settings needed; fractional cover >= %s  (%.1fs)'
          % (U, len(S), TOTAL, -(-TOTAL // U), Fraction(TOTAL, U), time.time() - t0))
    return True


# ---------------- Part II ----------------


def rank_rational(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = None
        for r in range(rk, len(rows)):
            if rows[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c] / rows[rk][c]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def part_II(data):
    t0 = time.time()
    cfg = build(data['bases'])
    rays, slot = cfg['rays'], cfg['slot']
    e = [((2, 0), ZERO, ZERO), (ZERO, (2, 0), ZERO), (ZERO, ZERO, (2, 0))]
    total = [Fraction(0)] * 9
    vecs = []
    for item in data['tight']:
        w = tuple(item['word'])
        h = item['H']
        c = Fraction(item['c'])
        assert c > 0
        assert h[0] + h[1] + h[2] == 0, 'trace not zero'
        H = hermitian(h)
        for x, o in enumerate(w):
            a = rays[3 * x + o]
            cands = [vconj(cross(a, ek)) for ek in e]
            cands = [cc for cc in cands if is_nonzero_vec(cc)]
            B = next([c1, c2] for c1, c2 in itertools.combinations(cands, 2) if not parallel(c1, c2))
            assert psd_on_plane(H, B), 'H not PSD on a plane of word %s' % (w,)
        total = [t + c * hv for t, hv in zip(total, h)]
        vecs.append(list(h))
    assert all(t == 0 for t in total), 'sum c_w H_w != 0'
    # real coordinates of H: (h00, h11, h22, x01, y01, x02, y02, x12, y12) is a linear
    # bijection onto Hermitian matrices (y multiplies sqrt(-3)); traceless space has dim 8
    rk = rank_rational(vecs)
    assert rk == 8, 'rank %d != 8' % rk
    print('PART II VERIFIED: %d tight word duals (Tr = 0, PSD on all planes of their word), '
          'sum c_w H_w = 0 with c_w > 0, rank 8  =>  W is contained in {I/3}  (%.1fs)'
          % (len(vecs), time.time() - t0))
    return True



# ---------------- Part III (weighted pair certificate) ----------------


def max_weight_clique(n, adjc, wts):
    """Exact maximum total weight of a clique (adjc: list of neighbour bitsets)."""
    order = sorted(range(n), key=lambda v: -wts[v])
    best = [0]

    def total(P):
        s = 0
        while P:
            low = P & -P
            s += wts[low.bit_length() - 1]
            P ^= low
        return s

    def rec(cw, P):
        if cw > best[0]:
            best[0] = cw
        if cw + total(P) <= best[0]:
            return
        for v in order:
            if not (P >> v) & 1:
                continue
            if cw + total(P) <= best[0]:
                return
            P &= ~(1 << v)
            rec(cw + wts[v], P & adjc[v])
    rec(0, (1 << n) - 1)
    return best[0]


def part_III(data):
    """Weighted test set S, threshold U, list of pairs certified not jointly
    excludable at G = I.  Any excludable T meets S in a set containing no
    listed pair (E(T) is inside E(pair)), i.e. in a clique of the complement
    graph; its weight is at most the maximum clique weight, checked <= U."""
    t0 = time.time()
    cfg = build(data['bases'])
    gens, widx = cfg['gens'], cfg['widx']
    S = [tuple(w) for w in data['test_set']]
    assert len(set(S)) == len(S)
    wts = [int(x) for x in data['weights']]
    assert len(wts) == len(S) and all(x > 0 for x in wts)
    U = int(data['U'])
    oks = []
    for h in data['certs']:
        assert h[0] + h[1] + h[2] < 0
        oks.append(ok_mask(hermitian(h), gens))
    n = len(S)
    incompatible = set()
    last = 0
    for i, j in data['incompatible_pairs']:
        assert 0 <= i < j < n
        a, b = widx[S[i]], widx[S[j]]
        E = [g for g in range(len(gens)) if (gens[g][2] >> a) & 1 and (gens[g][2] >> b) & 1]
        vecs = [v for g in E for v in gens[g][1]]
        if not spans_at_most_plane(vecs):
            Emask = 0
            for g in E:
                Emask |= 1 << g
            hit = None
            for t in list(range(last, len(oks))) + list(range(0, last)):
                if (Emask & ~oks[t]) == 0:
                    hit = t
                    break
            assert hit is not None, 'uncertified pair %d %d' % (i, j)
            last = hit
        incompatible.add((i, j))
    adjc = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in incompatible:
                adjc[i] |= 1 << j
                adjc[j] |= 1 << i
    mw = max_weight_clique(n, adjc, wts)
    nheavy = 0
    if mw > U:
        # every inclusion-minimal clique of weight > U must itself be certified
        heavy = []
        def rec(C, wsum, minw, P):
            while P:
                low = P & -P
                v = low.bit_length() - 1
                P ^= low
                w2, m2 = wsum + wts[v], min(minw, wts[v])
                if w2 > U:
                    if w2 - m2 <= U:
                        heavy.append(C + [v])
                    continue
                rec(C + [v], w2, m2, P & adjc[v])
        rec([], 0, 10 ** 18, (1 << n) - 1)
        for K in heavy:
            xs = [widx[S[i]] for i in K]
            E = [g for g in range(len(gens)) if all((gens[g][2] >> a) & 1 for a in xs)]
            vecs = [v for g in E for v in gens[g][1]]
            if spans_at_most_plane(vecs):
                continue
            Emask = 0
            for g in E:
                Emask |= 1 << g
            assert any((Emask & ~o) == 0 for o in oks), 'uncertified heavy clique %s' % K
        nheavy = len(heavy)
    TOTAL = sum(wts)
    print('PART III VERIFIED: %d test words, total weight %d; %d pairs certified not jointly excludable; '
          'max clique weight of the remaining pairs %d; %d inclusion-minimal cliques of weight > U certified '
          '(%d certificates)  =>  every Bob POVM at G = I excludes weight <= %d; >= %d settings, fractional '
          'cover >= %s  (%.1fs)' % (n, TOTAL, len(incompatible), mw, nheavy, len(oks), U, -(-TOTAL // U),
                                    Fraction(TOTAL, U), time.time() - t0))
    return True


# ---------------- Part IV (I/3 is in W) ----------------


def part_IV(data):
    """For every word w an explicit Bob POVM at G = I excluding it: vectors v_k
    orthogonal to a ray of w and rationals c_k > 0 with sum c_k v_k v_k^dag = I.
    Then every word is excludable at G = I/3, i.e. I/3 lies in W."""
    t0 = time.time()
    cfg = build(data['bases'])
    rays, words = cfg['rays'], cfg['words']
    seen = set()
    for item in data['words']:
        w = tuple(item['word'])
        assert w in cfg['widx'] and w not in seen
        seen.add(w)
        acc = [[(Fraction(0), Fraction(0)) for _ in range(3)] for _ in range(3)]
        for vec, cstr in item['terms']:
            v = tuple((int(p), int(q)) for p, q in vec)
            c = Fraction(cstr)
            assert c > 0 and is_nonzero_vec(v)
            assert any(is_zero(vdot(v, rays[3 * x + o])) for x, o in enumerate(w)), 'vector hits no ray of the word'
            for i in range(3):
                for j in range(3):
                    e = mul(v[i], cj(v[j]))
                    acc[i][j] = (acc[i][j][0] + c * e[0], acc[i][j][1] + c * e[1])
        for i in range(3):
            for j in range(3):
                assert acc[i][j] == ((Fraction(1) if i == j else Fraction(0)), Fraction(0)), 'sum is not I'
    assert len(seen) == len(words), 'not every word has a decomposition'
    print('PART IV VERIFIED: each of the %d words has an exact Bob POVM at G = I excluding it  =>  I/3 is in W '
          '(with Part II: W = {I/3})  (%.1fs)' % (len(seen), time.time() - t0))
    return True

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    fI = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'cert_P435.json')
    fW = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, 'cert_W.json')
    dI = json.load(open(fI))
    if 'incompatible_pairs' in dI:
        ok1 = part_III(dI)
        need = -(-sum(int(x) for x in dI['weights']) // int(dI['U']))
    else:
        ok1 = part_I(dI)
        Ui = int(dI['U']) if 'U' in dI else int(dI['k']) - 1
        need = -(-sum(int(x) for x in dI.get('weights', [1] * len(dI['test_set']))) // Ui)
    ok2 = part_II(json.load(open(fW)))
    fM = sys.argv[3] if len(sys.argv) > 3 else os.path.join(here, 'cert_member.json')
    if os.path.exists(fM):
        part_IV(json.load(open(fM)))
    if ok1 and ok2:
        print('ALL VERIFIED: for Alice bases E57 [10,11,12,14,16,19], any shared state and any Bob POVMs,'
              ' a perfect game needs at least %d Bob settings (so 6x7 is impossible for this orbit).' % need)
