#!/usr/bin/env python3
"""Exact end-to-end adversarial test of condition (i) and its tie-break (README 'Triangle inequality').

Everything is exact rational / Gaussian-rational arithmetic (fractions.Fraction); no floating point
enters any decision.  Physical picture, not just the filtered picture:

  state  |psi> = sum_i s_i |ii>  (s rational, unnormalised: normalisation never affects a zero test)
  POVM   list of rank-one effects  w * vec vec^dag  (w > 0 rational, vec in Q(i)^3), with a coarse
         outcome label per effect; completeness sum w vec vec^dag = I is checked EXACTLY.
  Born   <alpha (x) beta|psi> = sum_i s_i conj(a_i) conj(b_i): zero  <=>  sum_i s_i a_i b_i = 0.
  game   V(a,b|x,y) = 1  <=>  P(a,b|x,y) > 0  (the quantum support; quantum wins with certainty).

For each instance:
  (1) README construction, exact: c = s1|v1|^2/sum_i s_i|v_i|^2 per effect (w cancels);
      strict frame if max c > 1/2 (pick argmax), else assert ALL c == 1/2 (dichotomy) -> tied;
      tied: assert exact weighted mean-zero of transverse vectors; pick a random integer real-linear
      functional g on the filtered transverse coordinates (only coordinates with s_j > 0), nonzero
      on every tied transverse vector; assert each tied frame has a g-positive vector and pick it.
      Verify every cross-party pair of selections has nonzero Born amplitude (and all pairs in the
      common filtered picture), and that the induced deterministic strategy wins V perfectly.
  (2) Independent brute force over ALL deterministic strategies: count Alice words for which every
      Bob input has a compatible outcome.  >0 <=> a perfect classical strategy exists.
  (3) Negative control: 'first max-c vector' selection; count instances where it yields an orthogonal
      cross pair (shows the instances genuinely need a tie-break).
  (4) Positive control for the brute force: the README real-analogue 5x11 game at s=(1,1,1) must have
      NO perfect classical strategy.

Families:
  F1 tie states, all inputs tied: tied POVMs built as orbits of the group <diag(i,-1)> acting on the
     transverse part (these orbits contain NO antipodal pair) and of the Klein sign group; Bob gets the
     exact antipodal partner (z -> -conj z) of every Alice POVM, shuffled, so each Alice tied vector has
     an orthogonal Bob partner.
  F2 tie states, tied + random exact rank-one POVMs (Cayley transform) + coarse-graining.
  F3 Schmidt rank 2 at the tie (s3 = 0, s1 = s2).
  F4 violating states s1 > s2 + s3 with random/structured POVMs.
  F5 real-analogue measurements (followup/real-analogue-game.json) at tie, violating and control states.
Writes results/exact_e2e.json.
"""
import json
import math
import os
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import product

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
GAME_JSON = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..', 'followup', 'real-analogue-game.json'))


# ------------------------------------------------------------------ Gaussian rationals
class GQ:
    __slots__ = ('re', 'im')

    def __init__(self, re=0, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    def __add__(self, o):
        o = G(o)
        return GQ(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __sub__(self, o):
        o = G(o)
        return GQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return G(o) - self

    def __mul__(self, o):
        o = G(o)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def conj(self):
        return GQ(self.re, -self.im)

    def norm(self):
        return self.re * self.re + self.im * self.im

    def __truediv__(self, o):
        o = G(o)
        n = o.norm()
        c = self * o.conj()
        return GQ(c.re / n, c.im / n)

    def iszero(self):
        return self.re == 0 and self.im == 0

    def __eq__(self, o):
        o = G(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f'({self.re}+{self.im}i)'


def G(x):
    return x if isinstance(x, GQ) else GQ(x, 0)


I_ = GQ(0, 1)
ZERO = GQ(0)


# ------------------------------------------------------------------ POVMs
def povm_ok(P):
    for j in range(3):
        for k in range(3):
            acc = GQ(0)
            for _, w, v in P:
                acc = acc + v[j] * v[k].conj() * w
            if not acc == GQ(1 if j == k else 0):
                return False
    return True


def relabel(P):
    used = sorted(set(l for l, _, _ in P))
    mp = {l: i for i, l in enumerate(used)}
    return [(mp[l], w, v) for l, w, v in P]


def coarse(P, rng):
    n = len(P)
    L = rng.randint(2, max(2, n - 1)) if n > 2 else n
    labs = [rng.randrange(L) for _ in range(n)]
    return relabel([(labs[i], w, v) for i, (_, w, v) in enumerate(P)])


def rand_gq(rng, H=4, D=3, zero_ok=True):
    while True:
        z = GQ(Fr(rng.randint(-H, H), rng.randint(1, D)), Fr(rng.randint(-H, H), rng.randint(1, D)))
        if zero_ok or not z.iszero():
            return z


UNITS = [GQ(1), I_, GQ(-1), GQ(0, -1)]


def rand_phase(rng):
    u = rng.choice(UNITS)
    if rng.random() < 0.6:
        m, n = rng.randint(1, 4), rng.randint(0, 4)
        q = m * m + n * n
        u = u * GQ(Fr(m * m - n * n, q), Fr(2 * m * n, q))
    return u


def sqrt_norm(Y, cap=10 ** 9):
    """Gaussian rational q with |q|^2 = Y, or None."""
    if Y < 0:
        return None
    if Y == 0:
        return GQ(0)
    n, d = Y.numerator, Y.denominator
    N = n * d
    if N > cap:
        return None
    for a in range(math.isqrt(N) + 1):
        b2 = N - a * a
        b = math.isqrt(b2)
        if b * b == b2:
            return GQ(Fr(a, d), Fr(b, d))
    return None


def tied_points(s, rng, want=60):
    """(z2, z3) with s1 = s2|z2|^2 + s3|z3|^2  (vector (1,z2,z3) then has c = 1/2 exactly)."""
    pts, tries = [], 0
    while len(pts) < want and tries < 20000:
        tries += 1
        if s[2] > 0:
            z2 = rand_gq(rng)
            X = z2.norm()
            if s[1] * X > s[0]:
                continue
            q = sqrt_norm((s[0] - s[1] * X) / s[2])
            if q is None:
                continue
            z3 = q * rand_phase(rng)
        else:
            q = sqrt_norm(s[0] / s[1])
            assert q is not None
            z2 = q * rand_phase(rng)
            z3 = rand_gq(rng)
        pts.append((z2, z3))
    return pts


def key(pt, s):
    return pt[0].norm() if s[2] > 0 else pt[1].norm()


def orbit(pt, kind):
    z2, z3 = pt
    if kind == 'C4':   # <diag(i,-1)>: no antipodal pair when z2 != 0 and z3 != 0
        return [(z2, z3), (I_ * z2, -z3), (-z2, z3), (-(I_ * z2), -z3)]
    return [(z2, z3), (-z2, z3), (z2, -z3), (-z2, -z3)]   # Klein sign group (contains antipodes)


def tied_povm(s, rng, pts):
    """POVM all of whose effects have c = 1/2 exactly at state s (requires s1 = s2 + s3)."""
    lo = [p for p in pts if key(p, s) < 1]
    hi = [p for p in pts if key(p, s) > 1]
    eq = [p for p in pts if key(p, s) == 1]
    groups = []
    npair = rng.randint(1, 2)
    for _ in range(npair):
        if (lo and hi) and (not eq or rng.random() < 0.75):
            a, b = rng.choice(lo), rng.choice(hi)
            ka, kb = key(a, s), key(b, s)
            groups.append([(a, (kb - 1) / (kb - ka)), (b, (1 - ka) / (kb - ka))])
        elif eq:
            groups.append([(rng.choice(eq), Fr(1))])
        else:
            raise RuntimeError('no tied points on both sides of 1')
    gw = [Fr(rng.randint(1, 5)) for _ in groups]
    tot = sum(gw)
    P = []
    for g, W in zip(groups, gw):
        for pt, wt in g:
            kind = 'C4' if rng.random() < 0.7 else 'K4'
            for z2, z3 in orbit(pt, kind):
                P.append((len(P), W / tot * wt / 4, [GQ(1), z2, z3]))
    P = [e for e in P if e[1] > 0]
    rng.shuffle(P)
    P = relabel([(i, w, v) for i, (_, w, v) in enumerate(P)])
    assert povm_ok(P), 'tied POVM not complete'
    return P


def partner(P, rng):
    """Antipodal partner for the other party: b = diag(1,-1,-1) conj(a), i.e. (1,z) -> (1,-conj z).
    Completeness is preserved (S conj(I) S = I).  Tied vectors of P and of the partner are then
    pairwise orthogonal in the filtered picture (zeta_B = -zeta_A)."""
    Q = [(l, w, [v[0].conj(), -(v[1].conj()), -(v[2].conj())]) for l, w, v in P]
    rng.shuffle(Q)
    Q = relabel([(i, w, v) for i, (_, w, v) in enumerate(Q)])
    assert povm_ok(Q)
    return Q


def mat_inv(M):
    n = len(M)
    A = [row[:] + [GQ(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if not A[r][c].iszero())
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and not A[r][c].iszero():
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def cayley_povm(rng, K):
    """Exact rank-one POVM with K outcomes from a Cayley unitary U=(I-A)(I+A)^-1, A anti-Hermitian."""
    A = [[GQ(0)] * K for _ in range(K)]
    for j in range(K):
        A[j][j] = GQ(0, Fr(rng.randint(-3, 3), rng.randint(1, 2)))
        for k in range(j + 1, K):
            z = rand_gq(rng, 2, 2)
            A[j][k] = z
            A[k][j] = -(z.conj())
    IpA = [[(GQ(1) if i == j else GQ(0)) + A[i][j] for j in range(K)] for i in range(K)]
    ImA = [[(GQ(1) if i == j else GQ(0)) - A[i][j] for j in range(K)] for i in range(K)]
    inv = mat_inv(IpA)
    U = [[sum((ImA[i][l] * inv[l][j] for l in range(K)), GQ(0)) for j in range(K)] for i in range(K)]
    P = [(r, Fr(1), [U[r][c].conj() for c in range(3)]) for r in range(K)]
    assert povm_ok(P), 'Cayley POVM not complete'
    return P


def real_analogue():
    g = json.load(open(GAME_JSON))
    conv = lambda setting: [(i, Fr(*e['weight']), [GQ(x) for x in e['vector']]) for i, e in enumerate(setting)]
    A = [conv(P) for P in g['alice']]
    B = [conv(P) for P in g['bob']]
    assert all(povm_ok(P) for P in A + B)
    return A, B


# ------------------------------------------------------------------ physics
def cval(v, s):
    den = s[0] * v[0].norm() + s[1] * v[1].norm() + s[2] * v[2].norm()
    if den == 0:
        return None            # zero filtered vector: probability 0 against everything; dropped
    return s[0] * v[0].norm() / den


def amp(a, b, s):
    """sum_i s_i a_i b_i ; zero <=> Born probability of (alpha,beta) is zero."""
    return a[0] * b[0] * s[0] + a[1] * b[1] * s[1] + a[2] * b[2] * s[2]


def filt_inner(v, pv, w, pw, s):
    """Inner product (up to positive factors) of two filtered vectors in the common picture."""
    if pv == 'A' and pw == 'B':
        return amp(v, w, s)
    if pv == 'B' and pw == 'A':
        return amp(w, v, s)
    if pv == 'A':   # both Alice: u = D^1/2 conj(a)
        return v[0].conj() * w[0] * s[0] + v[1].conj() * w[1] * s[1] + v[2].conj() * w[2] * s[2]
    return v[0] * w[0].conj() * s[0] + v[1] * w[1].conj() * s[1] + v[2] * w[2].conj() * s[2]


def zeta(v, party):
    z = [v[1] / v[0], v[2] / v[0]]
    return [x.conj() for x in z] if party == 'A' else z


def gval(g, z, s):
    val = Fr(0)
    if s[1] > 0:
        val += g[0] * z[0].re + g[2] * z[0].im
    if s[2] > 0:
        val += g[1] * z[1].re + g[3] * z[1].im
    return val


def construct(As, Bs, s, rng, stats):
    frames = [(P, 'A') for P in As] + [(P, 'B') for P in Bs]
    half, cstar = Fr(1, 2), s[0] / sum(s)
    sel, kinds, naive = [None] * len(frames), [None] * len(frames), [None] * len(frames)
    for idx, (P, party) in enumerate(frames):
        cs = [cval(v, s) for _, _, v in P]
        live = [k for k, c in enumerate(cs) if c is not None]
        # exact averaging identity: sum_k w_k den_k c_k = s1 and sum_k w_k den_k = trD
        num = sum(P[k][1] * s[0] * P[k][2][0].norm() for k in live)
        den = sum(P[k][1] * sum(s[i] * P[k][2][i].norm() for i in range(3)) for k in live)
        assert num == s[0] and den == sum(s), 'averaging identity failed'
        mx = max(cs[k] for k in live)
        assert mx >= cstar, 'max c below s1/trD'
        naive[idx] = next(k for k in live if cs[k] == mx)
        if mx > half:
            sel[idx], kinds[idx] = naive[idx], 'strict'
        elif mx == half:
            assert all(cs[k] == half for k in live), 'dichotomy failed: max c = 1/2 but some c < 1/2'
            kinds[idx] = 'tied'
        else:
            raise AssertionError('max c < 1/2 although s1 >= s2 + s3')
    tied = [i for i, k in enumerate(kinds) if k == 'tied']
    stats['frames_strict'] += kinds.count('strict')
    stats['frames_tied'] += len(tied)
    if tied:
        Z = {}
        for i in tied:
            P, party = frames[i]
            zs = {}
            for k, (_, w, v) in enumerate(P):
                if cval(v, s) is None:
                    continue
                zs[k] = zeta(v, party)
            # exact weighted mean zero of transverse vectors (weights |filtered v1|^2 ~ w|v1|^2)
            for j in (0, 1):
                if s[j + 1] > 0:
                    m = sum((zs[k][j] * (P[k][1] * P[k][2][0].norm()) for k in zs), GQ(0))
                    assert m.iszero(), 'tied frame transverse mean not zero'
            Z[i] = zs
        for _ in range(1000):
            g = [rng.randint(-60, 60) for _ in range(4)]
            if all(gval(g, z, s) != 0 for zs in Z.values() for z in zs.values()):
                break
        else:
            raise RuntimeError('no functional')
        for i in tied:
            pos = [k for k, z in Z[i].items() if gval(g, z, s) > 0]
            assert pos, 'tied frame without g-positive vector'
            sel[i] = rng.choice(pos)
    nA = len(As)
    # verification: all pairs in the common picture, cross pairs separately
    vecs = [(frames[i][0][sel[i]][2], frames[i][1]) for i in range(len(frames))]
    cross_ok = all(not amp(vecs[x][0], vecs[nA + y][0], s).iszero() for x in range(nA) for y in range(len(Bs)))
    all_ok = all(not filt_inner(vecs[i][0], vecs[i][1], vecs[j][0], vecs[j][1], s).iszero()
                 for i in range(len(frames)) for j in range(i + 1, len(frames)))
    nvec = [(frames[i][0][naive[i]][2]) for i in range(len(frames))]
    naive_ok = all(not amp(nvec[x], nvec[nA + y], s).iszero() for x in range(nA) for y in range(len(Bs)))
    labA = [As[x][sel[x]][0] for x in range(nA)]
    labB = [Bs[y][sel[nA + y]][0] for y in range(len(Bs))]
    return cross_ok, all_ok, naive_ok, labA, labB


def game(As, Bs, s):
    V = {}
    for x, P in enumerate(As):
        LA = 1 + max(l for l, _, _ in P)
        for y, Q in enumerate(Bs):
            LB = 1 + max(l for l, _, _ in Q)
            M = np.zeros((LA, LB), dtype=bool)
            for la, _, a in P:
                for lb, _, b in Q:
                    if not M[la, lb] and not amp(a, b, s).iszero():
                        M[la, lb] = True
            V[x, y] = M
    return V


def brute_force(As, Bs, V):
    LA = [1 + max(l for l, _, _ in P) for P in As]
    words = np.array(list(product(*[range(L) for L in LA])), dtype=np.int64)
    good = np.ones(len(words), dtype=bool)
    for y in range(len(Bs)):
        comp = None
        for x in range(len(As)):
            rows = V[x, y][words[:, x], :]
            comp = rows if comp is None else (comp & rows)
        good &= comp.any(axis=1)
    return int(good.sum()), len(words)


def run_instance(name, As, Bs, s, rng, stats, expect_classical=True):
    rec = dict(family=name, s=[str(x) for x in s], nX=len(As), nY=len(Bs),
               outcomesA=[1 + max(l for l, _, _ in P) for P in As],
               outcomesB=[1 + max(l for l, _, _ in Q) for Q in Bs])
    V = game(As, Bs, s)
    goodw, nw = brute_force(As, Bs, V)
    rec['good_alice_words'] = goodw
    rec['alice_words'] = nw
    if expect_classical:
        cross_ok, all_ok, naive_ok, labA, labB = construct(As, Bs, s, rng, stats)
        strat_ok = all(V[x, y][labA[x], labB[y]] for x in range(len(As)) for y in range(len(Bs)))
        rec.update(construction_cross_nonorthogonal=cross_ok, construction_all_pairs_nonorthogonal=all_ok,
                   construction_strategy_perfect=strat_ok, naive_rule_ok=naive_ok)
        assert cross_ok and strat_ok and goodw > 0, rec
    return rec


def main():
    t0 = time.time()
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261206)
    stats = dict(frames_strict=0, frames_tied=0)
    recs = []
    tie_states = [(2, 1, 1), (3, 2, 1), (5, 4, 1), (25, 16, 9), (7, 4, 3), (10, 9, 1), (13, 12, 1), (5, 3, 2)]
    tie_states = [tuple(Fr(x) for x in t) for t in tie_states]
    for s in tie_states:
        assert s[0] == s[1] + s[2] and s[0] >= s[1] >= s[2]
    pts_cache = {s: tied_points(s, rng) for s in tie_states}
    usable = []
    for s, p in pts_cache.items():
        ks = [key(q, s) for q in p]
        nlo, neq, nhi = sum(k < 1 for k in ks), sum(k == 1 for k in ks), sum(k > 1 for k in ks)
        print('tie state', [str(x) for x in s], 'points', len(p), 'lo', nlo, 'eq', neq, 'hi', nhi, flush=True)
        if (nlo and nhi) or neq:
            usable.append(s)
        else:
            print('  SKIPPED (no tied POVM constructible from sampled points)', flush=True)
    tie_states = usable

    # F1: all tied, antipodal partners
    for s in tie_states:
        for it in range(8):
            nA = rng.randint(2, 4)
            As = [tied_povm(s, rng, pts_cache[s]) for _ in range(nA)]
            Bs = [partner(P, rng) for P in As] + [tied_povm(s, rng, pts_cache[s]) for _ in range(rng.randint(0, 1))]
            if rng.random() < 0.5:
                As = [coarse(P, rng) if rng.random() < 0.5 else P for P in As]
                Bs = [coarse(P, rng) if rng.random() < 0.5 else P for P in Bs]
            rng.shuffle(Bs)
            recs.append(run_instance('F1_tie_all_tied_antipodal', As, Bs, s, rng, stats))
    print('F1 done', time.time() - t0, flush=True)

    # F2: tie, tied + strict (Cayley) + partners + coarse-graining
    for s in tie_states:
        for it in range(6):
            As = [tied_povm(s, rng, pts_cache[s]) for _ in range(rng.randint(1, 2))]
            As += [cayley_povm(rng, rng.randint(3, 4)) for _ in range(rng.randint(1, 2))]
            Bs = [partner(P, rng) for P in As[:2]] + [cayley_povm(rng, 3) for _ in range(rng.randint(1, 2))]
            Bs += [tied_povm(s, rng, pts_cache[s]) for _ in range(rng.randint(0, 1))]
            As = [coarse(P, rng) if rng.random() < 0.4 else P for P in As]
            Bs = [coarse(P, rng) if rng.random() < 0.4 else P for P in Bs]
            rng.shuffle(As)
            rng.shuffle(Bs)
            recs.append(run_instance('F2_tie_mixed', As, Bs, s, rng, stats))
    print('F2 done', time.time() - t0, flush=True)

    # F3: Schmidt rank two at the tie (s3 = 0, s1 = s2)
    for s in [(Fr(1), Fr(1), Fr(0)), (Fr(3), Fr(3), Fr(0))]:
        pts = tied_points(s, rng)
        for it in range(8):
            As = [tied_povm(s, rng, pts) for _ in range(rng.randint(1, 3))] + [cayley_povm(rng, 3) for _ in range(rng.randint(0, 1))]
            Bs = [partner(P, rng) for P in As] + [cayley_povm(rng, 3) for _ in range(rng.randint(0, 1))]
            rng.shuffle(Bs)
            recs.append(run_instance('F3_rank2_tie', As, Bs, s, rng, stats))
    print('F3 done', time.time() - t0, flush=True)

    # F4: violating states s1 > s2 + s3 (POVMs built for tie states are valid POVMs here too)
    viol = [(3, 1, 1), (5, 2, 2), (2, 1, 0), (1, 0, 0), (21, 10, 10), (101, 50, 50)]
    for s in [tuple(Fr(x) for x in t) for t in viol]:
        for it in range(5):
            st = rng.choice(tie_states)
            As = [tied_povm(st, rng, pts_cache[st]) for _ in range(rng.randint(1, 2))] + [cayley_povm(rng, 3) for _ in range(rng.randint(1, 2))]
            Bs = [partner(P, rng) for P in As] + [cayley_povm(rng, 4)]
            recs.append(run_instance('F4_violating', As, Bs, s, rng, stats))
    print('F4 done', time.time() - t0, flush=True)

    # F5: real-analogue measurements
    RA, RB = real_analogue()
    f5 = {}
    for t, exp in [((1, 1, 1), False), ((2, 1, 1), True), ((3, 2, 1), True), ((25, 16, 9), True), ((5, 3, 2), True),
                   ((1, 1, 0), True), ((3, 1, 1), True), ((2, 1, 0), True), ((101, 50, 50), True),
                   ((3, 2, 2), False), ((199, 100, 100), False), ((4, 3, 2), False)]:
        s = tuple(Fr(x) for x in t)
        r = run_instance('F5_real_analogue', RA, RB, s, rng, stats, expect_classical=exp)
        r['theorem_applies'] = exp
        recs.append(r)
        f5[str(t)] = r['good_alice_words']
        print('F5', t, 'good words', r['good_alice_words'], '/', r['alice_words'], flush=True)
    assert f5[str((1, 1, 1))] == 0, 'positive control failed: real analogue game classically winnable at Phi_3'

    summ = dict(instances=len(recs), stats=stats,
                by_family={})
    for r in recs:
        fam = summ['by_family'].setdefault(r['family'], dict(n=0, naive_rule_failures=0, min_good_words=None,
                                                             construction_failures=0))
        fam['n'] += 1
        if 'naive_rule_ok' in r:
            fam['naive_rule_failures'] += (not r['naive_rule_ok'])
            fam['construction_failures'] += (not (r['construction_cross_nonorthogonal'] and r['construction_strategy_perfect']))
        fam['min_good_words'] = r['good_alice_words'] if fam['min_good_words'] is None else min(fam['min_good_words'], r['good_alice_words'])
    summ['real_analogue_good_words'] = f5
    summ['seconds'] = time.time() - t0
    print(json.dumps(summ, indent=1), flush=True)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(dict(summary=summ, instances=recs), open(os.path.join(HERE, 'results', 'exact_e2e.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
