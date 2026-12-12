#!/usr/bin/env python3
"""Standalone exact checker (Python standard library only) for the claim:

  For the seven Alice bases  {standard basis} u {diag(1,1,zeta^b) F : b = 0..5}
  (zeta = exp(i pi/3), F_jk = w^(jk)/sqrt3, w = zeta^2), any shared two-qutrit
  state whose Alice marginal G (trace one) satisfies ||3G - I||_F <= r, and
  arbitrary finite Bob POVMs: if Bob has at most 6 inputs, every game won with
  probability one by the quantum strategy has a perfect classical strategy.

Argument (see the docstring of main()): a Bob input refines into rank-one terms
v v^+ summing to G; the words it excludes form a set T with G in C(T), where
C(T) = cone{v v^+ : v a special line hitting every word of T}
     + sum{PSD(a^perp) : a an Alice ray in every word of T}.
Each separator K below is nonnegative on a set of generators and satisfies
Tr(K G) < 0 on the ball, so no G of the ball lies in a cone built only from
those generators.  A word-first enumeration over weighted words shows that any
set T with G in C(T) has weight <= CAP; 6 * CAP < total weight finishes.

All arithmetic is exact: elements of Z[w] are integer pairs (a, b) = a + b w.
Usage: python3 verify_ball.py CERT.json [--radius-num N --radius-den D]
                              [--drop-separators K] [--corrupt]
"""
import argparse
import itertools
import json
import sys
from fractions import Fraction


# ------------------------------------------------------------ Z[w] arithmetic
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)          # w^2 = -1 - w


def conj(x):
    return (x[0] - x[1], -x[1])                               # conj(w) = w^2 = -1 - w


def norm(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


ZERO, ONE = (0, 0), (1, 0)
W1 = (0, 1)                                                  # w
ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]  # zeta^k, zeta = 1 + w


def wpow(k):
    return ZETA[(2 * k) % 6]


def inner(u, v):                                             # <u, v> = sum conj(u_i) v_i
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def cross(a, b):
    return (sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0])))


def perp(a, b):
    return tuple(conj(x) for x in cross(a, b))


def is_zero_vec(v):
    return all(x == ZERO for x in v)


def canon(v):
    """canonical key of the complex line through v: divide by first nonzero entry
    (exact, in Q(w))."""
    k = next(i for i, x in enumerate(v) if x != ZERO)
    n = norm(v[k])
    out = []
    for x in v:
        p = mul(x, conj(v[k]))
        out.append((Fraction(p[0], n), Fraction(p[1], n)))
    return tuple(out)


# ------------------------------------------------------------ configuration
def configuration():
    """Steered rays a = conj(u) of the outcome vectors u (unnormalised, Z[w])."""
    E = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
    bases = [E]
    for b in range(6):
        B = []
        for k in range(3):
            u = (ONE, wpow(k), mul(ZETA[b], wpow(2 * k)))     # column k of diag(1,1,zeta^b) F, times sqrt3
            B.append(tuple(conj(x) for x in u))
        bases.append(B)
    return bases


def check_configuration(bases):
    rays = [a for B in bases for a in B]
    for B in bases:
        for a, b in itertools.combinations(B, 2):
            assert inner(a, b) == ZERO, 'basis not orthogonal'
    keys = [canon(a) for a in rays]
    assert len(set(keys)) == 21, 'rays not pairwise distinct'
    # closed under complex conjugation (so the steered convention is immaterial)
    bkeys = {frozenset(canon(a) for a in B) for B in bases}
    for B in bases:
        assert frozenset(canon(tuple(conj(x) for x in a)) for a in B) in bkeys
    return rays


def geometry(bases):
    rays = check_configuration(bases)
    lines = {}
    for i, j in itertools.combinations(range(len(rays)), 2):
        p = perp(rays[i], rays[j])
        assert not is_zero_vec(p)
        lines.setdefault(canon(p), p)
    lines = list(lines.values())
    inc = [frozenset(s for s, a in enumerate(rays) if inner(v, a) == ZERO) for v in lines]
    assert all(len(I) >= 2 for I in inc)
    planes = []
    E = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
    for a in rays:
        u1 = next(perp(a, e) for e in E if not is_zero_vec(perp(a, e)))
        u2 = perp(a, u1)
        assert inner(a, u1) == ZERO and inner(a, u2) == ZERO and inner(u1, u2) == ZERO
        planes.append((u1, u2))
    return rays, lines, inc, planes


# ------------------------------------------------------------ Hermitian forms
def qform(K, u, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), K[i][j]), v[j]))
    return s


def read_hermitian(M):
    K = [[tuple(int(t) for t in M[i][j]) for j in range(3)] for i in range(3)]
    for i in range(3):
        assert K[i][i][1] == 0, 'diagonal not real'
        for j in range(3):
            assert K[j][i] == conj(K[i][j]), 'not Hermitian'
    return K


def ball_margin_ok(K, rn, rd):
    """Tr K < 0 and (Tr K)^2 > r^2 ||K0||_F^2, K0 = K - Tr(K) I / 3, r = rn/rd.
    Then for trace-one G with ||3G - I||_F <= r:
      3 Tr(K G) = Tr K + Tr(K0 (3G - I)) <= Tr K + r ||K0||_F < 0  (Cauchy-Schwarz)."""
    tr = K[0][0][0] + K[1][1][0] + K[2][2][0]
    fro2 = sum(K[i][i][0] ** 2 for i in range(3)) + 2 * sum(norm(K[i][j]) for i in range(3) for j in range(i + 1, 3))
    # ||K0||^2 = fro2 - tr^2/3 ;  condition  rd^2 tr^2 > rn^2 (fro2 - tr^2/3)
    return tr < 0 and 3 * rd * rd * tr * tr > rn * rn * (3 * fro2 - tr * tr)


def positivity_mask(K, lines, planes):
    m = 0
    for l, v in enumerate(lines):
        q = qform(K, v, v)
        assert q[1] == 0
        if q[0] >= 0:
            m |= 1 << l
    nl = len(lines)
    for p, (u1, u2) in enumerate(planes):
        a = qform(K, u1, u1)
        b = qform(K, u2, u2)
        c = qform(K, u1, u2)
        assert a[1] == 0 and b[1] == 0
        if a[0] >= 0 and b[0] >= 0 and a[0] * b[0] - norm(c) >= 0:      # PSD on the whole plane
            m |= 1 << (nl + p)
    return m


# ------------------------------------------------------------ main check
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--radius-num', type=int)
    ap.add_argument('--radius-den', type=int)
    ap.add_argument('--drop-separators', type=int, default=0, help='negative control: drop every k-th separator')
    ap.add_argument('--corrupt', action='store_true', help='negative control: flip the sign of each separator')
    ap.add_argument('--bob', type=int, default=6)
    args = ap.parse_args()
    assert __debug__, 'run with assertions enabled'
    cert = json.load(open(args.cert))
    rn2, rd2 = cert['radius_squared']
    rn = int(round(rn2 ** 0.5))
    rd = int(round(rd2 ** 0.5))
    assert rn * rn == rn2 and rd * rd == rd2
    if args.radius_num:
        rn, rd = args.radius_num, args.radius_den
    bases = configuration()
    rays, lines, inc, planes = geometry(bases)
    nl, ng = len(lines), len(lines) + len(rays)
    assert nl == 90 and ng == 111, (nl, ng)
    slot = {canon(a): (x, o) for x, B in enumerate(bases) for o, a in enumerate(B)}
    ray_index = {canon(a): s for s, a in enumerate(rays)}

    # eligible generators of a word: lines orthogonal to some ray of the word, planes of its rays
    def elig(word_rays):
        S = {ray_index[canon(a)] for a in word_rays}
        e = 0
        for l in range(nl):
            if inc[l] & S:
                e |= 1 << l
        for s in S:
            e |= 1 << (nl + s)
        return e

    words = []
    for wspec, wt in cert['weighted_words']:
        # word given as 7 outcome indices in the reference ordering of round one
        # (attack/povm/families/data/cfg_queue1.json); translate to rays via
        # the explicit table in the certificate if present, else via 'word_rays'.
        words.append((wspec, int(wt)))
    table = cert['ray_table']          # list over Alice settings of 3 rays each, exact Z[w] pairs
    tab = [[tuple(tuple(int(t) for t in z) for z in a) for a in B] for B in table]
    # the table must be exactly our configuration (same bases, any order)
    tb = {frozenset(canon(a) for a in B) for B in tab}
    ob = {frozenset(canon(a) for a in B) for B in bases}
    assert tb == ob, 'ray table is not the configuration'
    W = []
    for wspec, wt in words:
        assert len(wspec) == 7 and wt > 0
        wr = [tab[x][o] for x, o in enumerate(wspec)]
        assert len({slot[canon(a)][0] for a in wr}) == 7, 'word must pick one ray from each basis'
        W.append((elig(wr), wt, tuple(wspec)))
    assert len({w[2] for w in W}) == len(W), 'duplicate words'
    total = sum(wt for _, wt, _ in W)

    seps = [read_hermitian(M) for M in cert['separators']]
    if args.drop_separators:
        seps = [K for i, K in enumerate(seps) if i % args.drop_separators]
    if args.corrupt:
        seps = [[[(-K[i][j][0], -K[i][j][1]) for j in range(3)] for i in range(3)] for K in seps]
    bad = [i for i, K in enumerate(seps) if not ball_margin_ok(K, rn, rd)]
    if bad:
        print(json.dumps({'verdict': 'FAIL', 'reason': '%d separators fail the ball margin' % len(bad)}))
        sys.exit(1)
    masks = [positivity_mask(K, lines, planes) for K in seps]

    def separated(E):
        return any(E & ~m == 0 for m in masks)

    states = {(1 << ng) - 1: 0}
    for e, wt, _ in W:
        new = {}
        for E, val in states.items():
            E2 = E & e
            v2 = val + wt
            if v2 > max(states.get(E2, -1), new.get(E2, -1)):
                new[E2] = v2
        for E2, v2 in new.items():
            if not separated(E2):
                states[E2] = v2
    cap = max(states.values())
    ok = args.bob * cap < total
    print(json.dumps({'verdict': 'OK' if ok else 'FAIL', 'radius': '%d/%d' % (rn, rd),
                      'special_lines': nl, 'generators': ng, 'weighted_words': len(W), 'total_weight': total,
                      'separators': len(seps), 'unseparated_states': len(states), 'cap': cap,
                      'bob_settings_tested': args.bob,
                      'conclusion': ('no game with <= %d Bob inputs for any state with ||3G-I||_F <= %d/%d'
                                     % (args.bob, rn, rd)) if ok else 'certificate does not prove the claim'}))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
