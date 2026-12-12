#!/usr/bin/env python3
"""Second, structurally different exact path (own code, standard library):
arithmetic in Z[w] (w = exp(2 pi i/3), elements (a, b) = a + b w) instead of
Z[sqrt(-3)]; generator lines indexed by ordered ray pairs without
deduplication; T-hitting decided by a direct orthogonality table; cliques of
the complement of the LISTED incompatible pairs enumerated afresh.
Convention: rays a = listed outcome vectors (plain), G = rho_A.
"""
import json
import sys
from fractions import Fraction

ROOT = sys.argv[1]
UNIT = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # zeta^k, zeta = 1 + w


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def cj(x):
    return (x[0] - x[1], -x[1])


def nrm(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def ip(a, b):
    r = (0, 0)
    for i in range(3):
        r = add(r, mul(cj(a[i]), b[i]))
    return r


def sqrt_m3(x, y):
    """x + y sqrt(-3) in Z[w]: sqrt(-3) = 1 + 2w"""
    return (x + y, 2 * y)


def Hm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    e01, e02, e12 = sqrt_m3(x01, y01), sqrt_m3(x02, y02), sqrt_m3(x12, y12)
    return [[(h00, 0), e01, e02], [cj(e01), (h11, 0), e12], [cj(e02), cj(e12), (h22, 0)]]


def qf(H, a, b):
    r = (0, 0)
    for i in range(3):
        t = (0, 0)
        for j in range(3):
            t = add(t, mul(H[i][j], b[j]))
        r = add(r, mul(cj(a[i]), t))
    return r


P = json.load(open(ROOT + '/cert_P435.json'))
W = json.load(open(ROOT + '/cert_W.json'))
M = json.load(open(ROOT + '/cert_member.json'))
rays = [tuple(UNIT[k % 6] for k in e) for B in P['bases'] for e in B]
for x in range(6):
    for i in range(3):
        assert ip(rays[3 * x + i], rays[3 * x + i]) == (3, 0)
        for j in range(3):
            if i != j:
                assert ip(rays[3 * x + i], rays[3 * x + j]) == (0, 0)


def cross(a, b):
    def s(x, y):
        return (x[0] - y[0], x[1] - y[1])
    return (s(mul(a[1], b[2]), mul(a[2], b[1])), s(mul(a[2], b[0]), mul(a[0], b[2])), s(mul(a[0], b[1]), mul(a[1], b[0])))


pairs = [(i, j) for i in range(18) for j in range(18) if i != j]          # ordered, no dedupe
plines = [tuple(cj(c) for c in cross(rays[i], rays[j])) for i, j in pairs]
orth = [[ip(rays[r], v) == (0, 0) for r in range(18)] for v in plines]
for (i, j), o in zip(pairs, orth):
    assert o[i] and o[j]


def plane_ok(H, r):
    x, o = divmod(r, 3)
    b, c = [rays[3 * x + k] for k in range(3) if k != o]
    m11, m22, m12 = qf(H, b, b), qf(H, c, c), qf(H, b, c)
    assert m11[1] == 0 and m22[1] == 0
    return m11[0] >= 0 and m22[0] >= 0 and m11[0] * m22[0] - nrm(m12) >= 0


def goods(h):
    H = Hm(h)
    gl = 0
    for k, v in enumerate(plines):
        q = qf(H, v, v)
        assert q[1] == 0
        if q[0] >= 0:
            gl |= 1 << k
    gp = sum(1 << r for r in range(18) if plane_ok(H, r))
    return sum(h[:3]), gl, gp


def need(T):
    wr = [[3 * x + o for x, o in enumerate(w)] for w in T]
    L = 0
    for k in range(len(plines)):
        if all(any(orth[k][r] for r in rs) for rs in wr):
            L |= 1 << k
    common = set(wr[0])
    for rs in wr[1:]:
        common &= set(rs)
    return L, sum(1 << r for r in common)


report = {}
# W
okW = True
for t in W['tight']:
    H = Hm(t['H'])
    okW &= sum(t['H'][:3]) == 0
    for x, o in enumerate(t['word']):
        okW &= plane_ok(H, 3 * x + o)
S = [sum(Fraction(t['c']) * t['H'][k] for t in W['tight']) for k in range(9)]
okW &= all(v == 0 for v in S) and all(Fraction(t['c']) > 0 for t in W['tight'])
report['W_planes_trace_sum'] = okW
# member (vectors p + q sqrt(-3))
okM = True
for e in M['words']:
    acc = [[(Fraction(0), Fraction(0)) for _ in range(3)] for _ in range(3)]
    for vec, c in e['terms']:
        v = tuple(sqrt_m3(p, q) for p, q in vec)
        okM &= any(ip(rays[3 * x + o], v) == (0, 0) for x, o in enumerate(e['word']))
        c = Fraction(c)
        okM &= c > 0
        for i in range(3):
            for j in range(3):
                z = mul(v[i], cj(v[j]))
                acc[i][j] = (acc[i][j][0] + c * z[0], acc[i][j][1] + c * z[1])
    okM &= all(acc[i][j] == ((Fraction(1) if i == j else Fraction(0)), Fraction(0)) for i in range(3) for j in range(3))
report['member_all_729'] = okM and len({tuple(e['word']) for e in M['words']}) == 729
# P435
G = [goods(h) for h in P['certs']]


def refuted(T):
    L, Pl = need(T)
    return any(tr < 0 and not (L & ~gl) and not (Pl & ~gp) for tr, gl, gp in G)


words = [tuple(w) for w in P['test_set']]
wts = P['weights']
U = P['U']
n = len(words)
listed = {tuple(sorted(p)) for p in P['incompatible_pairs']}
bad_pairs = [p for p in sorted(listed) if not refuted([words[p[0]], words[p[1]]])]
report['listed_pairs'] = len(listed)
report['listed_pairs_not_refuted'] = len(bad_pairs)
adj = [set() for _ in range(n)]
for i in range(n):
    for j in range(i + 1, n):
        if (i, j) not in listed:
            adj[i].add(j)
            adj[j].add(i)
minimal = []
maxlight = 0
stack = [([v], wts[v], {u for u in adj[v] if u > v}) for v in range(n)]
while stack:
    cl, w, cand = stack.pop()
    if w > U:
        if all(w - wts[i] <= U for i in cl):
            minimal.append(cl)
        continue
    maxlight = max(maxlight, w)
    for u in cand:
        stack.append((cl + [u], w + wts[u], {t for t in cand if t > u and t in adj[u]}))
report['minimal_heavy'] = len(minimal)
report['minimal_heavy_sizes'] = sorted({len(c) for c in minimal})
report['minimal_heavy_not_refuted'] = sum(1 for c in minimal if not refuted([words[i] for i in c]))
report['max_light_clique_weight'] = maxlight
report['total_weight'] = sum(wts)
report['U'] = U
report['lower_bound_settings'] = -(-sum(wts) // U)
print(json.dumps(report, indent=1))
json.dump(report, open(sys.argv[2], 'w'), indent=1)
