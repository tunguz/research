"""Independent geometry for the 7-basis Fourier configuration (exact Z[omega]).

Rays, special lines (common perpendiculars of pairs of distinct rays) and
their exact orthogonality sets are computed with integer arithmetic.
Word indexing: w = (w_0, j_0..j_5); w_0 in {0,1,2} = e1,e2,e3; j_b = column of
diag(1,1,zeta^b) F.  Numeric copies are provided for LP/SDP work.
"""
import itertools

import numpy as np

from exact_cover import ONE, ZERO, OMEGA, ZETA, add, mul, conj, neg, ip, build_alice

W = np.exp(2j * np.pi / 3)


def tonum(x):
    return x[0] + x[1] * W


def vnum(v):
    return np.array([tonum(c) for c in v], dtype=complex)


def cross_conj(a, b):
    """conj(a x b): orthogonal (w.r.t. <u,v> = u^dag v) to a and b."""
    c = (add(mul(a[1], b[2]), neg(mul(a[2], b[1]))),
         add(mul(a[2], b[0]), neg(mul(a[0], b[2]))),
         add(mul(a[0], b[1]), neg(mul(a[1], b[0]))))
    return tuple(conj(z) for z in c)


def norm2(v):
    return ip(v, v)[0]     # real integer (imag part 0)


def parallel(u, v):
    p = ip(u, v)
    pp = mul(p, conj(p))
    return pp[1] == 0 and pp[0] == norm2(u) * norm2(v)


def setup():
    al = build_alice()
    m = len(al)
    slots = [(x, o) for x in range(m) for o in range(3)]
    rays = [al[x][o] for (x, o) in slots]
    # distinct rays?
    for u, v in itertools.combinations(rays, 2):
        assert not parallel(u, v)
    lines = []
    for u, v in itertools.combinations(rays, 2):
        s = cross_conj(u, v)
        if all(z == ZERO for z in s):
            continue
        if not any(parallel(s, t) for t in lines):
            lines.append(s)
    Z = []
    for s in lines:
        Z.append(frozenset(i for i, r in enumerate(rays) if ip(s, r) == ZERO))
    return al, m, slots, rays, lines, Z


AL, M, SLOTS, RAYS, LINES, ZSETS = setup()
SLOT_INDEX = {s: i for i, s in enumerate(SLOTS)}
WORDS = list(itertools.product(range(3), repeat=M))
WINDEX = {w: i for i, w in enumerate(WORDS)}
RAYS_N = [vnum(r) / np.linalg.norm(vnum(r)) for r in RAYS]
LINES_N = [vnum(s) / np.linalg.norm(vnum(s)) for s in LINES]


def word_slots(w):
    return [SLOT_INDEX[(x, w[x])] for x in range(M)]


# line l hits word w iff Z(l) meets the word's slots
WORD_SLOTS = [frozenset(word_slots(w)) for w in WORDS]
LINE_HITS = []          # for each line: bitmask over words
for z in ZSETS:
    h = 0
    for wi, ws in enumerate(WORD_SLOTS):
        if z & ws:
            h |= 1 << wi
    LINE_HITS.append(h)
RAY_HITS = []           # plane a^perp hits words containing ray a
for i in range(len(RAYS)):
    h = 0
    for wi, ws in enumerate(WORD_SLOTS):
        if i in ws:
            h |= 1 << wi
    RAY_HITS.append(h)


def eligible(Tidx):
    """Eligible line indices and plane (ray) indices for a word set (list of word indices)."""
    Ls = [k for k in range(len(LINES)) if all((LINE_HITS[k] >> w) & 1 for w in Tidx)]
    common = set(WORD_SLOTS[Tidx[0]])
    for w in Tidx[1:]:
        common &= WORD_SLOTS[w]
    return Ls, sorted(common)


def perp_basis_exact(a):
    """Two Z[omega] vectors spanning a^perp (exact)."""
    cands = []
    for e in [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]:
        s = cross_conj(a, e)
        if any(z != ZERO for z in s):
            cands.append(s)
    for u, v in itertools.combinations(cands, 2):
        # independent?
        if not parallel(u, v):
            return u, v
    raise RuntimeError
