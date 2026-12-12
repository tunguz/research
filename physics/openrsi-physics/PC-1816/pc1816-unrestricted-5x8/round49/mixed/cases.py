"""Recover marked incidence masks, including the two chosen directions."""

from pathlib import Path
from itertools import combinations, product
from collections import Counter
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
from keys import canonical, mask, slots, need

A = ((2, 4), (8, 16, 32), (64, 128, 256), (512, 1024, 2048), (4096, 8192, 16384))
FLAT = sum(A, ())
TAG = 32768


def unpack(line):
    p, *v = line.split()
    y = sum(sum(g[int(k) :]) for g, k in zip(A, p))
    g = []
    t = []
    for i in map(int, v):
        if not i:
            g.append(tuple(sorted(t)))
            t = []
        else:
            t.append(i)
    need(not t, "incomplete")
    return y, tuple(sorted(g))


def marked(row):
    y, g = row
    s, h = canonical("x00111222333444y", g + ((TAG,), (TAG | y,)))
    need(s == (1, 1, 2, 3, 3, 3, 3), "input sizes")
    a, b = sorted(t[0] for t in h if len(t) == 1)
    need(a in (1, 2) and a & b, "distinguished vertex")
    x = 3 - a

    def undo(v):
        return (TAG if v & a else 0) | (1 if v & x else 0) | ((v & ~3) >> 1)

    return undo(b) ^ TAG, tuple(
        sorted(tuple(sorted(map(undo, t))) for t in h if len(t) > 1)
    )


def summary(key):
    y, g = key
    return (
        sum(bool(v & y) for v in FLAT),
        len(g),
        sum(1 in h for h in g),
        any(v & TAG for h in g for v in h),
    )


def wt(v):
    return bin(v).count("1")


def nonzero(y):
    # All known Alice groups where y compares positively on just the selected non-neighbours.
    V = []
    for i, g in enumerate(A):
        if sum(bool(y & a) for a in g):
            V.append((sum(g) | (i == 0)) & ~y)
    return V


def restore(k):
    y, g = k
    flat = sum(g, ())
    Y = next((m for m in flat if m & TAG), 0)
    need(not Y or Y & 32766 == y, "wrong Y")
    F = {
        p: 2 - sum(bool(p & m) for m in flat) - int(not Y and bool(p & y)) for p in FLAT
    }
    need(min(F.values()) >= 0, "negative spare")
    # Original x-neighbours and the ordinary neighbours they already share.
    used = sum(m & 32766 for m in flat if m & 1)
    eligible = [p for p in FLAT if F[p] > 0 and not p & used]
    forms = []
    for h in g:
        opts = []
        if 1 in h:
            body = [m for m in h if m != 1]
            for place in range(2 if not Y and not used & y else 1):
                t = body + ([TAG | 1 | y] if place else [])
                for l in range(len(eligible) + 1):
                    for S in combinations(eligible, l):
                        if place and sum(S) & y:
                            continue
                        block = t + [i | 1 for i in S]
                        v = sum(S) | (TAG | y if place else 0)
                        opts.append(
                            (tuple(sorted(block + [1] * max(0, 3 - len(block)))), v)
                        )
                        if len(block) >= 3:
                            opts.append((tuple(sorted(block + [1])), v))
        else:
            can = sorted(
                {m for m in h if not m & 1 and not m & used and (wt(m) == 1 or m & TAG)}
            )
            for l in range(min(len(can), len(h) - 1 - sum(bool(m & 1) for m in h)) + 1):
                for S in combinations(can, l):
                    t = list(h)
                    z = 0
                    for p in S:
                        if p & z:
                            break
                        t[t.index(p)] |= 1
                        z |= p
                    else:
                        opts.append((tuple(sorted(t)), z))
        forms.append(opts)

    def go(i, t, z, single, pair):
        if i == len(g):
            yield tuple(t)
            return
        for h, w in forms[i]:
            if w & z:
                continue
            non = [m for m in h if m & 1 == 0]
            if not non:
                continue
            s = len(non) == 1
            p = len(non) == 2 and non[0] & non[1]
            if s and single or (s or single) and (p or pair):
                continue
            yield from go(i + 1, t + [h], z | w, s or single, p or pair)

    yield from go(0, [], used, False, False)


def valid(y, g):
    flat = sum(g, ())
    Y = next((m for m in flat if m & TAG), 0)
    if Y:
        full = Y & 32767
        V = nonzero(full)
        if min(map(wt, V), default=1) == 0 or sum(wt(v) == 1 for v in V) > 1:
            return False
        for m in flat:
            if any(not v & ~m for v in V) and any(wt(v & ~m) == 1 for v in V):
                return False
    # A hit by a pair forces no single common positive term at any input.
    # A pure X block can hide several slots.
    for p in FLAT:
        by = [h for h in g if all(m & (1 | p) for m in h)]
        if by and any(sum(not m & (1 | p) for m in h) == 1 for h in g):
            return False
    return True


ALL = ((1, 2, 4),) + A[1:]


def extras(y, g):
    flat = sum(g, ())
    avail = {p: 2 - sum(bool(p & m) for m in flat) for p in FLAT}
    hx = sum(1 << i for i, v in enumerate(flat) if v & 1)
    Y = next((1 << i for i, v in enumerate(flat) if v & TAG), 0)
    unique = 0
    t = 0
    blocks = []
    for h in g:
        m = ((1 << len(h)) - 1) << t
        t += len(h)
        blocks.append(m)
        if wt(m & ~hx) == 1:
            unique = m & ~hx
    eligible = [1 << j for j, v in enumerate(flat) if (v & TAG or wt(v) <= 1)]
    options = (
        [0]
        + eligible
        + [
            p | q
            for p, q in combinations(eligible, 2)
            if not flat[p.bit_length() - 1] & flat[q.bit_length() - 1]
        ]
    )
    hits = {p: sum(1 << j for j, v in enumerate(flat) if p & v) for p in (1,) + FLAT}
    out = {}
    for i, r in enumerate(ALL):
        allhit = bool(y & sum(r))
        masks = [m for m in options if not allhit or (m & Y if Y else wt(m) < 2)]
        if not masks:
            continue
        words = []
        for W in product(*(ALL[:i] + ALL[i + 1 :])):
            a = 0
            for p in W:
                a |= hits[p]
            miss = tuple(t & ~a for t in blocks)
            if not all(miss):
                continue
            f = sum(avail[p] for p in W if p != 1)
            cost = 1 + bool(unique) if 1 in W else 3
            if f < cost:
                masks = [
                    m
                    for m in masks
                    if (f + 2 - wt(m) >= cost or any(not k & ~m for k in miss))
                ]
                if not masks:
                    break
            words.append((cost, f, miss, W))
        if not masks:
            continue
        good = []
        for m in masks:
            un = [
                (cost, f, miss, W)
                for cost, f, miss, W in words
                if not any(not k & ~m for k in miss)
            ]
            t = 0
            if un:
                if any(cost == 3 for cost, f, miss, W in un):
                    t = 3
                elif any(not f for cost, f, miss, W in un):
                    if unique:
                        continue
                    t = 1
                else:
                    t = 2
            good.append((m, t))
        if good:
            out[i] = good
    return out


def geometry(y, g, e=None, forced=0):
    # Analyze pairs G-orthogonal by coverage of an input and their intersections with B columns.
    flat = sum(g, ())
    n = 15 + int(e is not None)
    bits = [1 << i for i in range(n)]
    f = [
        (m & 32767) | (TAG if e and (e[0] >> i) & 1 else 0) for i, m in enumerate(flat)
    ]
    Y = next((1 << i for i, v in enumerate(flat) if v & TAG), 0)
    # y mask fixed on ordinary choices even when absent from recorded Bob groups.
    if not Y:
        f.append(y | (TAG if e and e[2] else 0))
    group = []
    pure = 0
    q = 0
    for h in g:
        group.append(((1 << len(h)) - 1) << q)
        for m in h:
            if m == 1:
                pure |= 1 << q
            q += 1
    hit = [sum(1 << j for j, u in enumerate(f) if u & i) for i in bits]
    good = [0] * n
    for j in slots(forced):
        good[0] |= 1 << j
        good[j] |= 1
    if e and e[1] == 1:
        good[0] |= TAG
        good[15] |= 1
    for i in range(n):
        for j in range(i + 1, n):
            s = hit[i] | hit[j]
            if any(not t & ~s for t in group):
                good[i] |= bits[j]
                good[j] |= bits[i]
        if not good[i]:
            continue
        for j in slots(good[i]):
            s = hit[i] | hit[j]
            if any(
                wt(t & ~s) == 1 and (not t & ~s & pure or i == 0 or j == 0)
                for t in group
            ):
                return False
        for j, m in enumerate(f):
            if wt(m & good[i]) > 1:
                if m & bits[i]:
                    return False
                if not m & good[i] == good[i]:
                    # An unrecorded y has unknown x adjacencies. Pure x groups can only
                    # merge rows having the same singleton mask and no original y.
                    if j >= q and not (good[i] & ~m & ~1):
                        continue
                    return False
    return True


def construct(g, e, soft=True, forced=0):
    flat = sum(g, ())
    full = 1 << len(flat)
    hb = {p: sum(1 << j for j, u in enumerate(flat) if u & p) for p in (1,) + FLAT}
    marks = []
    for i, h in enumerate(ALL):
        row = [hb[p] | (full if p & forced else 0) for p in h]
        for m, t in e.get(i, []):
            row.append(m | (full if t == 1 else 0))
        marks.append(row)
    if forced or any(t == 1 for l in e.values() for m, t in l):
        marks[0][0] |= full << 1
        g = g + ((0, 0),)
    marks = [
        sorted(v for v in set(l) if not any(z != v and not z & ~v for z in l))
        for l in marks
    ]
    B = []
    q = 0
    for h in g:
        B.append(((1 << len(h)) - 1) << q)
        q += len(h)
    if soft:
        for w in product(*marks):
            t = 0
            for v in w:
                t |= v
            if not any(not z & ~t for z in B):
                return None
    rows = sum(marks, [])
    b = []
    for h in B:
        g0 = [sum(1 << i for i, v in enumerate(rows) if v >> j & 1) for j in slots(h)]
        b.append(
            tuple(
                sorted(v for v in set(g0) if not any(z != v and not z & ~v for z in g0))
            )
        )
    word = "".join(str(i) * len(t) for i, t in enumerate(marks))
    return word, tuple(sorted(b))


def project(y, g, e):
    if not geometry(y, g):
        return None
    Y = next((1 << i for i, v in enumerate(sum(g, ())) if v & TAG), 0)
    opts = {}
    for i, raw in e.items():
        for m, t in raw:
            if Y:
                ok = geometry(y, g, (m, t, False))
            else:
                ok = any(
                    geometry(y, g, (m, t, z))
                    for z in (False, True)
                    if z or not y & sum(A[i])
                )
            if ok:
                opts.setdefault(i, []).append((m, t))
    return opts


def complete(g, e):
    known = [sum(r) for i, r in enumerate(ALL) if i not in e]
    if len(known) > 1:
        for u, v in combinations(sum(g, ()), 2):
            if any(not h & ~(u | v) for h in known) and any(
                wt(h & ~(u | v)) == 1 for h in known
            ):
                return False
    return True
