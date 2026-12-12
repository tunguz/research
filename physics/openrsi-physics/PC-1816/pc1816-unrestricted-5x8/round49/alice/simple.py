"""Projected games for the branch in which Alice has three directions per input."""

from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from collections import Counter
from operator import or_
import functools, sys, json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
import keys


def red(X):
    return functools.reduce(or_, X, 0)


def wt(a):
    return bin(a).count("1")


def groups(w, A):
    return [[v for j, v in zip(w, A) if j == str(i)] for i in range(5)]


def bits(z):
    while z:
        yield z & -z
        z &= z - 1


def unpack(t):
    w, b, x, y = t.split(":")
    w, *a = w.split()
    X, *E = map(int, x.split())
    Y, *F = map(int, y.split())
    return w, list(map(int, a)), list(map(int, b.split())), X, E, Y, F


def reduce(g):
    return tuple(
        sorted(
            set(
                tuple(
                    sorted(
                        p for p in set(h) if not any(p != q and q & ~p == 0 for q in h)
                    )
                )
                for h in g
            )
        )
    )


def project(s):
    w, a, b, x, E, y, F = unpack(s)
    r = 1 if w.count("0") == 1 else 2
    hits = a + [x, y]
    col = {m: sum(1 << i for i, v in enumerate(hits) if m & v) for m in bits(red(a))}
    P, Q = 1 << 13, 1 << 14
    g = [tuple(col[j] for j in bits(h)) for h in b]
    g.extend([(P,) + tuple(col[j] for j in bits(h)) for h in E])
    g.extend([(Q,) + tuple(col[j] for j in bits(h)) for h in F])
    label = w + "0" + str(r - 1)
    if r == 1:
        yield label, reduce(g)
        return
    shared = {u & v for u in E for v in F if u & v}
    single = set(h for h in E + F if not any(h & z for z in shared))
    opt = set(h & ~(x | y) for h in b) | single
    extra = red(a) & ~red(b + E + F)
    # A common singleton forces <x,Gy> nonzero. Optional marks on
    # unmatched groups need not be known in this branch.
    if not any(wt(h) == 1 for h in shared):
        yield label, reduce(g + [(P, Q)])
    if 0 in opt:
        return
    known = opt | shared
    sold = groups(w, a)
    words = {
        red(t) for t in product(*sold[2:]) if not any(not h & ~red(t) for h in known)
    }
    g.extend([(P, Q) + tuple(col[j] for j in bits(h)) for h in shared])
    col = {m: z & 8191 for m, z in col.items()}
    solo = sum(m for m, z in col.items() if wt(z) == 1)

    def rec(G, W, left, free):
        if not W:
            yield label, reduce(G)
            return
        z = min(W, key=lambda u: (wt(u & (free | red(left))), u))
        for h in left:
            if h & ~(solo | z):
                continue
            t = z & h
            while t:
                if not h & ~(t | solo):
                    # The positive slots are exactly t in this projection.
                    yield from rec(
                        G + [(P, Q) + tuple(col[j] for j in bits(t))],
                        {u for u in W if t & ~u},
                        left - {h},
                        free,
                    )
                t = (t - 1) & z & h
        t = z & free
        while t:
            yield from rec(
                G + [(P, Q) + tuple(col[j] for j in bits(t))],
                {u for u in W if t & ~u},
                left,
                free & ~t,
            )
            t = (t - 1) & z & free

    yield from rec(g, words, opt, extra)


def filt(t):
    u, b, x, y = t.split(":")
    w, *a = u.split()
    a = list(map(int, a))
    B = list(map(int, b.split()))
    X, *E = map(int, x.split())
    Y, *F = map(int, y.split())
    r = 1 if w.count("0") == 1 else 2
    w += "0" + str(r - 1)
    G = [sum(1 << j for j, v in enumerate(w) if v == str(i)) for i in range(5)]
    adj = a + [X, Y]
    paired = [0] * 15
    for i, j in combinations(range(15), 2):
        if any(not h & ~(adj[i] | adj[j]) for h in B) or (
            j >= 13 and i < 13 and any(not h & ~a[i] for h in (E if j == 13 else F))
        ):
            paired[i] |= 1 << j
            paired[j] |= 1 << i
    if any(not g & ~h for g in G for h in paired):
        return False
    return True


def job(L):
    s = set()
    n = 0
    for line in L:
        part = line.split(";")[0]
        if filt(part):
            n += 1
            s.update(project(part))
    return {keys.canonical(w, g) for w, g in s}, n
