"""Local restrictions from unrecorded inputs and the choice of triples."""

from cases import *


def t3(y, g, e):
    flat = sum(g, ())
    old = {p: sum(1 << j for j, u in enumerate(flat) if u & p) for p in FLAT}
    avail = {p: 2 - wt(m) for p, m in old.items()}
    b = []
    q = 0
    for h in g:
        b.append(((1 << len(h)) - 1) << q)
        q += len(h)
    result = {}
    for i, opts in e.items():
        for m, t in opts:
            if t != 3:
                continue
            S = set()
            for W in product(*(A[:i] + A[i + 1 :])):
                hit = m
                for p in W:
                    hit |= old[p]
                if any(not z & ~hit for z in b):
                    continue
                S.add(tuple(p for p in W if avail[p]))
            result[i, m] = (sorted(p[0] for p in S if len(p) == 1), S)
    return result


def limit_t3(y, g, e):
    flat = sum(g, ())
    need(
        any(v & TAG for v in flat) or wt(y) < 3,
        "unrecorded high direction with three selected neighbours",
    )
    spare = {p: 2 - sum(bool(v & p) for v in flat) for p in FLAT}
    body = {i: list(l) for i, l in e.items()}
    forced = {}
    for (i, m), (P, n) in t3(y, g, e).items():
        single = [p for p in P if spare[p] == 1]
        bad = bool(single and m) or bool(len(P) > 1 and m)
        if wt(m) == 1:
            for p in FLAT:
                qset = {
                    sum(w) - p
                    for w in n
                    if len(w) == 2 and p in w and all(spare[r] == 1 for r in w)
                }
                if len(qset) > 2:
                    bad = True
        if single:
            bad |= len(P) > 2
            bad |= any(wt(sum(P) & v) > 1 for v in flat)
            if not bad:
                forced[i, m] = sum(P)
        if len(P) >= 2 and not bad:
            forced[i, m] = sum(P)
        if bad:
            body[i].remove((m, 3))

    def go(d, seen):
        for j, h in enumerate(seen):
            if not h:
                continue
            if any(wt(h & u) >= 2 for u in seen[:j]):
                return
        if d == len(forced):
            yield {i: l for i, l in body.items() if l}
            return
        i, m = list(forced)[d]
        yield from go(d + 1, seen + [forced[i, m]])
        l = body[i]
        body[i] = [(v, t) for v, t in l if v != m]
        yield from go(d + 1, seen + [0])
        body[i] = l

    if any(p & q for p, q in combinations(forced.values(), 2)):
        yield from go(0, [])
    else:
        yield {i: l for i, l in body.items() if l}


def preference(y, g, e):
    Y = next((1 << i for i, v in enumerate(sum(g, ())) if v & TAG), 0)
    if not Y:
        return e
    gt = {p for p in FLAT if any(all(m & (1 | p) for m in h) for h in g)}
    out = {}
    for i, raw in e.items():
        for m, t in raw:
            if any(p in gt and bool(p & y) == bool(m & Y) for p in A[i]):
                # t=3 still needs its ordinary obligations.
                if t != 3:
                    t = 1
                if not geometry(y, g, (m, 1, False)):
                    continue
            out.setdefault(i, []).append((m, t))
    return out
