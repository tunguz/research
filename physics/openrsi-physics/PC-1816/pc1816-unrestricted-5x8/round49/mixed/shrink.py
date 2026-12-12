from cases import *


def simplify(game):
    w, g = game
    # Interpret projections as columns on each Alice outcome
    b = []
    q = 0
    for h in g:
        b.append(((1 << len(h)) - 1) << q)
        q += len(h)
    flat = sum(g, ())
    rows = [
        [
            sum(1 << j for j, v in enumerate(flat) if v >> i & 1)
            for i, c in enumerate(w)
            if c == a
        ]
        for a in sorted(set(w))
    ]
    for i in sorted(range(len(rows)), key=lambda i: -len(rows[i])):
        R = rows[i]
        if len(R) <= 3:
            continue
        values = set(R)
        if max(map(wt, R)) <= 7:
            values.update(t for m in R for t in subsets(m))
        else:
            for m in R:
                values.update([m & t for t in values])
        candidates = set(values)
        for word in product(*(rows[:i] + rows[i + 1 :])):
            u = 0
            for t in word:
                u |= t
            miss = tuple(t & ~u for t in b)
            if not all(miss):
                continue
            candidates = {p for p in candidates if any(not h & ~p for h in miss)}
        left = set(R)
        out = []
        while left:
            opts = [(sum(not t & ~p for p in left), -wt(t), t) for t in candidates]
            count, _, z = max(opts)
            need(count > 0, "unblocked simplified game")
            out.append(z)
            left = {p for p in left if z & ~p}
        rows[i] = sorted(out)
    full = sum(rows, [])
    bg = []
    for h in b:
        g0 = [sum(1 << i for i, v in enumerate(full) if v >> j & 1) for j in slots(h)]
        if 0 in g0:
            continue
        bg.append(
            tuple(
                sorted(v for v in set(g0) if not any(z != v and not z & ~v for z in g0))
            )
        )
    word = "".join(str(i) * len(t) for i, t in enumerate(rows))
    return word, tuple(sorted(bg))


def subsets(m):
    t = m
    while t:
        yield t
        t = (t - 1) & m
    yield 0
