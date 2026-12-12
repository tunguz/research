"""Canonical forms with respect to measurements and slot permutations."""


def need(ok, why):
    if not ok:
        raise ValueError(why)


def slots(b):
    while b:
        yield (b & -b).bit_length() - 1
        b &= b - 1


def parse(line):
    w, *nums = line.split()
    g = []
    block = []
    for j in map(int, nums):
        if j:
            block.append(j)
        else:
            need(len(block) >= 3, "short group")
            g.append(tuple(sorted(block)))
            block = []
    need(not block and g, "bad cover output")
    return w, tuple(sorted(g))


def shrink(w, g):
    # A duplicate singleton forbidden-set can be merged in the quantum game.
    return w, tuple(sorted(tuple(sorted(set(h))) for h in g))


def canonical(w, g):
    a = len(w)
    group = [[i for i, x in enumerate(w) if x == k] for k in sorted(set(w))]
    bi = []
    nbr = [[] for i in w]
    for j, h in enumerate(g):
        b = []
        for c in h:
            b.append(len(nbr))
            nbr.append(list(slots(c)))
            for i in slots(c):
                nbr[i].append(b[-1])
        bi.append(b)
    home = {i: h for h in group + bi for i in h}

    def split(col):
        while True:
            tag = [
                (
                    col[i],
                    tuple(sorted(col[j] for j in home[i])),
                    tuple(sorted(col[j] for j in nbr[i])),
                )
                for i in range(len(col))
            ]
            d = {t: j for j, t in enumerate(sorted(set(tag)))}
            nxt = [d[t] for t in tag]
            if len(d) == len(set(col)):
                return nxt
            col = nxt

    def rec(col):
        col = split(col)
        pairs = {}
        for i in range(a):
            pairs.setdefault(col[i], []).append(i)
        small = min(
            (v for v in pairs.values() if len(v) > 1),
            default=None,
            key=lambda v: (len(v), col[v[0]]),
        )
        if small:
            opts = []
            for i in small:
                c = col[:]
                c[i] = max(c) + 1
                opts.append(rec(c))
            return min(opts)
        first = sorted(
            (sorted(h, key=col.__getitem__) for h in group),
            key=lambda h: (len(h), col[h[0]]),
        )
        order = {i: 1 << pos for pos, i in enumerate(v for h in first for v in h)}
        return tuple(map(len, first)), tuple(
            sorted(tuple(sorted(sum(order[i] for i in slots(c)) for c in h)) for h in g)
        )

    return rec([0] * a + [1] * (len(nbr) - a))


def mask(key):
    a, g = key
    return dict(
        alice=list(a),
        bob=list(map(len, g)),
        rows=[
            "".join("0" if x >> i & 1 else "1" for h in g for x in h)
            for i in range(sum(a))
        ],
    )
