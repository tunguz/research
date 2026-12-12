"""Filter extra Alice answers in a hub input and emit the residual games.

The input lines are from trials.cpp. See HUB.md for the argument.
"""

from itertools import product

from simple import bits, groups, keys, red, reduce, unpack, wt


def subsets(m):
    v = m
    while v:
        yield v
        v = (v - 1) & m
    yield 0


def legal(mark, ordinary):
    """A hub shares at most one position per ordinary row. Columns have degree <= 2."""
    seen = 0
    for h in ordinary:
        hit = mark & h
        if wt(hit) > 1 or hit & seen:
            return False
        seen |= hit
    return True


def covered(word, whole):
    return any(h & ~word == 0 for h in whole)


def feasible(data, i, extra):
    """Test each missing ordinary word independently against exact residuals."""
    w, a, b, x, E, y, F = data
    extra |= ((1 << (2 - wt(extra))) - 1) << red(a).bit_length()
    ordinary = a + [extra]
    g = groups(w, a)

    def possible(h):
        if any(h & v and v & ~h for v in E + F):
            return False
        # If h meets v they are from the same input. All of h outside
        # that exact residual must therefore be hit by the corresponding hub.
        p = x | red(h & ~v for v in E if h & v)
        q = y | red(h & ~v for v in F if h & v)
        return not p & q and legal(p, ordinary) and legal(q, ordinary)

    for t in product(*(row for j, row in enumerate(g) if j != i)):
        word = red(t) | extra
        if covered(word, b):
            continue
        free = word & ~red(b)
        if not any(wt(h) >= 3 and possible(h) for h in subsets(free)):
            return False
    return True


def projected(data, i, extra):
    """Enumerate actual hub marks on b and add one auxiliary binary measurement."""
    w, a, b, x, _, y, _ = data
    g = groups(w, a)
    keys.need(not red(sum(g[2:], [])) & ~red(b), "ordinary position outside b")
    rest = {red(t) for t in product(*g[2:])}
    # p is on the enlarged input i. q is on the other hub input.
    if i:
        x, y = y, x
    marks = [v for v in subsets(red(b)) if legal(v, a)]
    p_list = [v for v in marks if not x & ~v and not covered(v, b)]
    q_list = [v for v in marks if not y & ~v and not covered(v, b)]
    for p, q in product(p_list, q_list):
        if p & q:
            continue
        other = [v for v in extra if not v & (p | q)]
        if not other:
            continue
        ans = g[i] + [p] + other
        keys.need(
            all(covered(v | h | u, b) for v in rest for h in ans for u in g[1 - i]),
            "ordinary word outside b",
        )
        # If b misses even one word containing q, the two chosen rays
        # outside groups 2, 3, 4 have zero G inner product.
        u = 1 << red(a).bit_length()
        patterns = {
            (h & red(b)) | (u if any(not covered(v | h | q, b) for v in rest) else 0)
            for h in ans
        }
        if all(h & u for h in patterns):
            continue  # the full enlarged input must span
        first = sorted(h for h in patterns if not any(v != h and not v & ~h for v in patterns))
        rows = first + g[1 - i] + [q | (u << 1)] + sum(g[2:], [])
        label = "0" * len(first) + "111222333444"
        graph = reduce(
            tuple(sum(1 << j for j, h in enumerate(rows) if h & m) for m in bits(v))
            for v in b + [3 * u]
        )
        yield keys.canonical(label, graph)


def generate(r, lines):
    """All keys for records with a genuine extra answer on a hub input."""
    result = set()
    for line in lines:
        s, *ext = line.split(";")
        keys.need(len(ext) == 5 and r in (1, 2), "malformed hub trial")
        if not any(v.strip() for v in ext[:r]):
            continue
        data = unpack(s)
        keys.need(data[0].count("0") == r, "wrong hub count")
        extra = [
            (i, m)
            for i, v in enumerate(ext[:r])
            for m in map(int, v.split())
            if feasible(data, i, m)
        ]
        if not extra:
            continue
        i = extra[0][0]
        keys.need(
            r == 2 and not any(v.strip() for j, v in enumerate(ext) if j != i),
            "more than one input can carry extras",
        )
        result.update(projected(data, i, [v for _, v in extra]))
    return result
