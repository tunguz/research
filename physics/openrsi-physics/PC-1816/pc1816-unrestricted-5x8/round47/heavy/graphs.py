"""Generate two reserved cycles and the remaining partial graph up to relabelling."""

from itertools import combinations, permutations
from functools import lru_cache
import sys


@lru_cache(None)
def orbit(t):
    return {r[i:] + r[:i] for r in (t, t[::-1]) for i in range(len(r))}


def colours(m, lengths, special):
    # Two marked cycle components. If special, last A position carries
    # the high degree, and its input name is fixed to 0.
    names = "012345"[:m]
    perms = [
        dict(zip(names, p)) for p in permutations(names) if not special or p[0] == "0"
    ]
    left = [3 - special] + [3] * (m - 1)

    def rec(prefix, pool, remaining):
        if not remaining:
            last = "".join(str(j) * k for j, k in enumerate(left))
            for v in sorted(set(permutations(last))):
                yield prefix + "".join(v) + "0" * special
            return
        n = remaining[0]
        seen = set()

        def build(t):
            if len(t) == n:
                if t in seen:
                    return
                stab = []
                for f in pool:
                    w = "".join(f[x] for x in t)
                    seen.update(orbit(w))
                    if t in orbit(w):
                        stab.append(f)
                yield from rec(prefix + t, stab, remaining[1:])
                return
            for j in range(m):
                if left[j]:
                    left[j] -= 1
                    yield from build(t + str(j))
                    left[j] += 1

        yield from build("")

    yield from rec("", perms, lengths)


def remaining(n, side):
    # Write B slots as masks on the n remaining ordinary A vertices,
    # plus a distinguished bit for a heavy Alice slot. Complete with
    # singleton neighbours, which may be unused.
    powers = [1 << j for j in range(n)]
    pairs = [u + v for u, v in combinations(powers, 2)]

    def layouts(start, cap, current):
        if side == "A":
            # A vertex can share at most one neighbour with the hub.
            flags = [i for i, k in enumerate(cap) if k]
            for s in range(1 << len(flags)):
                attach = {i for j, i in enumerate(flags) if (s >> j) & 1}
                yield current + [
                    1 << i for i, k in enumerate(cap) for _ in range(k - (i in attach))
                ] + [(1 << i) + (1 << n) for i in attach]
        else:
            yield current + [1 << i for i, k in enumerate(cap) for _ in range(k)]
        for j in range(start, len(pairs)):
            e = pairs[j]
            if side == "B" and (e & current[0]) == e:
                continue
            new = [k - ((e >> i) & 1) for i, k in enumerate(cap)]
            if min(new) >= 0:
                yield from layouts(j + 1, new, current + [e])

    seen = set()
    for h in [0] if side == "A" else [(1 << k) - 1 for k in range(3, n + 1)]:
        for row in layouts(0, [2 - ((h >> i) & 1) for i in range(n)], [h] if h else []):
            key = tuple(sorted(row))
            if key in seen:
                continue
            yield key
            for p in permutations(powers):

                def relabel(mask):
                    return sum(j for i, j in enumerate(p + (1 << n,)) if mask >> i & 1)

                seen.add(tuple(sorted(map(relabel, row))))


def tasks(m, side, lengths):
    normal = 3 * m - sum(lengths) - (side == "A")
    graphs = list(remaining(normal, side))
    if not graphs:
        return
    base = []
    for n in lengths:
        k = len(base)
        base.extend((1 << (i + k)) + (1 << (k + (i + 1) % n)) for i in range(n))
    for word in colours(m, lengths, int(side == "A")):
        for g in graphs:
            yield word + " " + " ".join(map(str, base + [x << len(base) for x in g]))


if __name__ == "__main__":
    m = int(sys.argv[1])
    for task in tasks(m, sys.argv[2], tuple(map(int, sys.argv[3:]))):
        print(task)
