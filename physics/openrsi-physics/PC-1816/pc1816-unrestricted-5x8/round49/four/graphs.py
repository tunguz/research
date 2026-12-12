"""Generate a marked cycle and the remaining incidences up to relabelling."""
from itertools import combinations, permutations
from functools import lru_cache


@lru_cache(None)
def orbit(t):
    return {r[i:] + r[:i] for r in (t, t[::-1]) for i in range(len(t))}


def colors(side, length):
    # High Alice rays are last. SS places them in a single input.
    suffix = {"BB": "", "AB": "0", "AA": "01", "SS": "00"}[side]
    left = [3 - suffix.count(str(i)) for i in range(4)]
    perms = [
        p for p in permutations("0123") if all(p[int(c)] == c for c in suffix)
    ]
    seen = set()

    def rec(w):
        if len(w) == length:
            if w in seen:
                return
            for p in perms:
                seen.update(orbit("".join(p[int(c)] for c in w)))
            rest = "".join(str(i) * k for i, k in enumerate(left))
            for e in sorted(set(permutations(rest))):
                yield w + "".join(e) + suffix
        else:
            for i in range(4):
                if left[i]:
                    left[i] -= 1
                    yield from rec(w + str(i))
                    left[i] += 1

    yield from rec("")


def exterior(side, length):
    """Every ordering of exterior ordinary vertices is allowed in colors."""
    a = 2 - side.count("B")
    n = 12 - a - length
    pow2 = [1 << i for i in range(n + a)]
    pairs = [u | v for u, v in combinations(pow2, 2) if min(u, v) < 1 << n]

    def hubs():
        if a == 2:
            yield []
        elif a == 1:
            # c indicates adjacency to the high Alice ray.
            for c in (0, 1):
                for i in range(3 - c, n + 1):
                    yield [(1 << i) - 1 + (c << n)]
        else:
            # Intersection size c is at most one. Order by degree.
            for c in (0, 1):
                for i in range(3, n + 1):
                    for j in range(i, n + c - i + 1):
                        yield [(1 << i) - 1, ((1 << j) - 1) << (i - c)]

    def step(row, cap, start):
        # At any point, fill to capacity with singleton leaves.
        yield tuple(sorted(row + sum(([1 << i] * x for i, x in enumerate(cap)), [])))
        for k in range(start, len(pairs)):
            p = pairs[k]
            if any(p & t == p for t in row):
                continue
            new = [x - ((p >> i) & 1) for i, x in enumerate(cap)]
            if min(new) >= 0:
                yield from step(row + [p], new, k + 1)

    for hub in hubs():
        # Quotient only by permutations fixing each high column.
        ps = []
        for perm in permutations(pow2[:n]):
            order = perm + tuple(pow2[n:])
            if any(sum(order[i] for i in range(n + a) if h >> i & 1) != h for h in hub):
                continue
            table = [0]
            for i in order:
                table += [t + i for t in table]
            ps.append(table)
        seen = set()
        cap = [2 - sum((h >> i) & 1 for h in hub) for i in range(n)]
        for v in step(hub, cap, 0):
            if v in seen:
                continue
            seen.update(tuple(sorted(f[i] for i in v)) for f in ps)
            yield v


def tasks(side, length):
    base = [(1 << i) | (1 << ((i + 1) % length)) for i in range(length)]
    tails = [
        " ".join(map(str, base + [x << length for x in row]))
        for row in exterior(side, length)
    ]
    if tails:
        for c in colors(side, length):
            for t in tails:
                yield c + " " + t + "\n"

