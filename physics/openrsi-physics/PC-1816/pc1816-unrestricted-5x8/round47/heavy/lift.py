"""Replace a free fifth measurement by the minimal ways its rays can block remaining words."""

from itertools import combinations, product
from keys import slots, canonical, need


def projection(w, g):
    involved = set(w[:10])
    need(len(involved) == 4, "bad four-input reduction")
    ordinary = [i for i, a in enumerate(w) if a in involved]
    fixed = "".join(w[i] for i in ordinary)

    def small(z):
        return sum((z >> i & 1) << j for j, i in enumerate(ordinary))

    groups = tuple(
        tuple(sorted(set(map(small, h)))) for h in g if any(x & 1023 for x in h)
    )
    return canonical(fixed, groups)


def universal(key):
    a, groups = key
    need(list(a) == [3] * 4, "bad projection")
    # The only vertices outside the two cycles are the two not lying
    # on cycles when each degree-two projected column becomes an edge.
    nbr = [[] for _ in range(12)]
    for h in groups:
        for j in h:
            members = list(slots(j))
            if len(members) == 2:
                i, k = members
                nbr[i].append(k)
                nbr[k].append(i)
    outside = [i for i in range(12) if len(nbr[i]) < 2]
    need(len(outside) == 2, "projection is missing its two outside positions")
    u, v = [1 << i for i in outside]
    for paired in (False, True):
        # Two binary tests handle all X-u, X-v pairs respectively.
        # An input blocking u and v makes extra triple tests redundant.
        # Otherwise at most two different measurements can block only
        # at the triple X,u,v, each using a common non-hub neighbour.
        g = list(groups) + [(u, 0), (v, 0)] + ([(u, v)] if paired else [(u, v, 0)] * 2)
        blocked = []
        eligible = []
        for j, h in enumerate(g):
            for c, m in enumerate(h):
                blocked.append(m)
                if j < len(groups):
                    # The ten cycle columns have no spare incidence.
                    if m & ~(u | v) == 0:
                        eligible.append(len(blocked) - 1)
                elif m == 0:
                    eligible.append(len(blocked) - 1)
        ranges = []
        t = 0
        for h in g:
            ranges.append(sum(1 << i for i in range(t, t + len(h))))
            t += len(h)
        words = []
        for x in product(*(range(j, j + 3) for j in range(0, 12, 3))):
            chosen = sum(1 << i for i in x)
            hits = sum(1 << i for i, m in enumerate(blocked) if chosen & m)
            options = [h & ~hits for h in ranges]
            if 0 not in options:
                words.append(options)
        # All possible single outcomes annihilating at most two columns.
        covers = []
        for size in range(3):
            for c in combinations(eligible, size):
                z = sum(1 << i for i in c)
                if any(not (h & ~z) for h in ranges):
                    continue
                if any(not (q & ~z) for q in covers):
                    continue
                if all(any(not (p & ~z) for p in word) for word in words):
                    covers.append(z)
        if not covers:
            continue
        cols = [
            m + sum((1 << (12 + k)) for k, q in enumerate(covers) if q >> i & 1)
            for i, m in enumerate(blocked)
        ]
        yield (3, 3, 3, 3, len(covers)), tuple(
            tuple(cols[i] for i in slots(h)) for h in ranges
        )
