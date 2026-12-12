#!/usr/bin/env python3
"""Exact singleton-neighbour obstructions. Python 3.9+, no imports from the search."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod

size = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask(indices):
    return sum(1 << i for i in indices)


def make_triples(m, repeated):
    triples = [[] for _ in range(m)]
    for label, support in enumerate(repeated):
        for x in support:
            triples[x].append(label)
    label = len(repeated)
    for triple in triples:
        while len(triple) < 3:
            triple.append(label)
            label += 1
    return triples


def neighbours(triples):
    adj = [0] * (1+max(map(max, triples)))
    for t in triples:
        for v in t:
            adj[v] |= mask(w for w in t if w != v)
    return adj


def profiles(m):
    """Generate repeated-label supports modulo permutations of the settings."""
    choices = [t for k in range(2, m+1) for t in combinations(range(m), k)]
    number = {t: i for i, t in enumerate(choices)}
    actions = [[number[tuple(sorted(p[x] for x in t))] for t in choices]
               for p in permutations(range(m))]
    pending, seen = [()], {()}
    while pending:
        family = pending.pop()
        complete = make_triples(m, [choices[i] for i in family])
        if not any(size(x & y) > 1 for x, y in combinations(neighbours(complete), 2)):
            yield complete
        for h, new in enumerate(choices):
            if any(len(set(new).intersection(choices[j])) >= 2 for j in family):
                continue
            child = tuple(sorted(family+(h,)))
            if child in seen:
                continue
            t = make_triples(m, [choices[i] for i in child])
            if max(map(len, t)) > 3:
                continue
            pending.append(child)
            seen.update(tuple(sorted(p[i] for i in child)) for p in actions)


def minimal_words(triples):
    pool = sorted({tuple(sorted(set(w))) for w in product(*triples)},
                  key=lambda w: (len(w), w))
    words = []
    for w in pool:
        if not any(u.issubset(w) for u in words):
            words.append(frozenset(w))
    return words


def cover_exists(triples, budget, projective=True):
    """Relax longer targets to triples. Reject pairs only by necessary geometry."""
    words = minimal_words(triples)
    graph = neighbours(triples)
    labels = range(len(graph))
    occurrences = [mask(i for i, w in enumerate(words) if v in w) for v in labels]
    forbidden = [list(map(mask, triples)) for _ in labels]
    if projective:
        for a in labels:
            for h in bits(graph[a]):
                forbidden[a].extend(mask(pair) for pair in combinations(bits(graph[h]), 2))

    targets, covers = [], []
    for k in (2, 3):
        for t in combinations(labels, k):
            c = (1 << len(words))-1
            for v in t:
                c &= occurrences[v]
            if c:
                targets.append(t)
                covers.append(c)
    by_word = [[] for _ in words]
    conflicts = {}
    for j, (t, cover) in enumerate(zip(targets, covers)):
        for i in bits(cover):
            by_word[i].append(j)
        if len(t) == 2:
            for a, b in permutations(t):
                conflicts[a, b] = [q ^ (1 << b) for q in forbidden[a] if q >> b & 1]
    ordered = sorted([(size(c), 1 << j, c) for j, c in enumerate(covers)], reverse=True)

    def enough_capacity(left, slots, excluded):
        # Ignore overlap among the largest remaining masks. Even this upper
        # bound cannot cover 'left' if the sum is smaller than the demand.
        demand = size(left)
        best, total = [0]*slots, 0
        for maximum, bit, c in ordered:
            if maximum <= best[0]:
                break
            if excluded & bit:
                continue
            n = size(left & c)
            if n > best[0]:
                total += n - best[0]
                if total >= demand:
                    return True
                best[0] = n
                best.sort()
        return False

    calls = 0

    def visit(left, slots, adj, excluded):
        nonlocal calls
        calls += 1
        if not left:
            return True
        if not slots:
            return False
        if slots > 1 and not enough_capacity(left, slots, excluded):
            return False
        pivot = (left & -left).bit_length()-1
        choices = [j for j in by_word[pivot] if not excluded >> j & 1]
        if slots == 1:
            choices = [j for j in choices if not left & ~covers[j]]
        for j in sorted(choices, key=lambda i: -size(left & covers[i])):
            # This branch takes j. Later branches skip it.
            excluded |= 1 << j
            after = adj
            if len(targets[j]) == 2:
                a, b = targets[j]
                x, y = adj[a], adj[b]
                if any(q & x == q for q in conflicts[a, b]):
                    continue
                if any(q & y == q for q in conflicts[b, a]):
                    continue
                if any(adj[z] & y for z in bits(x)):
                    continue  # closing an existing length-three path
                after = adj[:]
                after[a], after[b] = x | (1 << b), y | (1 << a)
            if visit(left & ~covers[j], slots-1, after, excluded):
                return True
        return False

    result = visit((1 << len(words))-1, budget, [0]*len(labels), 0)
    return result, calls


def one_special():
    # After fixing one of two alternative outcomes at x, d two-label
    # targets can block at most two of three labels at any other input.
    for m in (5, 6):
        budget = 44//m - 1
        survivors = []
        for k in range(budget+1):
            for d in range(1+(budget-k)//2):
                lower = min(prod(3-j for j in counts) for counts in product(range(3), repeat=m-1)
                            if sum(counts) <= d)
                upper = k*3**(m-3)
                if lower <= upper:
                    survivors.append((k, d, lower, upper))
        require(survivors == ([(3, 2, 27, 27)] if m == 5 else []), "one-slot count")

    # In the equality case three two-label targets must hit all words
    # with the first remaining input fixed at label 0. No star may use
    # all three labels at another input.
    residual = [(0,)+w for w in product(range(3), repeat=3)]
    pairs = [((x, i), (y, j)) for x, y in combinations(range(4), 2)
             for i, j in product(range(3), repeat=2)]
    masks = [mask(k for k, w in enumerate(residual) if w[x] == i and w[y] == j)
             for (x, i), (y, j) in pairs]
    good = 0
    for a, b, c in combinations(range(len(pairs)), 3):
        if size(masks[a] | masks[b] | masks[c]) == len(residual):
            group = [pairs[z] for z in (a, b, c)]
            require(all(u == (0, 0) for u, _ in group), "missing center")
            require(len({v[0] for _, v in group}) == 1, "missing complete triple")
            good += 1
    require(good == 3, "tie resolutions")


def verify():
    one_special()
    print("PASS distinct spanning triples, 5x8 and 6x7 need two multi-incidence slots")
    # A large budget permits a relaxed cover by length-three targets.
    require(cover_exists(make_triples(3, []), 27)[0], "missed positive coverage control")
    for m, n, count in [(4, 11, 9), (5, 8, 20), (6, 7, 50)]:
        cases = list(profiles(m))
        require(len(cases) == count, "incomplete census")
        stats = Counter()
        for t in cases:
            multiplicity = Counter(v for group in t for v in group)
            repeated = sum(v > 1 for v in multiplicity.values())
            if m == 4 and repeated >= 2:
                continue
            result, nodes = cover_exists(t, n, projective=bool(repeated))
            require(not result, f"surviving profile {t}")
            stats["cases"] += 1
            stats["nodes"] += nodes
        require(stats["cases"] == (4 if m == 4 else count), "wrong tested subset")
        print(f"PASS {m}x{n}, {stats['cases']}/{count} projective incidence profiles,"
              f" {stats['nodes']} cover nodes")


if __name__ == "__main__":
    verify()
