#!/usr/bin/env python3
"""Round 45. Exact disjoint spanning-list test. Standard library, Python >= 3.9.

The pair/triple search is adapted from Round 44. All inputs are generated
here. See PROOF.md for the two tests on branches deleted by the relaxation.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


size = getattr(int, "bit_count", lambda value: bin(value).count("1"))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bits(value):
    while value:
        low = value & -value
        yield low.bit_length() - 1
        value ^= low


def mask(indices):
    return sum(1 << i for i in indices)


def exceptional_cases(original, c):
    """One mandatory label per exceptional input. Repetitions permitted."""
    seen = set()
    for positions in combinations_with_replacement(range(len(original)), c):
        multiplicities = Counter(positions)
        choices = [range(1, multiplicities[i]+1) if i in multiplicities else [0]
                   for i in range(len(original))]
        for removed in product(*choices):
            case = tuple(sorted((s-d, s) for s, d in zip(original, removed)))
            if case not in seen:
                yield case
                seen.add(case)


def volume(case, budget):
    """True when a uniform measure on a rectangle rules out every cover."""
    if case[0][0]*case[1][0] > budget:
        return True
    if case[0][0] != 1:
        return False
    # The first label is fixed. Remove the neighbours it has via pair
    # targets. Each remaining target needs at least two other labels.
    other = case[1:]
    for counts in product(*(range(min(r, s-1)+1) for r, s in other)):
        a, b = sorted(r-d for (r, _), d in zip(other, counts))[:2]
        if a*b <= budget - sum(counts):
            return False
    return True


def discharge(case, rows, c, targets, spare, adj):
    """A residual cover must ALSO cover the deleted branches."""
    cuts = [s-r for r, s in case]
    # Concentrated deletions. One remaining label a. The omitted labels
    # have distinct exceptional inputs. Select two independent witnesses.
    if c >= 2 and cuts == [c]+[0]*(len(rows)-1) and size(rows[0]) == 1:
        a, = bits(rows[0])
        for row in rows[1:]:
            neighbours = adj[a] & row
            if not neighbours:
                continue
            # Use a G-neighbour on this row instead of its complement.
            avoided = (1 << a) | (row ^ neighbours)
            available = spare + sum(not (t & avoided) for t in targets)
            if available < min(2, size(neighbours)):
                return "concentrated"
    # Two cuts on two inputs. A whole two-label cylinder can have
    # only the exceptional input corresponding to the omitted label.
    if c == 2 and cuts == [1, 1]+[0]*(len(rows)-2) and not spare:
        for x, y in ((0, 1), (1, 0)):
            for a in bits(rows[x]):
                if adj[a] & rows[y] != rows[y]:
                    continue
                avoided = (rows[x] ^ (1 << a)) | rows[y]
                if all(t & avoided for t in targets):
                    return "split"
    return None


def survives(case, budget, c, stats):
    """Would a pure cover pass all necessary conditions?"""
    start = 0
    rows = []
    for r, _ in case:
        rows.append(((1 << r) - 1) << start)
        start += r
    labels = range(start)
    words = list(product(*(list(bits(row)) for row in rows)))
    full = (1 << len(words))-1
    occurrence = [mask(i for i, w in enumerate(words) if a in w) for a in labels]
    # A pair neighbourhood must avoid full originally spanning lists.
    forbidden = [0]*start
    for row, (r, s) in zip(rows, case):
        if r == s:
            for a in bits(row):
                forbidden[a] = row ^ (1 << a)
    covers, pairs, targets = [], [], []
    hitting = [[] for _ in words]
    for k in (2, 3):
        for t in combinations(labels, k):
            cover = full
            for a in t:
                cover &= occurrence[a]
            if cover:
                for i in bits(cover):
                    hitting[i].append(len(covers))
                covers.append(cover)
                pairs.append(t if k == 2 else None)
                targets.append(mask(t))
    ordered = sorted(((size(v), 1 << i, v) for i, v in enumerate(covers)),
                     reverse=True)

    def capacity(left, remaining, excluded):
        demand = size(left)
        best, total = [0]*remaining, 0
        for maximum, bit, cover in ordered:
            if maximum <= best[0]:
                break
            if excluded & bit:
                continue
            count = size(left & cover)
            if count > best[0]:
                total += count - best[0]
                if total >= demand:
                    return True
                best[0] = count
                best.sort()
        return False

    calls = 0

    def visit(left, remaining, adj, excluded, path):
        nonlocal calls
        calls += 1
        if not left:
            reason = discharge(case, rows, c, path, remaining, adj)
            if reason:
                stats[reason] += 1
            return reason is None
        if not remaining or (remaining > 1 and not capacity(left, remaining, excluded)):
            return False
        pivot = (left & -left).bit_length()-1
        for j in hitting[pivot]:
            if excluded >> j & 1:
                continue
            excluded |= 1 << j
            if remaining == 1 and left & ~covers[j]:
                continue
            after = adj
            if pairs[j]:
                a, b = pairs[j]
                x, y = adj[a], adj[b]
                if forbidden[b] and x & forbidden[b] == forbidden[b]:
                    continue
                if forbidden[a] and y & forbidden[a] == forbidden[a]:
                    continue
                if any(adj[z] & y for z in bits(x)):
                    continue  # length-three path would become a four-cycle
                after = adj[:]
                after[a], after[b] = x | (1 << b), y | (1 << a)
            if visit(left & ~covers[j], remaining-1, after, excluded,
                     path+(targets[j],)):
                return True
        return False

    result = visit(full, budget, [0]*start, 0, ())
    stats["nodes"] += calls
    return result


def verify():
    # Both a triple cover and a truncated rectangle with a legal star
    # should pass. An extra unconstrained slot must not be lost.
    require(survives(((3, 3),)*3, 27, 0, Counter()), "positive triple control")
    require(survives(((1, 3), (2, 3), (3, 3)), 2, 3, Counter()), "positive star control")
    require(survives(((1, 3),)+((3, 3),)*4, 7, 2, Counter()),
            "positive spare-capacity control")
    for sizes, bound in (("3333", 1), ("3344", 2), ("3455", 3), ("4444", 4),
                         ("5555", 5), ("33333", 3), ("44444", 4), ("55555", 5),
                         ("333333", 3), ("444444", 4), ("555555", 5)):
        original = tuple(map(int, sizes))
        m, c = len(original), bound-1
        n = 44//m
        stats = Counter()
        for case in exceptional_cases(original, c):
            stats["cases"] += 1
            if volume(case, n-c):
                stats["volume"] += 1
                continue
            require(not survives(case, n-c, c, stats), f"surviving case {case}")
        print(f"PASS {m}x{n} {sizes} K={bound}  {stats['cases']} deletion profiles,"
              f" {stats['volume']} by volume, {stats['nodes']} nodes,"
              f" {stats['concentrated']} concentrated, {stats['split']} split")


if __name__ == "__main__":
    verify()

