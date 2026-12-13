"""Exact two-sided word and common-state checks. No solver is needed."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertion checks")


def groups(sizes):
    assert len(sizes) == 4 and min(sizes) >= 3
    return tuple(tuple(range(sum(sizes[:x]), sum(sizes[: x + 1]))) for x in range(4))


def words(G, H, hit):
    """Rows are sets of zero columns. Blockers use the full opposite lists."""

    def blocked(w):
        covered = set().union(*(hit[i] for i in w))
        return [g for g in H if covered.issuperset(g)]

    hard, private, free = [], [], []
    for w in product(*G):
        blockers = blocked(w)
        if not blockers:
            free.append(w)
            continue
        if all(not blocked(t) for t in combinations(w, 3)):
            hard.append(w)
        if any(
            all(
                any(
                    j in hit[i] and all(j not in hit[k] for k in w if k != i) for j in h
                )
                for i in w
            )
            for h in blockers
        ):
            private.append(w)
    assert set(hard) <= set(private)
    return hard, private, free


def max_on_triples(G, family):
    """Maximum number retained in a product of four three-element subsets."""

    def visit(groups, words):
        if not groups or not words:
            return len(words)
        x = groups[0]
        used = {w[x] for w in words}
        if len(used) <= 3:
            return visit(groups[1:], words)
        return max(
            visit(groups[1:], [w for w in words if w[x] in keep])
            for keep in combinations(sorted(used), 3)
        )

    return visit(sorted(range(4), key=lambda x: len(G[x])), family)


def arrows(H, hit):
    edges = set()
    for i, row in enumerate(hit):
        for h in H:
            good = set(h) - row
            assert good
            if len(good) == 1:
                edges.add((i, good.pop()))
    return edges


def gram_conflicts(H, prob):
    """A singleton intersection fixes the squared Gram entry, including its phase-free scale."""
    conflicts = []
    for i, k in combinations(range(len(prob)), 2):
        fixed = set()
        for h in H:
            terms = [prob[i][j] * prob[k][j] for j in h if prob[i][j] and prob[k][j]]
            if len(terms) <= 1:
                fixed.add(sum(terms))
        if len(fixed) > 1:
            conflicts.append((i, k, sorted(fixed)))
    return conflicts


def control():
    data = Path(__file__).with_name("example.txt").read_text().splitlines()
    P = [[F(int(x), 900) for x in line.split()] for line in data]
    G = groups((3, 3, 3, 4))
    assert len(P) == 13 and all(len(row) == 13 and min(row) >= 0 for row in P)
    # Physical trace candidates are independent of the state probabilities.
    trace = [F(1)] * 9 + [F(3, 4)] * 4
    edge_sets = []
    for side, table in zip(("Alice", "Bob"), (P, list(zip(*P)))):
        hit = [{j for j, v in enumerate(row) if v == 0} for row in table]
        assert all(len(r) >= 2 for r in hit)
        assert all(len(a & b) <= 1 for a, b in combinations(hit, 2))
        assert all(
            len(hit[i] | hit[k]) >= 3
            for g, h in combinations(G, 2)
            for i in g
            for k in h
        )
        edge_sets.append(arrows(G, hit))
        margins = []
        for i, row in enumerate(table):
            values = {sum(row[j] for j in h) for h in G}
            assert len(values) == 1
            p = values.pop()
            assert F(270, 1000) * trace[i] < p < F(396, 1000) * trace[i]
            margins.append(p)
        for g in G:
            assert sum(margins[i] for i in g) == 1
            assert sum(trace[i] for i in g) == 3
        hard, private, free = words(G, G, hit)
        assert not free and len(private) == 4 and len(hard) == 2
        assert max_on_triples(G, hard) == 2
        assert sum(prod(trace[i] for i in w) for w in hard) == F(3, 2)
        assert sum(prod(margins[i] for i in w) for w in hard) < F(86, 1000)
        conflicts = gram_conflicts(G, table)
        assert conflicts
        print(
            side,
            "blocked 108/108, private",
            len(private),
            "hard",
            len(hard),
            "fixed Gram contradictions for this probability table",
            len(conflicts),
        )
    ab, ba = edge_sets
    pairs = ab | {(j, i) for i, j in ba}
    assert len({i for i, j in pairs}) == len({j for i, j in pairs}) == len(pairs) == 8
    assert all(i < 9 for j, i in ba) and all(j < 9 for i, j in ab)
    # Cross-check the nontrivial maximization, without relying on the exclusion threshold.
    L = groups((4, 4, 4, 4))
    family = [w for w in product(*L) if sum(w) % 4 == 0]
    assert max_on_triples(L, family) == max(
        sum(all(i != j for i, j in zip(w, dropped)) for w in family)
        for dropped in product(*L)
    )
    print(
        "PASS matching, positive no-signalling table, and rejection of its entire support by the six-word bound"
    )


if __name__ == "__main__":
    control()
