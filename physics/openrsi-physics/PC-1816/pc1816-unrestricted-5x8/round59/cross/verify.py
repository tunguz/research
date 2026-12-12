"""Check exact obstructions on the squared overlaps of each surviving cover."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json, sys


def require(test, message):
    if not test:
        raise ValueError(message)


def split(values, n):
    require(len(values) % n == 0, "incomplete tuple")
    return [tuple(values[i : i + n]) for i in range(0, len(values), n)]


def graph(pattern, base=None):
    if base is None:
        base = [(7 << (3 * (i // 3))) ^ (1 << i) for i in range(15)]

    def rays(mask):
        require(type(mask) is int and 0 < mask < (1 << 15), "invalid mask")
        return [i for i in range(15) if (mask >> i) & 1]

    sig = list(base)
    adj = [set(rays(m)) for m in base]
    for p in pattern:
        t = []
        for m in p:
            v = rays(m)
            if len(v) > 1 and m in sig:
                j = sig.index(m)
            else:
                j = len(sig)
                sig.append(m)
                adj.append(set(v))
                for i in v:
                    adj[i].add(j)
            t.append(j)
        require(len(set(t)) == 3, "triangle labels")
        for i, j in combinations(t, 2):
            adj[i].add(j)
            adj[j].add(i)
    return adj


def constraints(pattern, base=None):
    adj = graph(pattern, base)
    N = range(len(adj))

    def var(i, j):
        if i == j:
            return -1
        if j in adj[i]:
            return -2
        a, b = sorted((i, j))
        return b * (b - 1) // 2 + a

    results = set()

    def add(terms, rhs, sign=1):
        # sign * (sum of three entries - rhs) <= 0
        L = []
        for i, j in terms:
            x = var(i, j)
            if x == -1:
                rhs -= 1
            elif x >= 0:
                L.append(x)
        if L or sign * rhs < 0:
            results.add((tuple(sorted(L)), sign, sign * rhs))

    for i, j, k in combinations(N, 3):
        if j in adj[i] and k in adj[i] and k in adj[j]:
            for v in N:
                for s in (-1, 1):
                    add([(v, i), (v, j), (v, k)], 1, s)
    for i in N:
        for j in adj[i]:
            for a in adj[i] - {j}:
                for b in adj[j] - {i, a}:
                    add([(a, b), (b, i)], 1)
                    add([(a, b), (a, j), (b, i)], 1, -1)
    return sorted(results)


def reject(pattern, certificate, base=None):
    rows = constraints(pattern, base)
    rhs = 0
    lhs = Counter()
    for row, value in certificate:
        require(type(row) is int and 0 <= row < len(rows), "row index")
        require(type(value) is int and value > 0, "multiplier")
        terms, sign, bound = rows[row]
        rhs += value * bound
        for t in terms:
            lhs[t] += value * sign
    margin = sum(min(0, c) for c in lhs.values()) - rhs
    require(margin > 0, "inconclusive inequality")
    return margin


def load(path):
    lines = iter(Path(path).read_text().splitlines())
    patterns = Counter()
    receipt = None
    for line in lines:
        tag, *nums = line.split()
        v = list(map(int, nums))
        require(receipt is None, "data after search end")
        if tag == "w":
            p = tuple(sorted(split(v, 3)))
            require(0 < len(p) <= 8, "invalid length")
            patterns[p] += 1
        else:
            require(tag == "end" and len(v) == 4, "search log")
            receipt = v
    require(
        receipt is not None and receipt[-1] == sum(patterns.values()),
        "incomplete results",
    )
    return patterns, receipt


def replay(path):
    patterns, receipt = load(path)
    file = Path(__file__).with_name("inequalities.json")
    data = json.loads(file.read_text())
    proofs = {}
    for key, cert in data:
        pattern = tuple(split(key, 3))
        require(pattern not in proofs, "duplicate certificate")
        proofs[pattern] = cert
    require(set(patterns) == set(proofs), "certificate list differs from search")
    gaps = [reject(p, proofs[p]) for p in patterns]
    print("Partition size, nodes below partition, terminal tests, covers:", *receipt)
    print(
        "Exact overlap contradictions:", len(gaps), "minimum integer margin", min(gaps)
    )


if __name__ == "__main__":
    replay(sys.argv[1])
