"""Propagate nonzero complex ratios on groups of four. Only exact arithmetic."""

from collections import Counter
from itertools import combinations
import argparse
import json
from pathlib import Path


class Conflict(Exception):
    """An equation would force a nonzero amplitude or coefficient to vanish."""


def difference(a, b):
    row = a.copy()
    for i, v in b.items():
        row[i] = row.get(i, 0) - v
        if row[i] == 0:
            del row[i]
    return row


class Relations:
    """Triangular additive relations. The right side is zero or a half-turn."""

    def __init__(self):
        self.basis = {}

    def insert(self, row, sign):
        # No division of a congruence. Euclidean row operations are integral.
        while row:
            key = min(row)
            if row[key] < 0:
                row = {i: -v for i, v in row.items()}
            if key not in self.basis:
                self.basis[key] = row, sign
                return
            old, b = self.basis[key]
            if row[key] < old[key]:
                self.basis[key] = row, sign
                row, sign, old, b = old, b, row, sign
            q = row[key] // old[key]
            for i, v in old.items():
                row[i] = row.get(i, 0) - q * v
                if not row[i]:
                    del row[i]
            sign = (sign - q * b) % 2
        if sign:
            raise Conflict("inconsistent phase around a cycle")

    def reduce(self, row, sign=0):
        row = row.copy()
        out = []
        while row:
            i = min(row)
            if i in self.basis:
                old, b = self.basis[i]
                q = row[i] // old[i]
                for k, v in old.items():
                    row[k] = row.get(k, 0) - q * v
                    if not row[k]:
                        del row[k]
                sign = (sign - q * b) % 2
            if i in row:
                out.append((i, row.pop(i)))
        return tuple(out), sign


def groups(n):
    return [range(i, i + 4) for i in range(0, n, 4)]


def equations(rows, kernel=True, triples=True):
    # A term carries its phase exponent, log-modulus exponent and +/- sign.
    n, m = len(rows), len(rows[0])
    if (
        not n
        or not m
        or n % 4
        or m % 4
        or any(len(r) != m or set(r) - set("01?") for r in rows)
    ):
        raise ValueError("expected rectangular strings in complete groups of four")
    extra = n * m + n + m
    for flip, M in enumerate((rows, list(zip(*rows)))):

        def v(i, j):
            return m * j + i if flip else m * i + j

        def d(j):
            return n * m + (m if flip else 0) + j

        h, w = len(M), len(M[0])
        sets = groups(w)
        if kernel:
            # A measured triple hit forces the remaining slot to have trace one.
            # No two slots of a distinct four-ray frame can both have trace one.
            for g in sets:
                units = {
                    j for r in M for j in g if all(r[k] == "0" for k in g if k != j)
                }
                if len(units) > 1:
                    raise Conflict("two unit effects forced in one input")
                for i, r in enumerate(M):
                    active = [j for j in g if r[j] != "0" and j not in units]
                    if units and len(active) == 1 and r[active[0]] == "1":
                        raise Conflict("kernel incompatible with the support")
                    if len(active) == 2 and all(r[j] == "1" for j in active):
                        yield "kernel", [
                            ({v(i, j): 1}, {v(i, j): 1, d(j): 1}, 0) for j in active
                        ]
        # Compare the Gram sums on every two fully specified intersections.
        for i, k in combinations(range(h), 2):
            blocks = []
            for g in sets:
                terms = []
                for j in g:
                    x, y = M[i][j], M[k][j]
                    if "0" in (x, y):
                        continue
                    if "?" in (x, y):
                        break
                    terms.append(
                        ({v(i, j): 1, v(k, j): -1}, {v(i, j): 1, v(k, j): 1}, 0)
                    )
                else:
                    blocks.append(terms)
            for a, b in combinations(blocks, 2):
                yield "gram", a + [(p, q, 1) for p, q, _ in b]
        if triples:
            # Three rows hitting one column have a unique common relation
            # with three nonzero coefficients. Its ratios recur in every block.
            for j in range(w):
                hit = [i for i in range(h) if M[i][j] == "0"]
                for t in combinations(hit, 3):
                    c = {i: extra + k for k, i in enumerate(t)}
                    extra += 3
                    for l in range(w):
                        if any(M[i][l] == "?" for i in t):
                            continue
                        z = []
                        for i in t:
                            if M[i][l] == "1":
                                expr = {v(i, l): 1, c[i]: 1}
                                z.append((expr, expr, 0))
                        yield "triple", z


def analyze(rows, *, kernel=True, triples=True, closure=True):
    phase, mag = Relations(), Relations()
    stats = Counter()

    def bind(terms, kind):
        if not terms:
            return
        if len(terms) == 1:
            raise Conflict("single term left in " + kind)
        (p, a, x), (q, b, y) = terms
        stats[kind] += 1
        phase.insert(difference(p, q), (1 + x + y) % 2)
        mag.insert(difference(a, b), 0)

    try:
        pending = []
        for kind, w in equations(rows, kernel, triples):
            if len(w) <= 2:
                bind(w, kind)
            elif closure:
                pending.append((kind, w))
        while pending:
            again = []
            for kind, w in pending:
                terms = {}
                for p, a, x in w:
                    direction, sign = phase.reduce(p, x)
                    size, _ = mag.reduce(a)
                    key = (direction, size)
                    if key in terms and terms[key][0][0] != sign:
                        terms[key].pop()
                        stats["cancel"] += 1
                        if not terms[key]:
                            del terms[key]
                    else:
                        terms.setdefault(key, []).append((sign, (p, a, x)))
                left = [term for group in terms.values() for _, term in group]
                if len(left) <= 2:
                    bind(left, "reduced " + kind)
                elif len({(k[0], group[0][0]) for k, group in terms.items()}) == 1:
                    raise Conflict("strictly aligned sum in " + kind)
                else:
                    again.append((kind, left))
            if len(again) == len(pending):
                break
            pending = again
        return None, dict(stats)
    except Conflict as e:
        return str(e), dict(stats)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("input", type=Path)
    data = json.loads(args.parse_args().input.read_text())
    conflict, stats = analyze(data["rows"])
    print("excluded" if conflict else "undecided", conflict or "", stats)
