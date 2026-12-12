"""Integer replay for the obstruction to a blockable triple in every word."""

from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parent
V = tuple(range(4))
EDGES = [(i, j) for i in V for j in V if i != j]
# One 4-bit digit per directed edge. All products have total degree <= 14.
EDGE = {xy: 16**k for k, xy in enumerate(EDGES)}


def need(ok, why):
    if not ok:
        raise ValueError(why)


@lru_cache(None)
def parse(s):
    need(
        type(s) is str and len(s) % 2 == 0 and all(c in "0123" for c in s), "edge code"
    )
    return tuple((int(i), int(j)) for i, j in zip(s[::2], s[1::2]))


def packed(edges):
    return sum(EDGE[e] for e in edges)


def rev(edges):
    return tuple((j, i) for i, j in edges)


def actions(n):
    for short in permutations(range(n)):
        perm = short + V[n:]
        yield {(i, j): EDGE[perm[i], perm[j]] for i, j in EDGES}
        yield {(i, j): EDGE[perm[j], perm[i]] for i, j in EDGES}


ORBIT = list(actions(3))
ALL = list(actions(4))


@lru_cache(None)
def canonical(m):
    e = []
    for xy in EDGES:
        e.extend([xy] * (m % 16))
        m //= 16
    need(not m and len(e) <= 14 and flux(e) == (0, 0, 0, 0), "unbalanced monomial")
    return min(sum(g[a] for a in e) for g in ORBIT), len(e)


def flux(edges):
    row = [0] * 4
    for i, j in edges:
        row[i] += 1
        row[j] -= 1
    return tuple(row)


def product(a, b):
    p = Counter()
    for x, r in a.items():
        for y, s in b.items():
            p[x + y] += r * s
    return p


def determinant():
    p = Counter()
    for s in permutations(V):
        parity = sum(s[j] > s[i] for i in V for j in range(i))
        scale = (-1) ** parity
        u = 0
        for i in V:
            if s[i] == i:
                scale *= 3
            else:
                u += EDGE[i, s[i]]
        p[u] += scale
    return p


def multipliers():
    # h_ij = 3 <p_i,p_j>.  C=9(1-a-b-c), D=729((1-a-b-c)^2-4abc).
    edges = [EDGE[i, j] + EDGE[j, i] for i, j in ((0, 1), (1, 2), (2, 0))]
    c = {0: 9, **{x: -1 for x in edges}}
    d = {k: 9 * a for k, a in product(c, c).items()}
    d[sum(edges)] = -4
    return {"A": ({0: 1}, 6), "C": (c, 5), "D": (d, 3)}


def read_int(n):
    need(type(n) is int, "integer expected")
    return n


def square_list(rows, degree):
    p = Counter()
    for row in rows:
        u, v = Counter(), Counter()
        label = None
        for code, a in row:
            e = parse(code)
            need(
                len(e) <= degree and (label is None or label == flux(e)),
                "invalid square",
            )
            label = flux(e)
            u[packed(e)] += read_int(a)
            v[packed(rev(e))] += a
        p.update(product(u, v))
    return p


def compute(data, verbose=True):
    polys = multipliers()
    raw = Counter()
    sizes = Counter()
    for tag, rows in data["squares"]:
        mult, d = polys[tag]
        raw.update(product(mult, square_list(rows, d)))
        sizes[tag] += len(rows)
    det = determinant()
    for code, z in data["determinants"]:
        e = parse(code)
        need(len(e) <= 8 and not any(flux(e)), "determinant multiplier")
        raw.subtract(product(det, {packed(e): read_int(z)}))
    dev = 0
    for code, i, a in data["contractions"]:
        e = list(parse(code))
        read_int(i)
        read_int(a)
        need(len(e) <= 12 and i in V and not any(flux(e)), "invalid contraction")
        incoming = [s for s, t in e if t == i]
        outgoing = [t for s, t in e if s == i]
        need(len(incoming) == len(outgoing) == 1, "invalid degree")
        # Contract j -> i -> k at the mean I/3. A loop produces h_jj = 3.
        j, k = incoming[0], outgoing[0]
        rest = e.copy()
        rest.remove((j, i))
        rest.remove((i, k))
        dev += 48 * abs(a) * 3 ** (len(e) - 1)
        for g in ALL:
            raw[sum(g[x] for x in e)] -= a
            m = sum(g[x] for x in rest)
            if j == k:
                raw[m] += 3 * a
            else:
                raw[m + g[j, k]] += a
    reduced = Counter()
    for m, v in raw.items():
        reduced[canonical(m)[0]] += v
    den = read_int(data["den"]) ** 2
    constant = reduced[0]
    tail = sum(abs(a) * 3 ** canonical(m)[1] for m, a in reduced.items() if m)
    if verbose:
        print(
            "Squares",
            dict(sizes),
            "contractions",
            len(data["contractions"]),
            "determinants",
            len(data["determinants"]),
        )
        print(
            "Scale",
            den,
            "constant",
            constant,
            "remainder <=",
            tail,
            "deviation coefficient",
            dev,
        )
    return den, constant, tail, dev


def main():
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT / "certificate.json.gz"
    with gzip.open(path, "rt") as src:
        data = json.load(src)
    den, constant, tail, dev = compute(data)
    need(den > 0 and 10**6 * (constant + tail) + dev < 0, "nonnegative upper bound")
    print("PASS")


if __name__ == "__main__":
    main()
