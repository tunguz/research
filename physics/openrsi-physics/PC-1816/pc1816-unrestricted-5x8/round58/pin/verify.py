"""Integer replay for a prescribed first ray and three free qutrit inputs."""

from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from fractions import Fraction
import gzip
import json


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


def actions(n, order=V):
    for short in permutations(range(n)):
        perm = tuple(order[i] for i in short + V[n:])
        yield {(i, j): EDGE[perm[i], perm[j]] for i, j in EDGES}
        yield {(i, j): EDGE[perm[j], perm[i]] for i, j in EDGES}


ORBIT = list(actions(3))
PAIR = list(actions(2))
SWAP = (0, 1, 3, 2)
BOTH = [ORBIT, PAIR]
CONTRACT = [ORBIT, list(actions(3, SWAP))]


@lru_cache(None)
def canonical(m, b):
    e = []
    for xy in EDGES:
        e.extend([xy] * (m % 16))
        m //= 16
    need(not m and len(e) <= 14 and flux(e) == (0, 0, 0, 0), "unbalanced monomial")
    return min(sum(g[a] for a in e) for g in BOTH[b]), len(e)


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
    return {"A": ({0: 1}, 7), "C": (c, 6), "D": (d, 4)}


def read_int(n):
    need(type(n) is int, "integer expected")
    return n


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def squares(columns, degree):
    raw = Counter()
    label = None
    rank = None
    terms = []
    for code, coeff in columns:
        e = parse(code)
        need(len(e) <= degree and (label is None or flux(e) == label), "flux or degree")
        label = flux(e)
        need(rank is None or len(coeff) == rank, "inconsistent rank")
        rank = len(coeff)
        need(rank > 0, "empty column")
        terms.append((packed(e), packed(rev(e)), list(map(read_int, coeff))))
    for t, (a, b, w) in enumerate(terms):
        for c, d, z in terms[:t]:
            v = dot(w, z)
            raw[a + d] += v
            raw[c + b] += v
        raw[a + b] += dot(w, w)
    return raw, rank


def check_branch(b):
    need(read_int(b) in (0, 1), "unknown branch")


# The two bounds can be used simultaneously.
MEAN = Fraction(1, 8_000_000)
DIST = Fraction(1, 50_000_000)


def verify(data, verbose=True):
    polys = multipliers()
    raw = [Counter(), Counter()]
    sizes = Counter()
    norms = [0, 0]
    for b, tag, columns in data["squares"]:
        check_branch(b)
        mult, degree = polys[tag]
        items, rank = squares(columns, degree)
        sizes[b, tag] += rank
        raw[b].update(product(mult, items))
        if tag != "A" and b == 1:
            norms[b] += sum(
                abs(c) * 3 ** canonical(m, b)[1] for m, c in items.items()
            ) * (36 if tag == "C" else 8748)
    det = determinant()
    for b, code, z in data["determinants"]:
        check_branch(b)
        e = parse(code)
        need(len(e) <= 10 and not any(flux(e)), "determinant multiplier")
        raw[b].subtract(product(det, {packed(e): read_int(z)}))
    deviation = 0
    for i, code, a in data["contractions"]:
        e = list(parse(code))
        read_int(a)
        need(
            len(e) <= 14 and read_int(i) in (0, 1, 2) and not any(flux(e)),
            "invalid contraction",
        )
        incoming = [j for j, k in e if k == i]
        outgoing = [k for j, k in e if j == i]
        need(len(incoming) == len(outgoing) == 1, "invalid degree")
        j, k = incoming[0], outgoing[0]
        rest = e.copy()
        rest.remove((j, i))
        rest.remove((i, k))
        if j != k:
            rest.append((j, k))
        deviation += 12 * abs(a) * 3 ** (len(e) - 1)
        for b, group in enumerate(CONTRACT):
            for g in group:
                raw[b][sum(g[x] for x in e)] -= a
                raw[b][sum(g[x] for x in rest)] += a * (3 if j == k else 1)
    bounds = []
    den = read_int(data["den"]) ** 2
    need(den > 0, "scale")
    for b in (0, 1):
        reduced = Counter()
        for m, v in raw[b].items():
            reduced[canonical(m, b)[0]] += v
        constant = reduced[0]
        tail = sum(abs(c) * 3 ** canonical(m, b)[1] for m, c in reduced.items() if m)
        if verbose:
            print(
                b,
                [sizes[b, t] for t in "ACD"],
                "constant",
                constant / den,
                "tail",
                tail / den,
                "dev",
                deviation / den,
                "cost",
                norms[b] / den,
                flush=True,
            )
        need(constant + tail < 0, "not separated")
        bounds.append(-constant - tail)
    need(0 <= DIST <= Fraction(1, 9), "geometric tolerance")
    for b in (0, 1):
        need(deviation * MEAN + norms[b] * DIST < bounds[b], "perturbed inequality")
    print("Exact inequalities passed with mean tolerance", MEAN, "and distance", DIST)


if __name__ == "__main__":
    with gzip.open(ROOT / "certificate.json.gz") as f:
        data = json.load(f)
    verify(data)
