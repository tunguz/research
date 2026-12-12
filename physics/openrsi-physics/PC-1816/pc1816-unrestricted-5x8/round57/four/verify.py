"""Check the four-input certificates with integer polynomial arithmetic."""

import gzip, json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Please run the verifier without -O")
V = tuple(range(4))
EDGES = list(combinations(V, 2))
PERMS = list(permutations(V))
SWAP = (2, 3, 0, 1)
PAIR = [p for p in PERMS if set(p[:2]) == {0, 1}]


def others(i):
    return [j for j in V if j != i]


def edge(i, j):
    return EDGES.index(tuple(sorted((i, j))))


def cycle(i, j):
    k = edge(i, j)
    return 10 + min(k, 5 - k)


def image(p):
    return (
        [edge(p[i], p[j]) for i, j in EDGES]
        + [6 + i for i in p]
        + [cycle(p[0], p[j]) for j in (1, 2, 3)]
    )


MAP = {p: image(p) for p in PERMS}


def move(m, p):
    return tuple(sorted(MAP[p][i] for i in m))


def parse(s):
    assert type(s) == str and all(x in "012345" for x in s)
    return tuple(map(int, s))


class Poly(dict):
    def __init__(self, data):
        if type(data) is int:
            data = {(): data}
        super().__init__((m, c) for m, c in data.items() if c)

    def __add__(self, o):
        d = defaultdict(int, self)
        for m, c in Poly(o).items():
            d[m] += c
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        d = defaultdict(int)
        for n, b in Poly(o).items():
            for m, c in self.items():
                d[tuple(sorted(m + n))] += b * c
        return Poly(d)

    __rmul__ = __mul__


def atom(i):
    return Poly({(i,): 1})


def y(i, j):
    return atom(edge(i, j))


def X(i, j):
    return 1 + y(i, j)


def T(i):
    return atom(6 + i)


def W(i, j):
    return atom(cycle(i, j))


def C(i):
    return 3 - sum(X(a, b) for a, b in combinations(others(i), 2))


def R(i):
    return 3 * C(i) + 2 * T(i)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum(
        (-1) ** j * b * det([r[:j] + r[j + 1 :] for r in a[1:]])
        for j, b in enumerate(a[0])
    )


def A(i, j):
    return Poly(3) if i == j else 2 * y(i, j) - 1


def principal(nodes):
    return [[A(i, j) for j in nodes] for i in nodes]


@lru_cache(None)
def adj(i, j):
    return (-1) ** (i + j) * det([[A(a, b) for b in others(i)] for a in others(j)])


DET_H = (
    27
    - 9 * sum(X(i, j) for i, j in EDGES)
    + 3 * sum(X(0, i) * X(*[j for j in (1, 2, 3) if j != i]) for i in (1, 2, 3))
    + 6 * sum(T(i) for i in V)
    - 2 * sum(W(0, i) for i in (1, 2, 3))
)
MINUS_DET = -det(principal(V))


def factor(interval, b, tag, p):
    i, j, k, l = p
    e = X(i, j)
    high = bool(interval[0])
    if high:
        pin = X(0, 1) if b != 2 else X(2, 3)
        lower = 100 * pin - 3 * interval[0]
        upper = 3 * interval[1] - 100 * pin
        if tag[0] in ("+", "-"):
            f = lower if tag[0] == "+" else upper
            return [[f * u for u in row] for row in factor(interval, b, tag[1:], p)]
        if tag == "o":
            return [[lower]]
        if tag == "u":
            return [[lower * (3 - pin)]]
        bound = 100 * (3 - e)
        if tag == "U" and e != pin:
            return [[pin - e]]
    else:
        bound = 3 * interval[1] - 100 * e
    if tag == "A":
        return [[Poly(1)]]
    if tag == "X":
        return [[e]]
    if tag == "U":
        return [[bound]]
    if tag == "Y":
        return [[bound * e]]
    if tag == "S":
        return [[6 - sum(X(i, a) for a in others(i))]]
    if tag == "T":
        return [[R(i)]]
    if tag in ("p", "P"):
        a, c = X(i, k), X(l, j)
        path = [
            [9 * e, 3 * T(l), 3 * T(k), W(i, l)],
            [3 * T(l), 3 * a * X(k, j), W(i, j), a * T(i)],
            [3 * T(k), W(i, j), 3 * X(i, l) * c, c * T(j)],
            [W(i, l), a * T(i), c * T(j), a * X(k, l) * c],
        ]
        if tag == "p":
            return [r[:3] for r in path[:3]]
        return path
    if tag == "J":
        z = -9 * e + 3 * (T(k) + T(l)) + 3 * e * X(k, l) - W(i, k) - W(i, l)
        return [[3 * R(i), z], [z, e * R(j)]]
    if b == 0:
        if tag == "B":
            return principal(others(i))
        if tag == "M":
            return [[MINUS_DET]]
        if tag == "G":
            return [[adj(i, i)]]
        if tag == "N":
            return [[adj(i, j)]]
        if tag == "F":
            return [[sum(adj(i, a) for a in others(i)) - adj(i, i)]]
    else:
        if tag == "C":
            return [[C(3)]]
        if tag == "D":
            return [[3 * C(3) * C(3) - 4 * X(0, 1) * X(0, 2) * X(1, 2)]]
        if tag == "K":
            return [[3 * C(3) - 2 * T(3)]]
    raise ValueError((interval, b, tag, p))


def expand_forms(data, interval, add):
    count = 0
    for b, t, p, entries in data["forms"]:
        assert type(b) == int and tuple(p) in PERMS
        F = factor(interval, b, t, p)
        rank = len(entries[0][2])
        count += rank
        terms = []
        for i, m, u in entries:
            assert type(i) == int and 0 <= i < len(F)
            assert len(u) == rank and all(type(c) == int for c in u)
            terms.append((i, parse(m), u))
        # Each column of the rectangular array is one polynomial vector.
        for r, (i, m, u) in enumerate(terms):
            for s, (j, n, v) in enumerate(terms[: r + 1]):
                dot = sum(a * c for a, c in zip(u, v)) * (1 if r == s else 2)
                if dot:
                    for k, z in F[i][j].items():
                        add(b, k + m + n, z * dot)
    return count


def verify(interval, data, report=True):
    high = bool(interval[0])
    full = PAIR if high else PERMS
    groups = [full] + [[p for p in full if p[3] == 3]] * (1 + int(high))
    values = [defaultdict(int) for group in groups]

    @lru_cache(None)
    def key(b, m):
        return min(move(m, p) for p in groups[b])

    def add(b, m, c):
        assert type(b) == int and 0 <= b < len(groups) and type(c) == int
        values[b][key(b, tuple(sorted(m)))] += c

    def allwords(m, c):
        for p in full:
            q = move(m, p)
            add(0, q, c)
            add(1, q, c)
            if high:
                add(2, move(q, SWAP), c)

    rank = expand_forms(data, interval, add)
    margin = data["margin"]
    assert type(margin) == int and margin > 0
    allwords(() if high else (0, 0), margin)
    # Bound non-uniform marginal terms in units of g * ||3G-I||_op.
    cost = 0
    integrated = 3 if high else 0
    for label, text, a in data["eq"]:
        assert type(a) == int
        m = parse(text)
        kind, *ids = label
        if kind == "det":
            (b,) = ids
            for h, c in DET_H.items():
                add(b, m + h, -a * c)
            continue
        assert all(integrated not in EDGES[j] for j in m)
        assert all(type(i) == int and i in others(integrated) for i in ids)
        if kind == "y":
            (i,) = ids
            poly = y(integrated, i)
            scale = 1
        elif kind == "t":
            i, j = ids
            assert i != j
            poly = T(6 - integrated - i - j) - X(i, j)
            scale = 3
        elif kind == "w":
            (i,) = ids
            poly = W(integrated, i) - T(integrated)
            scale = 9
        else:
            raise ValueError(label)
        if not high and len(m) < 2:
            assert kind == "y" and a <= 0
            # The linear term is handled below. Incident and disjoint
            # edge products have nonnegative expectations.
            if not m:
                continue
        else:
            cost += abs(a) * scale * 2 ** (len(m) - (0 if high else 2))
        for h, c in poly.items():
            allwords(m + h, -a * c)
    if not high:
        linear = values[0][(0,)]
        assert linear <= 0
        for d in values:
            for m in d:
                d[m] *= 24
        allwords((0,), -linear)
        cost *= 24
        margin *= 24
    # Bound the residual in units of g/4, with an extra factor four
    # in order to use only integer arithmetic for the bulk bound.
    residual = 0
    for b, d in enumerate(values):
        for m, a in d.items():
            if not a:
                continue
            weight = 1
            for k in m:
                weight *= 2 if k < 6 else 9 if k < 10 else 27
            if high:
                factor0 = 1
            elif b:
                factor0 = 16
            else:
                assert sum(k < 6 for k in m) >= 2
                factor0 = 0
            residual += abs(a) * weight * (4 * factor0 if factor0 else 1)
    remaining = 16 * margin - residual
    if report:
        print(
            interval,
            rank,
            "squares",
            len(data["forms"]),
            "matrices",
            "residual ppm",
            residual * 10**6 // (16 * margin) + 1,
            "radius denominator",
            16 * cost // max(remaining, 1) + 1,
        )
    assert remaining > 0 and cost > 0
    return Q(remaining, 16 * cost)


RADIUS = Q(1, 8_000_000)
PARTS = [("y80", (0, 80)), ("w59080", (80, 90)), ("w59690", (90, 96))]


def near_parallel(start):
    """Check the last interval by the pair estimate in Round 51."""
    a, b = Q(27, 200), Q(15, 14)
    assert 0 < a < 1 < b < 2
    k = a * (b - 1) / (b - a)
    assert ((1 - k) / (1 + k)) ** 2 <= Q(start, 100)
    u = (1 - RADIUS) / (2 + RADIUS)
    assert (2 - a) ** 2 * u**2 + (2 - b) ** 2 / 2 > (a * u + b) ** 2
    assert 4 * (1 - a) * u > a * b
    print((start, 100), "pair estimate verified")


def main():
    end = 0
    for filename, interval in PARTS:
        assert interval[0] == end < interval[1]
        with gzip.open(Path(__file__).with_name(filename + ".json.gz")) as f:
            data = json.load(f)
        assert verify(interval, data) > RADIUS
        end = interval[1]
    near_parallel(end)
    print("All overlaps covered. Operator norm radius for 3G-I", RADIUS)


if __name__ == "__main__":
    main()
