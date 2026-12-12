"""Verify the spectral certificate and the two scalar repetition tests."""

import gzip, json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertion checks")
V = tuple(range(4))
EDGES = list(combinations(V, 2))
PERMS = list(permutations(V))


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


def factor(b, tag, index):
    assert type(index) == int and 0 <= index < 24
    i, j, k, l = PERMS[index]
    e = X(i, j)
    bound = 100 * (3 - e)
    if tag == "3":
        return [[81 - 9 * sum(X(i, j) for i, j in EDGES) - sum(R(i) for i in V)]]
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


# Real trace of an ordered product of 3P_i. Use cyclic rotations,
# (3P_i)^2=3(3P_i) and (3P_i)(3P_j)(3P_i)=3X_ij(3P_i).
@lru_cache(None)
def trace(path):
    n = len(path)
    if n <= 1:
        return Poly(3)
    for j in range(n):
        v = path[j:] + path[:j]
        if v[0] == v[1]:
            return 3 * trace(v[1:])
    if n == 2:
        return 3 * X(*path)
    for j in range(n):
        v = path[j:] + path[:j]
        if v[0] == v[2]:
            return 3 * X(*v[:2]) * trace(v[2:])
    if n == 3:
        return 3 * T(6 - sum(path))
    assert n == 4 and len(set(path)) == 4
    return 3 * W(path[0], path[2])


def path(text):
    assert all(t in "123" for t in text)
    return tuple(map(int, text))


def disjoint(text, labels):
    m = parse(text)
    assert all(set(EDGES[i]) <= set(labels) for i in m)
    return m


def replace(text, z):
    assert all(i in "012" for i in text) and text.count("0") <= 1
    if "0" not in text:
        return [(path(text), 1)]
    return [
        (tuple(z if i == "0" else int(i) for i in text), 1),
        (path(text.replace("0", "")), -1),
    ]


def mult(typ):
    a = X(1, 2)
    return {"1": Poly(1), "X": a, "U": 100 * (3 - a), "Y": 100 * a * (3 - a)}[typ]


def term(m):
    return Poly({tuple(sorted(m)): 1})


def global_entry(kind, label, a, b):
    if kind == "A":
        assert label == "1"
        out = Poly(0)
        for j, m in a:
            for k, h in b:
                s = disjoint(m, (1, 2) if j == "*" else (1, 2, 3))
                t = disjoint(h, (1, 2) if k == "*" else (1, 2, 3))
                if j == k == "*":
                    f = 3 * y(0, 3)
                elif j == "*":
                    f = trace((0,) + path(k)) - trace(path(k))
                elif k == "*":
                    f = trace(path(j)[::-1] + (0,)) - trace(path(j)[::-1])
                else:
                    f = trace(path(j)[::-1] + path(k))
                out += f * term(s + t)
        return out
    if kind == "B":
        (i, m), (j, h) = a, b
        assert i in ("", "1", "2") and j in ("", "1", "2")
        f = term(disjoint(m, (1, 2)) + disjoint(h, (1, 2)))
        if i:
            f *= y(int(i), 0)
        if j:
            f *= y(int(j), 3)
        return f * mult(label)
    if kind == "pairs":
        (v, m), (w, h) = a, b
        assert type(label) == int and label in range(4)
        one = Poly(1)
        q = X(1, 2)
        f = (one, q, 300 - 100 * q, q * (300 - 100 * q))[label]
        g = term(disjoint(m, (1, 2)) + disjoint(h, (1, 2)))
        return (
            f
            * g
            * sum(
                i * j * trace(s[::-1] + t)
                for s, i in replace(v, 0)
                for t, j in replace(w, 3)
            )
        )
    raise ValueError(kind)


def expand(labels, vectors, entry, add):
    rank = len(vectors[0])
    for row in vectors:
        assert len(row) == rank and all(type(x) == int for x in row)
    for i, v in enumerate(vectors):
        for j in range(i + 1):
            dot = sum(x * y for x, y in zip(v, vectors[j])) * (1 if i == j else 2)
            if dot:
                for m, c in entry(labels[i], labels[j]).items():
                    add(m, c * dot)
    return rank


def verify(data):
    groups = [PERMS, [p for p in PERMS if p[3] == 3]]

    @lru_cache(None)
    def key(b, m):
        return min(move(m, p) for p in groups[b])

    e = [defaultdict(int), defaultdict(int)]
    glob = defaultdict(int)

    def add(b, m, c):
        assert type(b) == int and b in (0, 1) and type(c) == int
        e[b][key(b, tuple(sorted(m)))] += c

    def pooled(m, c):
        glob[tuple(sorted(m))] += c

    rank = 0
    for b, tag, j, rows in data["forms"]:
        assert type(b) == int and b in (0, 1)
        f = factor(b, tag, j)
        labels = []
        vectors = []
        for i, m, w in rows:
            assert type(i) == int and 0 <= i < len(f)
            labels.append((i, parse(m)))
            vectors.append(w)

        def local(a, c):
            return f[a[0]][c[0]] * term(a[1] + c[1])

        rank += expand(labels, vectors, local, lambda m, c: add(b, m, c))
    for kind, typ, rows in data["global"]:
        labels, vectors = zip(*rows)
        rank += expand(
            labels, vectors, lambda a, b: global_entry(kind, typ, a, b), pooled
        )
    for b, m, c in data["eq"]:
        assert type(c) == int
        for t, v in DET_H.items():
            add(b, parse(m) + t, -c * v)
    den = data["scale"]
    mu = data["bound"]
    assert type(den) == int and den > 0 and type(mu) == int
    pooled((0,), den**2)
    pooled((), -mu)
    for m, c in glob.items():
        if c:
            for p in PERMS:
                for b in range(2):
                    add(b, move(m, p), c)
    bounds = []
    for d0 in e:
        error = 0
        for m, c in d0.items():
            t = abs(c)
            for i in m:
                t *= 2 if i < 6 else 9 if i < 10 else 27
            error += t
        bounds.append(error)
    upper = Q(mu, den**2) + Q(max(bounds), 24 * den**2)

    assert upper < Q(489, 10000)
    print(
        rank,
        "squares, residual below",
        (max(bounds) * 10**9) // (24 * den**2) + 1,
        "parts per billion",
    )
    print("10000 times normalized purity excess is strictly below 489")
    return upper


def repetitions():
    m = atom(0)
    # At M >= 1/2, the simple overlap-sum bound already contradicts u < 1/20.
    assert 20 * (3 * m - 1) * (3 * m - 1) - (2 + 6 * m) == (2 * m - 1) * (90 * m - 18)
    assert 90 * Q(1, 2) - 18 > 0
    # Otherwise use the square-root bound.
    a = 3 - 4 * m
    assert 3 * (a * a + 1 + 2 * a * m) - (a + 1) * (a + 1) == (1 - m) * (14 - 8 * m)
    assert 20 * (1 - m) - (14 - 8 * m) == 6 * (1 - 2 * m)
    assert 14 - 8 * Q(1, 2) > 0
    assert Q(489, 10000) < Q(1, 20)
    print("Both ranges of the maximum overlap verified")


def main():
    with gzip.open(Path(__file__).with_name("purity.json.gz")) as f:
        verify(json.load(f))
    repetitions()


if __name__ == "__main__":
    main()
