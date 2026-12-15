"""Integer purity check for four inputs. Extends the Round 62 moment checker."""

import gzip, json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt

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
    if tag == "2":
        assert index <= 7
        return [
            [
                27
                - 3
                * sum(X(0, a) * X(*[u for u in (1, 2, 3) if u != a]) for a in (1, 2, 3))
                - sum((1 - 2 * ((index >> (s - 1)) & 1)) * W(0, s) for s in (1, 2, 3))
            ]
        ]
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
    raise ValueError((b, tag, index))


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


def global_entry(kind, label, a, b, hi, low):
    n, d = hi
    if kind == "clip":
        assert label == a == b == low == 0 and (10**6 * n) % d == 0
        u = y(0, 3)
        return (10**6 * n // d) * u - 10**6 * u * y(1, 2)
    if kind == "shift":
        assert type(a) == int and type(b) == int and min(a, b) >= 0
        i, j = label
        assert type(i) == int and type(j) == int and i in (0, 1) and j in (0, 1, 2)
        g = (Poly(1), X(1, 2), 300 - 100 * X(1, 2))[j]
        y0 = y(0, 3) * 1000000
        assert 1000000 * n % d == 0
        f = y0 - low if i == 0 else 1000000 * n // d - y0
        return term((edge(1, 2),) * (a + b)) * g * f
    if kind == "sk":
        assert a == b == 0 and label in (-1, 1)
        r = isqrt(n * 100000**2 // (2 * d))
        if 2 * r * r * d < n * 100000**2:
            r += 1
        v = y(0, 3)
        return r * v + 100000 * label * (T(3) - 1 - 3 * v)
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
    if kind == "N2":
        assert label == 0 and a in (0, 1, 2) and b in (0, 1, 2)
        s = 10**6
        r = isqrt(2 * n * s * s // d)
        if r * r * d < 2 * n * s * s:
            r += 1
        u = y(0, 3)
        second = u * y(1, 2)
        skew = T(3) - 1 - 3 * u
        q = y(0, 1) * y(0, 2)
        t = y(0, 1) * (T(1) - 1 - y(0, 2) - y(0, 3))
        f = (3 * s) * X(1, 2) * y(0, 1) * y(2, 3) + (s + r) * q - (4 * s) * second
        return [
            [f, 12 * s * q, 12 * s * (t - second)],
            [12 * s * q, 36 * s * u, 36 * s * skew],
            [12 * s * (t - second), 36 * s * skew, 18 * s * second],
        ][a][b]
    if kind == "D2":
        assert label == 0
        u = y(0, 3)
        second = u * y(1, 2)
        skew = T(3) - 1 - 3 * u
        if b == "*":
            a, b = b, a
        if a == "*":
            if b == "*":
                return 9 * second
            text, power, bias = b
            if bias:
                assert not text and not power and bias in (1, 2)
                return 6 * second
            if "0" in text:
                assert not power and text in ("0", "01", "02", "10", "20")
                return 6 * skew + (9 * second if len(text) == 2 else Poly(0))
            assert set(text) <= set("12")
            x = path(text)
            g = trace((0, 3) + x) - trace((0,) + x) - trace((3,) + x) + trace(x)
            return 2 * term(disjoint(power, (1, 2))) * g
        assert all(set(row[0]) <= set("012") for row in (a, b))
        for row in (a, b):
            disjoint(row[1], (1, 2))
        return 2 * global_entry("BR", 0, a, b, hi, low)
    if kind == "BR":
        # Squared norm of matrix words involving a common D. If both
        # terms use D then 0 and 3 are free for independent substitutions.
        assert type(label) == int and label in range(4)
        q = X(1, 2)
        f = (Poly(1), q, 3 - q, q * (3 - q))[label]

        def decode(row, slot):
            assert len(row) in (2, 3)
            text, power = row[:2]
            bias = row[2] if len(row) == 3 else 0
            assert type(bias) == int and bias in (0, 1, 2)
            if bias:
                assert set(text) <= set("12")
                return [(path(text), 1)], term(disjoint(power, (1, 2))) * y(slot, bias), True
            if "0" in text:
                return replace(text, slot), term(disjoint(power, (1, 2))), True
            return [(path(text), 1)], term(disjoint(power, (1, 2, 3))), False

        left, x, used = decode(a, 0)
        right, z, _ = decode(b, 3 if used else 0)
        return f * x * z * sum(
            i * j * trace(s[::-1] + t) for s, i in left for t, j in right
        )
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
    if kind == "triple":
        (v, m), (w, h) = a, b
        assert label == 0
        if v == w == "*":
            f = Poly(3 * n)
        elif v == "*":
            f = d * (trace((0,) + path(w)) - trace(path(w)))
        elif w == "*":
            f = d * (trace(path(v)[::-1] + (0,)) - trace(path(v)[::-1]))
        else:
            f = d * trace(path(v)[::-1] + path(w))
        return f * term(disjoint(m, (1, 2, 3)) + disjoint(h, (1, 2, 3)))
    if kind == "FR":
        assert label in ([1, 1], [2, 0])
        if label[1]:
            assert 2 * n <= d
        pin, style = label
        count = 4 - pin
        (j, t, l), (k, v, h) = a, b
        assert j in (0, 1) and k in (0, 1)
        assert all(int(x) < pin and x in "01" for x in t + v)
        t = tuple(map(int, t))
        v = tuple(map(int, v))
        l = disjoint(l, range(pin + j))
        h = disjoint(h, range(pin + k))

        def inner(u, w):
            if style:
                return 2 * trace(u[::-1] + w) - trace(u[::-1] + (3,) + w)
            return 10**6 * trace(u[::-1] + w)

        if j * k == 0:
            return (
                term(l + h) * inner((pin,) * j + t, (pin,) * k + v) * (count ** (j + k))
            )
        newh = move(h, (0, 2, 1, 3) if pin == 1 else (0, 1, 3, 2))
        ans = term(l + newh) * inner((pin,) + t, (pin + 1,) + v) * count * (count - 1)
        r = isqrt(2 * n * 10**12 // d)
        if r * r * d < 2 * n * 10**12:
            r += 1
        scale = 1 if style else 10**6 + r
        return ans + scale * count * term(l + h) * trace(t[::-1] + (pin,) + v)
    assert a in (0, 1) and b in (0, 1)
    u = y(0, 3)
    second = u * y(1, 2)
    if kind == "sq":
        assert label == "1"
        return [Poly(1), u, second][a + b]
    if kind == "N":
        assert label == 1
        s = 10**6
        r = isqrt(2 * n * s * s // d)
        if r * r * d < 2 * n * s * s:
            r += 1
        q = y(0, 1) * y(3, 1)
        f = (3 * s) * X(1, 2) * y(0, 1) * y(2, 3) + (s + r) * q - (4 * s) * second
        return [f, (12 * s) * q, (36 * s) * u][a + b]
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


def verify(data, objective):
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
    low = data["lo"]
    assert type(low) == int and low >= 0
    hi = data["hi"]
    assert all(type(x) == int and x > 0 for x in hi)
    for b, tag, j, rows in data["forms"]:
        assert type(b) == int and b in (0, 1)
        f = factor(b, tag, j)
        labels = []
        vectors = []
        for i, m, w in rows:
            assert type(i) == int and 0 <= i < len(f)
            labels.append((i, parse(m)))
            vectors.append(w)

        # Expand the outer products before multiplying by their local factor.
        columns = len(vectors[0])
        rank += columns
        terms = defaultdict(int)
        for i, (row, m) in enumerate(labels):
            v = vectors[i]
            assert len(v) == columns and all(type(x) == int for x in v)
            for j in range(i + 1):
                col, n = labels[j]
                dot = sum(x * y for x, y in zip(v, vectors[j]))
                if dot:
                    terms[row, col, tuple(sorted(m + n))] += dot if i == j else 2 * dot
        for (r, c, m), k in terms.items():
            if k:
                for n, g in f[r][c].items():
                    add(b, m + n, k * g)
    for kind, typ, rows in data["global"]:
        labels, vectors = zip(*rows)
        rank += expand(
            labels, vectors, lambda a, b: global_entry(kind, typ, a, b, hi, low), pooled
        )
    for b, m, c in data["eq"]:
        assert type(c) == int
        for t, v in DET_H.items():
            add(b, parse(m) + t, -c * v)
    den = data["scale"]
    mu = data["bound"]
    assert type(den) == int and den > 0 and type(mu) == int
    pooled((0,) * objective, den**2)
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
    return Q(low, 10**6), Q(*hi), upper, rank, Q(max(bounds), 24 * den**2)


def check_spans(h, b):
    r, e = Q(2, 25), Q(1, 25)
    assert 0 < h < Q(1, 8) and 2 * h < r**2 and r < 1
    # Least possible squared trace norm if the last two eigenvalues sum to <= e.
    assert 0 < e < (8 - 4*h)/4
    assert (8 - 4*h - e)**2/6 + e**2/2 > 12*b + 8 + 4*h - 16*h**2
    assert e > 12*(1+h)*((1+r)/(1-r))**2/420
    assert e/(2*(1+r)) >= Q(1, 54)
    print("PASS physical span >= 8, mean squared distance > 1/420")
    print("PASS normalized 4x4 joint table has seventh singular value > 1/54")


def main():
    base = Path(__file__).resolve().parent
    h = Q(141, 8000)  # Round 60
    total = 0
    for i, target in enumerate((9864, 7764, 5052, 3828, 3041, 209388), 1):
        objective = 1 if i < 6 else 2
        name = "step" + str(i) if objective == 1 else "variance"
        with gzip.open(base / (name + ".json.gz")) as f:
            data = json.load(f)
        low, high, upper, count, error = verify(data, objective)
        bound = Q(target, 10**6)
        assert low == 0 and h <= high
        assert 0 <= upper < bound and 0 <= error < Q(1, 10**5)
        total += count
        label = "u" if objective == 1 else "v"
        print(f"PASS {name}: {count} squares, {label} < {bound}", flush=True)
        if objective == 1:
            h = bound
            if i == 4:
                assert h < Q(39, 10000)  # filter.py
    assert total == 2136
    check_spans(h, bound)


if __name__ == "__main__":
    main()
