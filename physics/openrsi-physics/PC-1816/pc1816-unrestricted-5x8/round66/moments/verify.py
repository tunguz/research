"""Exact polynomial comparison for four lists with a common marginal."""

import gzip
import importlib.util
import json
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Please enable assertions")

ROOT = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "purity65", ROOT / "../../round65/purity/verify.py"
)
base = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(base)
old_entry = base.global_entry
Poly, y, T, W = base.Poly, base.y, base.T, base.W
A, B, C, D, E, F = [y(*ij) for ij in ((0,1), (0,2), (1,2), (2,3), (0,3), (1,3))]
BASIS = [(0,i) for i in range(5)] + [(1,i) for i in range(4)] + [(2,i) for i in range(3)] + [(3,0)]


def entry(label, i, j, vmax):
    """Equation (1) or (2) of the four-list Gram bound, in expectation."""
    assert type(i) is int and type(j) is int and 0 <= min(i, j) <= max(i, j) < len(BASIS)
    assert type(label) is int and label in (0, 1)
    (r, p), (s, q) = sorted((BASIS[i], BASIS[j]))
    h, k = T(3)-A-1, T(2)-A-1
    scale = 10**6 if label == 0 else 12
    if (r, s) == (3, 3):
        cycle = A*C*D*E
        if label == 0:
            t = scale * vmax
            assert t.denominator == 1
            return 2 * (scale*cycle + t.numerator*A*A)
        three_L = A*A*T(0) - A*B - 2*A*C*D + 2*A*B*(T(0)-1-F-D)
        return 2 * (scale*cycle + (scale//3)*three_L)
    # Use list 2 for the first factor and list 3 for the second as needed.
    prod = {
        (0,0): Poly(scale),
        (0,1): (scale//2)*(B+C),
        (0,2): scale*h,
        (0,3): 2*scale*B*C,
        (1,1): (scale//4)*(B+C)*(E+F),
        (1,2): (scale//2)*(B+C)*k,
        (1,3): scale*B*C*(E+F),
        (2,2): scale*(1+A)*(W(0,1)-2*T(3)+1+A),
        (2,3): 2*scale*B*C*k,
    }
    return base.term((0,)*(p+q)) * prod[r, s]


PERMS, DET_H = base.PERMS, base.DET_H
factor, move, parse, expand = base.factor, base.move, base.parse, base.expand


def expand_certificate(data, vmax, homogeneous):
    def dispatch(kind, label, i, j, hi, low):
        if kind == "T5":
            assert label == 1 or vmax is not None
            return entry(label, i, j, vmax)
        return old_entry(kind, label, i, j, hi, low)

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
            labels, vectors, lambda a, b: dispatch(kind, typ, a, b, hi, low), pooled
        )
    for b, m, c in data["eq"]:
        assert type(c) == int
        for t, v in DET_H.items():
            add(b, parse(m) + t, -c * v)
    den = data["scale"]
    mu = data["bound"]
    assert type(den) == int and den > 0 and type(mu) == int
    if homogeneous:
        assert mu < 0
        pooled((0,), -mu)
        pooled((0, 0), -mu)
    else:
        pooled((0, 0), den**2)
        pooled((), -mu)
    for m, c in glob.items():
        if c:
            for p in PERMS:
                for b in range(2):
                    add(b, move(m, p), c)
    return Q(low, 10**6), Q(*hi), e, rank, den, mu


def weight(poly):
    total = 0
    for m, c in poly.items():
        w = abs(c)
        for i in m:
            w *= 2 if i < 6 else 9 if i < 10 else 27
        total += w
    return total


def compare(file, homogeneous, umax, vmax):
    with gzip.open(file) as f:
        data = json.load(f)
    low, high, (e0, e1), rank, den, mu = expand_certificate(data, vmax, homogeneous)
    assert low == 0 and umax <= high
    if homogeneous:
        # The symmetric residual for branch 0 is defined on all words.
        # Bound the branch 1 correction by its probability times a uniform norm.
        assert all(sum(i >= 6 for i in m) <= 1 for m, c in e0.items() if c)
        assert sum(c for m, c in e0.items() if all(i >= 6 for i in m)) == 0
        error = 32 * weight(e0) + 96 * (weight(e0) + weight(e1))
    else:
        error = max(weight(e0), weight(e1))
    return rank, Q(mu,den**2), Q(error,24*den**2)


def main():
    # Only the first five Round 65 comparisons are needed for the direct proof.
    umax = Q(3041, 10**6)
    count, center, error = compare(ROOT / "direct.json.gz", True, umax, None)
    assert count == 611 and error < Q(5, 10**11)
    assert center + error < -Q(66, 10**9)
    print(f"PASS direct: {count} squares, error coefficient < 5/10^11, margin > 66/10^9")

    # Reset to the earlier bounds to check the alternative derivation separately.
    vmax = Q(209388, 10**6)
    count, center, error = compare(ROOT / "bound.json.gz", False, umax, vmax)
    assert count == 1650 and 0 < center and error < Q(1, 10**6)
    assert center + error < Q(1645, 10**6)
    print(f"PASS {count} squares, normalized error < 1/1000000, v < 0.001645")

    new_cap = Q(75, 1000)
    assert center + error < new_cap
    count, center, error = compare(ROOT / "rigidity.json.gz", True, umax, new_cap)
    assert count == 184 and error < Q(6, 10**9)
    assert center + error < -Q(47, 10**6)
    print(f"PASS {count} squares, error coefficient < 6/10^9, margin > 47/10^6")
    print("PASS common marginal has u = v = 0")


if __name__ == "__main__":
    main()
