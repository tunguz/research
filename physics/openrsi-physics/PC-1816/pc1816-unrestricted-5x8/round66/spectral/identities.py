"""Exact algebra used by the common-marginal overlap bounds."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

labels = range(4)
a, b, c, d, e, f = (((i, j),) for i, j in
                    ((0, 1), (0, 2), (1, 2), (2, 3), (0, 3), (1, 3)))


def gram_key(edges, groups):
    """Canonical graph, retaining which independent draws use the same list."""
    keys = []
    for perm in permutations(labels):
        # If a list has a second draw, the two indices can be exchanged.
        for swaps in product((0, 1), repeat=len(groups)):
            move = list(perm)
            for group, swap in zip(groups, swaps):
                move.append(perm[group] + 4)
                if swap:
                    move[group], move[-1] = move[-1], move[group]
            keys.append(tuple(sorted(tuple(sorted((move[i], move[j])))
                                     for i, j in edges)))
    return min(keys)


def factors(index, offset):
    if index < 5:
        return [(Q(1), a * index)]
    if index == 5:
        return [(Q(1, 2), ((i, 2 + offset),)) for i in (0, 1)]
    assert index == 6
    return [(Q(1), ((0, j), (1, j))) for j in (2, 3)]


def gram(i, j):
    # Start with K if present so the other term uses an unoccupied list.
    total = Counter()
    for u, left in factors(i, 0):
        for v, right in factors(j, int(i == 5)):
            groups = ()
            if i == 6 and j == 5:
                right = ((right[0][0], 5 - left[0][1]),)
            if i == j == 6 and left == right:
                groups = (left[0][1],)
                right = ((0, 4), (1, 4))
            total[gram_key(left + right, groups)] += u * v
    return total


def check_gram():
    def one(m, scale=1):
        return Counter({gram_key(m, ()): scale})

    for i in range(5):
        for j in range(i + 1):
            assert gram(i, j) == one(a * (i + j))
        assert gram(5, i) == one(a * i + b)
        assert gram(6, i) == one(a * i + b + c, 2)
    assert gram(5, 5) == one(b + e, Q(1, 2)) + one(a + d, Q(1, 2))
    assert gram(6, 5) == one(b + c + e, 2)
    repeated = gram_key(((0, 2), (1, 2), (1, 4), (4, 0)), (2,))
    assert gram(6, 6) == one(b + c + e + f, 2) + Counter({repeated: 2})

    # d0*d1*y01 uses two distinct new endpoints. The two remaining
    # subtractions in the diagonal estimate come from d0 squared.
    assert one(a + b + f) == one(a + c + d)
    assert one(b + e) == one(a + b)


def check_counts():
    edges = tuple(combinations(labels, 2))
    pairs = [(u, v) for u, v in combinations(edges, 2) if set(u).isdisjoint(v)]
    assert len(pairs) == 3
    incident = {tuple(sorted((u, v))) for u, v in combinations(edges, 2)
                if set(u) & set(v)}
    generated = Counter(tuple(sorted(pair))
                        for x, y in combinations(pairs, 2) for pair in product(x, y))
    assert generated == Counter(incident) and len(incident) == 12

    # (sum s_j)^2 - 3 sum_{i<j}s_i s_j = (1/2)sum_{i<j}(s_i-s_j)^2.
    lhs = Counter(tuple(sorted(x)) for x in product(range(3), repeat=2))
    rhs = Counter()
    for i, j in combinations(range(3), 2):
        lhs[i, j] -= 3
        rhs[i, i] += Q(1, 2)
        rhs[j, j] += Q(1, 2)
        rhs[i, j] -= 1
    assert lhs == rhs

    # Three diagonal terms and six cross terms in each expansion of N0.
    terms = Counter(i == j for i, j in product((1, 2, 3), repeat=2))
    assert terms == {True: 3, False: 6}
    assert 3 + 6 == 9


def tr_form(x, y):
    """Expand 3 tr(G U V), with U,V each sqrt(3) times a linear expression."""
    out = Counter()
    for (u, p), (v, q) in product(x, y):
        word = tuple(sorted(w for w in (u, v) if w != "I"))
        out[word] += 9 * p * q
    return out


def check_forms():
    # For the real trace the two orderings have equal real part.
    off = tr_form([("P1", 1), ("I", -Q(1, 3))],
                  [("P2", 1), ("I", -Q(1, 3))])
    assert off == {("P1", "P2"): 9, ("P1",): -3, ("P2",): -3, (): 1}
    # 3 tr(G Pi) = 1 + d_i.
    assert off[()] + (off["P1",] + off["P2",]) / 3 == -1

    # Each omitted V contributes the scalar d0.
    x = [("V", 1), ("I", -Q(1, 3))]
    diagonal = tr_form(x, x)
    assert diagonal == {("V", "V"): 9, ("V",): -6, (): 1}
    assert diagonal[()] + diagonal["V",] / 3 == -1
    assert diagonal["V",] / 3 == -2

    # Clear xy in x²/y + y²/x - x - y, then expand (x-y)^2 (x+y).
    poly = Counter()
    for i, j, k in product(range(2), repeat=3):
        poly[i + j + k] += (-1) ** (i + j)
    assert poly == {0: 1, 1: -1, 2: -1, 3: 1}


def check_triangle():
    # Real polynomial, degree at most four in each of four variables.
    # Five distinct values per variable suffice by interpolation.
    for x, y, u, v in product(range(-2, 3), repeat=4):
        edge = 3 * (x*x + y*y)
        tr = 3 * (x*u + y*v)
        cycle = 3 * (u*u + v*v)
        upper = edge * (cycle - 2*tr + edge)
        assert upper - (tr-edge)**2 == 9*(x*v - y*u)**2

    # A permutation sends the cycle in the analytic derivation to the cycle
    # in the 13-row expansion. Neither term carries a power of the fixed edge.
    assert gram_key(b+c+e+f, ()) == gram_key(a+c+d+e, ())

    # Check each coefficient in the mixed 13-row matrix. An occurrence of
    # the same free draw twice is prohibited except for the squared K term
    # already treated in check_gram. Atoms stand for m_i, h_i and y0i*y1i.
    features = [(t, k) for t, n in enumerate((5, 4, 3, 1)) for k in range(n)]
    def terms(t, label):
        if t == 0:
            return [()]
        if t < 3:
            return [((t, label),)]
        return [((3, u),) for u in (2, 3)]

    def average(x):
        assert len(x) == len(set(u for _, u in x))
        # Exchange labels 2,3, then sort the two terms.
        return min(tuple(sorted(x)), tuple(sorted((t, 5-u) for t, u in x)))

    checked = 0
    for i, (l, p) in enumerate(features):
        for r, q in features[i:]:
            assert p + q <= 8
            checked += 1
            if l == r and l >= 2:
                continue
            raw = Counter()
            for right in terms(r, 3):
                free = 3 if right and right[0][1] == 2 else 2
                for left in terms(l, free):
                    raw[average(left+right)] += 1
            if r == 3:
                expected = Counter({average(((3, 2),) + terms(l, 3)[0]): 2})
            else:
                expected = Counter({average(terms(l, 2)[0] + terms(r, 3)[0]): 1})
            assert raw == expected
    assert checked == 91
    assert 10**6 % 4 == 0 and 12 % 4 == 12 % 3 == 0


if __name__ == "__main__":
    check_gram()
    check_counts()
    check_forms()
    check_triangle()
    print("PASS both Gram expansions, the phase bound, pair counts and traces")
