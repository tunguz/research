"""Finite parts of the two measurements incidence arguments."""

from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def four_points():
    pairs = list(combinations(range(4), 2))
    count = spanning = 0
    for n in (2, 3, 4):
        for left in combinations(pairs, n):
            right = tuple(p for p in pairs if p not in left)
            for a, b in product(range(4), repeat=2):
                extra = ((a,), (b,))
                m = left + extra[: 4 - n]
                h = right + extra[4 - n :]
                count += 1
                if any(all(i in v for v in g) for i in range(4) for g in (m, h)):
                    continue
                spanning += 1

                def shared(i, j, group):
                    return sum(i not in v and j not in v for v in group)

                assert any(
                    {shared(i, j, m), shared(i, j, h)} == {0, 1} for i, j in pairs
                )
    assert (count, spanning) == (800, 744)
    print("PASS 14-hit tables", count, "spanning", spanning, "survivors 0")


def lines(text):
    return tuple(sorted(sum(1 << int(i) for i in t) for t in text.split()))


A = lines("012 034 135 245 236 146 056")
B = lines("012 034 135 245 236 146 057")
C = lines("012 034 135 245 236 147 067")
D = lines("012 034 135 236 456 147 257")
E = lines("012 034 135 236 456 147 257 067")


def eight_points():
    points = range(8)
    all_lines = [sum(1 << i for i in triple) for triple in combinations(points, 3)]

    def compatible(u, v):
        w = u & v
        return (w & (w - 1)) == 0

    def visit(selected, available):
        if len(selected) >= 7:
            yield tuple(sorted(selected))
        for k, v in enumerate(available):
            yield from visit(
                selected + [v], [w for w in available[k + 1 :] if compatible(v, w)]
            )

    # Two intersecting lines can be relabeled 012 and 034.
    start = list(lines("012 034"))
    cases = set(
        visit(start, [w for w in all_lines if all(compatible(x, w) for x in start)])
    )
    counts = []
    for diagram in (A, B, C, D, E):
        assert diagram in cases
        idx = [[i for i in points if mask >> i & 1] for mask in diagram]
        before = len(cases)
        for perm in permutations(1 << i for i in points):
            image = tuple(sorted(perm[i] | perm[j] | perm[k] for i, j, k in idx))
            cases.discard(image)
        counts.append(before - len(cases))
    assert not cases
    print("PASS seven and eight triples, normalized case counts", counts)


def det(a, b, c):
    x, y, z = a
    p, q, r = b
    u, v, w = c
    return x * (q * w - r * v) - y * (p * w - r * u) + z * (p * v - q * u)


def coordinates():
    # Determinants are multi-affine in t,r,s. Check identities on a grid.
    for t, r, s in product((0, 1), repeat=3):
        p = [
            (1, 0, 0),
            (0, 1, 0),
            (1, 1, 0),
            (0, 0, 1),
            (1, 0, 1),
            (0, 1, t),
            (1, 1, r),
            (1, s, 1),
        ]

        def col(i, j, k):
            return det(p[i], p[j], p[k])

        assert all(
            col(*x) == 0
            for x in ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 3, 6), (1, 4, 7))
        )
        assert col(2, 4, 5) == -1 - t
        assert col(1, 4, 6) == 1 - r
        assert col(0, 5, 6) == r - t
        assert col(0, 6, 7) == 1 - r * s
        assert col(4, 5, 6) == r - t - 1
        assert col(2, 5, 7) == 1 + t - s * t
        assert det(p[0], p[5], (1, s, s * t)) == 0
    # For the imaginary skew parts, use coordinates (12,02,01).
    assert det((1, 0, 0), (1, 1, 0), (-1, 0, 1)) != 0
    assert 4 * 1 * 1 > 1**2
    print("PASS projective determinants and independent imaginary parts")


def signs():
    # One real parameter per diagram. Scale each kernel vector by t to
    # clear the only variable denominator. The last two coordinates then
    # make independence immediate.
    from fractions import Fraction as Q

    def normal(case, a):
        if case == B:
            t, U, V = -1, (1, 1, 1), (1, a, -a)
        if case == C:
            t, U, V = -1, (1, 1, a), (a, 1, a)
        if case == D:
            t, U, V = a, (1, 1, a + 1), (a, a + 1, a)
        P = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, t), U, V]

        def coeff(x, y, z):
            return [
                t * x * (y + z - x),
                y * (t * x + z - t * y),
                -t * x * y,
                t * z * (x + t * y - z),
                -t * x * z,
                -y * z,
            ]

        left = coeff(*U) + [t, 0]
        right = coeff(*V) + [0, t]
        for w in (left, right):
            assert all(
                sum(w[i] * p[j] * p[k] for i, p in enumerate(P)) == 0
                for j in range(3)
                for k in range(3)
            )
        return left, right, P

    E = list(combinations(range(8), 2))
    T = list(combinations(range(8), 3))

    def minors(case, a):
        l, r, P = normal(case, a)
        return [l[i] * r[j] - l[j] * r[i] for i, j in E] + [
            det(P[i], P[j], P[k]) for i, j, k in T
        ]

    # Each tested polynomial has degree at most eight. Match exactly, up
    # to a scalar, against products with known real roots on nine nodes.
    grid = range(2, 11)

    def scale(values):
        x = next((u for u in values if u), 1)
        return tuple(Q(v, x) for v in values)

    factored = {(Q(0),) * 9}
    for p, q, r, s in product(range(9), repeat=4):
        if p + q + r + 2 * s <= 8:
            factored.add(
                scale(
                    [
                        a**p * (a - 1) ** q * (a + 1) ** r * (a * a + a + 1) ** s
                        for a in grid
                    ]
                )
            )
    for case in (B, C, D):
        assert all(scale(m) in factored for m in zip(*(minors(case, a) for a in grid)))
        seen = set()
        for a in map(Q, (-2, -1, "-1/2", "1/2", 1, 2)):
            l, r, P = normal(case, a)
            if any(all(not det(P[i], P[j], p) for p in P) for i, j in E):
                continue
            vanishing = [
                sum(1 << j for j in e) for e in T if not det(*(P[i] for i in e))
            ]
            walls = sorted(set(Q(-x, y) for x, y in zip(l, r) if y))
            ratios = [walls[0] - 1, walls[-1] + 1] + [
                (x + y) / 2 for x, y in zip(walls, walls[1:])
            ]
            for z in ratios:
                c = [x + z * y for x, y in zip(l, r)]
                if not all(c):
                    continue
                g = sum(1 << j for j, v in enumerate(c) if v * c[0] > 0)
                if sum(v * c[0] > 0 for v in c) != 4:
                    continue
                mono = [m for m in vanishing if not (m & g) or not (m & ~g)]
                assert len(mono) == 1 and mono[0] in case
                seen.add(g)
        print("PASS positive sign splits", len(seen))


if __name__ == "__main__":
    four_points()
    eight_points()
    coordinates()

    signs()
