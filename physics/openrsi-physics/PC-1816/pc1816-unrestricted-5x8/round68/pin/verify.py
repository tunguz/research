"""Rational checks for the two remaining inputs and the sharp example."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def first_bound():
    d = Q(29, 1000)
    s = 1+d
    t = Q(2, 5)
    # k(k-d)=H, with H in [0,1/4]. At the test d, 0 <= k < 1.
    assert 1-d > Q(1, 4)
    # On each k interval, use the lower endpoint for H, clipped to 0,
    # and the upper endpoint only on the RHS.
    N = 4096
    margins = []
    for j in range(N):
        lo, hi = Q(j, N), Q(j+1, N)
        H = max(Q(0), lo*(lo-d))
        C = s*s/2 + H
        gap = s*d + C*((2+4*t)*d+(1-2*t*t)*H) - hi*max(0, s-C)
        margins.append(gap)
    assert min(margins) > Q(7, 10000)
    assert s/(s+4) < Q(204614, 10**6)
    print(f"PASS {N} rational intervals, s < {s}, steered population < 0.204614")


def second_bound():
    d = Q(29, 1000)
    s, H, L = 1+d, 3*d/2, Q(49, 40)
    assert H == Q(87, 2000)
    assert (L-1)*(L-s) >= H
    c = Q(1, 2)/L - H/(1-H)
    b = Q(1, 2) + 1/L
    assert c > 0 and s*L/(4*c*b) < Q(2, 3)
    assert 4*Q(2, 3) < 5
    print("PASS second bound, s−1 ≤ 2H/3, physical population ≤ 1/5")


def sharp_example():
    # Put D=diag(1,sqrt(2),sqrt(2)). The free rays are D r, and
    # D times the unsteered frame operator I times D gives 5G.
    p, u, v = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    ix = range(3)

    def mixture(lst):
        return tuple(tuple(sum(q*r[i]*r[j] for q, r in lst) for j in ix) for i in ix)

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    I = mixture([(1, p), (1, u), (1, v)])
    left = [(Q(1, 2), (1, i, 0)) for i in [-1, 1]] + [(1, v)]
    right = [(Q(1, 2), (1, 0, j)) for j in [-1, 1]] + [(1, u)]
    assert mixture(left) == I == mixture(right)
    for (_, r), (_, s) in product(left, right):
        # If a selected ray is in the plane the coordinate basis blocks.
        if not dot(p, r) or not dot(p, s):
            assert all(any(not dot(a, b) for a in (p, r, s)) for b in (p, u, v))
            continue
        # Encode Bob vectors as sqrt(2) D^{-1} b. Their inner products
        # with D r vanish exactly when the integer dot product does.
        i, j = r[1], s[2]
        rows = [(0, i, j), (1, -i, j), (1, i, -j)]
        assert dot(p, rows[0]) == dot(r, rows[1]) == dot(s, rows[2]) == 0
        frame = mixture(list(zip([Q(1, 2), Q(1, 4), Q(1, 4)], rows)))
        assert frame == mixture([(Q(1, 2), p), (1, u), (1, v)])
    print("PASS sharp pinned example")


def projective_endpoint():
    t, h = Q(23, 32), Q(1, 4)
    assert (1-h*h)*(1-4*h*h)**2 > t*t  # cos(3 arcsin h)^2
    for normal, coherence in [(Q(1, 5), 0), (Q(1, 3), Q(2, 9))]:
        slope = t*(1-normal)-h
        A = slope**2 + 3*normal**2 + 4*coherence
        B = 2*h*slope - 2*normal
        C = h*h
        if normal == Q(1, 5):
            assert (A, B, C) == (Q(361, 1600), Q(-380, 1600), Q(100, 1600))
        else:
            assert A > 0 and B*B < 4*A*C
    print("PASS projective endpoint widths and both purity quadratics")


if __name__ == "__main__":
    first_bound()
    second_bound()
    sharp_example()
    projective_endpoint()
