"""Integer polynomial tests for the five-input balancing argument."""
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("enable assertions")


def trace(a):
    # Real part of the trace of the complex 3 by 3 matrix.
    return sum(a[i][i] for i in range(3))


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def form(a, b, c):
    return (trace(multiply(a, b))*trace(c) + trace(multiply(a, c))*trace(b)
            + trace(multiply(b, c))*trace(a) + 2*trace(multiply(multiply(a, b), c))
            - trace(a)*trace(b)*trace(c))


def matrix(x):
    a, b, c, d, e, f, g, h, i = x
    # Standard real block representation [R -J; J R] of R + iJ.
    r = [[a, d, f], [d, b, h], [f, h, c]]
    j = [[0, e, g], [-e, 0, i], [-g, -i, 0]]
    return ([row + [-v for v in jr] for row, jr in zip(r, j)]
            + [jr + row for row, jr in zip(r, j)])


def check():
    # Evaluate the quadratic identity in D by polarization on the nine
    # diagonal/real/imaginary basis elements. G occurs linearly.
    unit = [tuple(int(i == j) for i in range(9)) for j in range(9)]
    tests = unit + [tuple(x+y for x, y in zip(a, b)) for a, b in combinations(unit, 2)]
    for a in unit[:3]:
        g = matrix(a)
        for b in tests:
            d = matrix(b)
            rhs = 4*sum(a[i]*b[i]**2 for i in range(3))
            for i, j in combinations(range(3), 2):
                norm2 = d[i][j]**2 + d[i+3][j]**2
                rhs += 2*(sum(a)+a[i]+a[j])*norm2 - 2*a[3-i-j]*b[i]*b[j]
            assert form(d, d, g) == rhs
    # Cubic, checked on a four-point grid.
    for a in product(range(4), repeat=3):
        g = matrix(a+(0,)*6)
        diff = sum((x-y)**2 for x, y in combinations(a, 2))
        assert form(g, g, g) == 6*a[0]*a[1]*a[2]+2*sum(a)*diff
    print("PASS 135 quadratic and 64 cubic evaluations")



def negative_control():
    """Check a family that passes the necessary tests but has no four arcs."""
    n = 12
    labels = set(range(n))
    supports = [{i for i in labels if (x >> i) & 1}
                for x in (137, 275, 660, 1067, 2370)]
    assert all(3 <= len(s) <= 5 for s in supports)
    assert all(1 <= sum(i in s for s in supports) <= 3 for i in labels)
    for k in (2, 3, 4):
        for group in combinations(supports, k):
            assert len(set.union(*group)) >= 4+k
    for a, b in combinations(supports, 2):
        u = sorted(a | b)
        assert any(sum((i in t) != (j in t) for i, j in zip(u, u[1:]+u[:1])) >= 6
                   for k in range(len(a & b)+1)
                   for x in combinations(a & b, k) for t in [(a-b) | set(x)])
    for cuts in combinations(range(n), 4):
        arcs = [{t % n for t in range(a, b+1)}
                for a, b in zip(cuts, cuts[1:]+(n+cuts[0],))]
        assert any(not (arc & s) for s in supports for arc in arcs)
    print("PASS twelve-ray control survives all 495 partitions")


if __name__ == "__main__":
    check()
    negative_control()
