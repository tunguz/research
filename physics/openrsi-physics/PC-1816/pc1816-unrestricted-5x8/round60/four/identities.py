"""Expand the phase formulas over formal entries of a Hermitian unit-diagonal matrix."""

from verify import Poly, atom, det, EDGES, others, V, DET_H, factor, PERMS, R
from math import prod


def h(i, j):
    return atom(4 * i + j) if i != j else Poly(1)


def conjugate(f):
    return Poly(
        {tuple(sorted((t % 4) * 4 + t // 4 for t in m)): v for m, v in f.items()}
    )


def twice_real(f):
    return f + conjugate(f)


def loop(p):
    return prod(h(i, j) for i, j in zip(p, p[1:] + p[:1]))


def minor(i, j):
    return det([[h(a, b) for b in others(j)] for a in others(i)])


def full(f):
    # Twice the polynomial. Every term has at most one phase factor.
    y = [3 * h(i, j) * h(j, i) - 1 for i, j in EDGES]
    tags = [9 * twice_real(loop(others(i))) for i in V]
    for j in (1, 2, 3):
        k, l = [i for i in (1, 2, 3) if i != j]
        tags.append(27 * twice_real(loop([0, k, j, l])))
    ans = Poly(0)
    for m, c in f.items():
        term = Poly(c)
        assert sum(i >= 6 for i in m) <= 1
        for i in m:
            term *= y[i] if i < 6 else tags[i - 6]
        ans += term if any(i >= 6 for i in m) else term * 2
    return ans


def verify():
    assert full(DET_H) == 54 * det([[h(i, j) for j in V] for i in V])
    for i in V:
        assert full(R(i)) == 18 * minor(i, i)
    for p in PERMS:
        i, j, k, l = p
        paths = [
            h(i, j),
            h(i, k) * h(k, j),
            h(i, l) * h(l, j),
            h(i, k) * h(k, l) * h(l, j),
        ]
        for tag, n in [("P", 4), ("p", 3)]:
            F = factor(0, tag, PERMS.index(p))
            for a in range(n):
                for b in range(n):
                    assert full(F[a][b]) == 27 * twice_real(
                        conjugate(paths[a]) * paths[b]
                    )
        J = factor(0, "J", PERMS.index(p))
        d = [Poly(1), h(j, i)]
        for a, r in enumerate((i, j)):
            for b, s in enumerate((i, j)):
                m = conjugate(d[a]) * ((-1) ** (r + s)) * minor(s, r) * d[b]
                assert full(J[a][b]) == 27 * twice_real(m), (
                    p,
                    a,
                    b,
                    full(J[a][b]) - 27 * twice_real(m),
                )
    print("phase identities verified for all 24 orders")


if __name__ == "__main__":
    verify()
