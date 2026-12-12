"""One-input-pair support classification for 3 to 5 active slots per side."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial
from random import Random


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@lru_cache(None)
def perm_maps(n):
    return tuple(tuple(sum(1 << p[j] for j in range(n) if r >> j & 1)
                       for r in range(1 << n)) for p in permutations(range(n)))


def patterns(m, n):
    """Canonical row-sorted zero sets. Return also each labelled orbit size."""
    full = (1 << n) - 1
    for rows in combinations_with_replacement(range(full), m):
        # full would be an empty row. A nonzero meet is an empty column.
        meet = full
        for a in rows:
            meet &= a
        if meet or any((a & b) & ((a & b) - 1) for a, b in combinations(rows, 2)):
            continue
        # Sorting quotients by row order. All column permutations are explicit.
        orbit = {tuple(sorted(p[a] for a in rows)) for p in perm_maps(n)}
        if rows == min(orbit):
            weight = len(orbit) * factorial(m)
            for a in set(rows):
                weight //= factorial(rows.count(a))
            yield rows, weight


# Gaussian integers as pairs of ordinary integers, with bilinear products.
O, U, I = (0, 0), (1, 0), (0, 1)
X, Y, Z = (U, O, O), (O, U, O), (O, O, U)
XY, XZ, XI = (U, U, O), (U, O, U), (U, I, O)


def mul(x, y):
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def dot(x, y):
    return tuple(sum(v) for v in zip(*(mul(a, b) for a, b in zip(x, y))))


def cross(x, y):
    return tuple(sub(mul(x[i], y[j]), mul(x[j], y[i]))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def projector(x):
    v = [a*a+b*b for a, b in x]
    for (a, b), y in combinations(x, 2):
        v.extend(mul((a, -b), y))
    return v


def independent(M):
    pivots = {}
    for v in M:
        for k in range(len(v)):
            t = v[k]
            if t:
                if k not in pivots:
                    pivots[k] = v
                    break
                w = pivots[k]
                v = [w[k]*a - t*b for a, b in zip(v, w)]
        else:
            return False
    return True


def check(rows, n, A, B):
    """A consists of row coefficients, B of column coefficients."""
    require(len(A) == len(rows) and len(B) == n, "bad sizes")
    for rays in (A, B):
        for v in rays:
            require(len(v) == 3 and all(len(z) == 2 and
                    all(type(t) is int for t in z) for z in v), "bad ray")
        require(any(dot(cross(x, y), z) != O for x, y, z in combinations(rays, 3)),
                "no full rank")
        require(independent(map(projector, rays)), "dependent effects")
    for bits, x in zip(rows, A):
        require(bits == sum(1 << j for j, y in enumerate(B) if dot(x, y) == O),
                "incorrect support")


def left(m, columns):
    """Choose an arrangement realizing the collinearities required by B."""
    if m == 3:
        return X, Y, Z
    flats = [s for s in columns if len(s) >= 3]
    if not flats:
        return (X, Y, Z, (U, U, U), (U, (2, 1), (3, 4)))[:m]
    slots = set(range(m))
    if len(flats) == 1:
        s = flats[0]
        order = sorted(s) + sorted(slots - s)
        rays = (X, Y, XY, XI, Z) if len(s) == 4 else (X, Y, XY, Z, (U, I, U))
    else:
        s, t = flats
        order = sorted(s & t) + sorted(s - t) + sorted(t - s)
        rays = (X, Y, XY, Z, XZ)
    placement = dict(zip(order, rays))
    return tuple(placement[i] for i in range(m))


def witness(rows, n):
    """All acceptance decisions are delegated to check()."""
    columns = [{i for i, r in enumerate(rows) if r >> j & 1} for j in range(n)]
    A = left(len(rows), columns)
    rng = Random(45)
    for _ in range(32):
        B = []
        for s in columns:
            zero = [A[i] for i in sorted(s)]
            v = tuple((rng.randrange(-7, 8), rng.randrange(-7, 8)) for _ in range(3))
            if len(zero) >= 2:
                v = cross(*zero[:2])
            elif zero:
                v = cross(zero[0], v)
            B.append(v)
        try:
            check(rows, n, A, B)
        except ValueError:
            continue
        return A, B
    raise RuntimeError((rows, n))


COUNTS = {(3, 3): (15, 247), (4, 3): (30, 1633), (4, 4): (79, 17537),
          (5, 3): (52, 9571), (5, 4): (168, 161151), (5, 5): (447, 2280961)}


def main():
    for (m, n), expected in COUNTS.items():
        labelled = count = 0
        for rows, multiplicity in patterns(m, n):
            check(rows, n, *witness(rows, n))
            count += 1
            labelled += multiplicity
        require((count, labelled) == expected, "incorrect census")
        print(f"{m} x {n}   {count:3} orbits   {labelled:7} labelled supports")


if __name__ == "__main__":
    main()
