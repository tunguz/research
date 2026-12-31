"""Exact degree-16 exclusion for proper-rotation-equivariant spinor turns.

Requires python-flint. Use scalar straight/return weights and
B_uv = b I + x U + y V + w UV for U=-i sigma.u, V=-i sigma.v.
A match forces return weight zero at step two. In the normalized gauge
B_uv=(m+d)I+n(U+V)+(d-m)UV. Every trace depends on m,n²,d² only.
"""
from fractions import Fraction
from functools import cache

from flint import fmpz_mat, fmpz_mpoly_ctx, nmod_mat

# A rational coefficient of t^k in the cubic reduced pressure.
PRESSURE = {4: Fraction(3), 6: Fraction(22), 8: Fraction(375, 2),
            10: Fraction(1980), 12: Fraction(24044), 14: Fraction(319170),
            16: Fraction(18059031, 4)}
STOP = 16
WEIGHT = 26
RING = fmpz_mpoly_ctx.get(("a", "m", "n", "d"))
A, M, N, D = RING.gens()
ZERO, ONE = RING.constant(0), RING.constant(1)
RAYS = (1, -1, 2, -2, 3, -3)
UNIT = {u: tuple((1 if u > 0 else -1) * int(abs(u) == j) for j in (1, 2, 3))
        for u in RAYS}


def quaternion(x, y):
    """Multiply in the basis I, -i sigma_1, -i sigma_2, -i sigma_3."""
    w, u, v, s = x
    a, b, c, d = y
    return (w*a-u*b-v*c-s*d, w*b+u*a+v*d-s*c,
            w*c+v*a+s*b-u*d, w*d+s*a+u*c-v*b)


@cache
def turn(i, j):
    assert abs(i) != abs(j)
    x, y = UNIT[i], UNIT[j]
    cross = (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])
    return (M + D,) + tuple(N*(u+v) + (D-M)*w for u, v, w in zip(x, y, cross))


def transition(i, j, val):
    assert i != -j
    if i == j:
        return tuple(v*A for v in val)
    return quaternion(val, turn(i, j))


def rooted():
    """S_k = CT trace((DT)^k)/12. Keep the first step fixed at +1."""
    front = {(1, 0, 0, 1): (ONE, ZERO, ZERO, ZERO)}
    traces = {}
    for k in range(2, STOP+1):
        nxt = {}
        for (x, y, z, i), val in front.items():
            for j in RAYS:
                if j == -i:
                    continue
                u, v, w = UNIT[j]
                r, s, t = x+u, y+v, z+w
                if abs(r) + abs(s) + abs(t) > STOP-k:
                    continue
                key = (r, s, t, j)
                result = transition(i, j, val)
                old = nxt.get(key)
                if old is not None:
                    result = tuple(a+b for a, b in zip(old, result))
                nxt[key] = result
        front = nxt
        if k % 2 == 0:
            scalar = ZERO
            for i in RAYS:
                val = front.get((0, 0, 0, i))
                if i != -1 and val is not None:
                    scalar += transition(i, 1, val)[0]
            row = scalar.to_dict()
            assert all(sum(exp) == k and exp[2] % 2 == exp[3] % 2 == 0 for exp in row)
            traces[k] = {(a, m, n//2, d//2): int(c) for (a, m, n, d), c in row.items()}
    assert not traces.pop(2)
    assert traces[4] == {(0, 4, 0, 0): -16, (0, 2, 1, 0): 96, (0, 2, 0, 1): 96,
                         (0, 0, 2, 0): -16, (0, 0, 1, 1): -32, (0, 0, 0, 2): -16}
    return traces


def equations(traces):
    """Eliminate lambda using lambda*S_4=-1 and introduce H of weight two."""
    rows = {}
    for k in range(6, STOP+1, 2):
        z = k * PRESSURE[k] / 12
        row = {exp+(0,): c*z.denominator for exp, c in traces[k].items()}
        row.update({exp+(k//2-2,): -z.numerator*c for exp, c in traces[4].items()})
        rows[k] = row
    return rows


@cache
def monomials(degree, variables):
    """Exponent tuples in (a,m,n²,d²) and optionally H."""
    if variables == 4:
        return [(degree-2*(r+s)-j, j, r, s) for r in range(degree//2+1)
                for s in range(degree//2+1-r) for j in range(degree-2*(r+s)+1)]
    assert variables == 5
    return [m+(h,) for h in range(degree//2+1) for m in monomials(degree-2*h, 4)]


def matrix_rank(degree, rows, variables, prime=None):
    """One row per generator times monomial of the complementary weight."""
    cols = {m: i for i, m in enumerate(monomials(degree, variables))}
    data = [(v, row) for k, row in rows.items() for v in monomials(degree-k, variables)]
    shape = len(data), len(cols)
    if not data:
        return (*shape, 0)
    matrix = nmod_mat(*shape, prime) if prime else fmpz_mat(*shape)
    for i, (v, row) in enumerate(data):
        for m, c in row.items():
            assert len(m) == variables
            j = cols[tuple(a+b for a, b in zip(v, m))]
            matrix[i, j] = c % prime if prime else c
    return (*shape, matrix.rank())


def verify():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    traces = rooted()
    assert [len(row) for row in traces.values()] == [6, 16, 41, 77, 126, 190, 271]
    dims = []
    for degree in range(0, WEIGHT+1, 2):
        _, columns, rank = matrix_rank(degree, traces, 4)
        dims.append(columns-rank)
    print("Rational quotient dimensions at even weights", dims, flush=True)
    assert dims == [1, 5, 13, 24, 35, 42, 41] + [30]*7
    shape = matrix_rank(WEIGHT, equations(traces), 5, 101)
    print("Rows, columns, rank modulo 101", shape, flush=True)
    assert shape == (4823, 4200, 3829)
    assert sum(dims) == shape[1]-shape[2] == 371
    print("Equal dimensions establish H^11 S_4 in the homogeneous ideal")


if __name__ == "__main__":
    verify()
