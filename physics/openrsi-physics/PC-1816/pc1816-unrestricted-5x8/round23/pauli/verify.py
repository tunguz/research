"""Integer certificate for the Pauli companions and every fifth qutrit basis."""

from itertools import combinations_with_replacement, product
from pathlib import Path
import gzip
import json

PAIRS = list(combinations_with_replacement(range(3), 2))
COORDS = [(a, b, j) for a, b in PAIRS for j in range(3)]
WORDS = ((0, 1), (0, 6, 8), (2, 4, 6, 8))
LOAD = 10000
DENOMINATOR = 100000
ZERO = (0, 0)


def require(test, message):
    if not test:
        raise ValueError(message)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def conj(x):
    return (x[0], -x[1])


def times(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def hermitian(triangle, n):
    require(len(triangle) == n * (n + 1) // 2, 'matrix dimensions')
    h = [[ZERO for _ in range(n)] for _ in range(n)]
    for (i, j), raw in zip(combinations_with_replacement(range(n), 2), triangle):
        require(len(raw) == 2 and all(type(v) is int for v in raw), 'Gaussian integers')
        h[i][j] = tuple(raw)
        require(i != j or raw[1] == 0, 'real diagonal')
        h[j][i] = conj(h[i][j])
    return h


def positive(a, load):
    # Sylvester criterion by fraction-free elimination on realification.
    # At step i the pivot equals the (i+1)-st leading principal minor.
    n = len(a)
    require(all(a[i][j] == conj(a[j][i]) for i in range(n) for j in range(n)),
            'Hermitian tested matrix')
    b = [[a[i % n][j % n][0] if (i < n) == (j < n) else
          (1 if i >= n else -1) * a[i % n][j % n][1]
          for j in range(2 * n)] for i in range(2 * n)]
    for i in range(2 * n):
        b[i][i] -= load
    previous = 1
    for k in range(2 * n):
        pivot = b[k][k]
        require(pivot > 0, f'nonpositive leading minor {k+1}/{2*n}')
        for i in range(k + 1, 2 * n):
            for j in range(i, 2 * n):
                val = pivot * b[i][j] - b[i][k] * b[k][j]
                entry, rem = divmod(val, previous)
                require(rem == 0, 'nonexact Bareiss division')
                b[i][j] = b[j][i] = entry
        previous = pivot


def pair_perpendicular(label):
    # Rays 2,4 are v+w,v+iw, and 6,8 are u+w,u+iw.
    if label in (0, 1):
        return [{i: (1, 0)} for i in range(3) if i != label]
    anchor = 1 if label in (2, 4) else 0
    phase = (1, 0) if label in (2, 6) else (0, 1)
    return [{1-anchor: (1, 0)}, {anchor: (1, 0), 2: (-phase[0], -phase[1])}]


def geometry():
    unit, imag = (1, 0), (0, 1)
    roots = (unit, imag, (-1, 0), (0, -1))
    rays = [(unit, ZERO, ZERO), (ZERO, unit, ZERO)]
    for idx in (1, 0):
        for phase in (unit, (-1, 0), imag, (0, -1)):
            z = [ZERO, ZERO, phase]
            z[idx] = unit
            rays.append(tuple(z))

    def canonical(ray):
        first = next(a for a in ray if a != ZERO)
        return tuple(times(conj(first), a) for a in ray)

    bases = [(0, 2, 3), (0, 4, 5), (1, 6, 7), (1, 8, 9)]
    expected = {frozenset(canonical(rays[i]) for i in base) for base in bases}
    for r, s, swap, anti in product(roots, roots, (False, True), (False, True)):
        images = []
        for z in rays:
            x, y, w = map(conj, z) if anti else z
            x, y = times(r, x), times(s, y)
            images.append(canonical((y, x, w) if swap else (x, y, w)))
        require({frozenset(images[i] for i in base) for base in bases} == expected,
                'nominal symmetry group')

    for label in {r for word in WORDS for r in word}:
        cols = pair_perpendicular(label)
        for i, col in enumerate(cols):
            value = ZERO
            for j, a in col.items():
                value = add(value, times(conj(rays[label][j]), a))
            require(value == ZERO and 1 <= sum(x*x+y*y for x, y in col.values()) <= 2,
                    'fixed support and column norm')
            for other in cols[:i]:
                value = ZERO
                for j, a in col.items():
                    value = add(value, times(conj(a), other.get(j, ZERO)))
                require(value == ZERO, 'orthogonal support columns')


def fixed_columns(label):
    return [{3 * i + j: val for j, val in col.items()}
            for i in range(6) for col in pair_perpendicular(label)]


def kernel_columns():
    # Contract the first and last indices of E. Each nonzero column has
    # exactly one entry, +1, in one of three distinct row supports.
    rows = [dict() for _ in range(3)]
    for k, (a, b, j) in enumerate(COORDS):
        for l, m in sorted({(a, b), (b, a)}):
            if l == j:
                rows[m][k] = 1
    pivots = [min(row) for row in rows]
    require(len(set(pivots)) == 3, 'contraction rank')
    cols = []
    for k in range(18):
        if k in pivots:
            continue
        col = {k: (1, 0)}
        for row, p in zip(rows, pivots):
            if k in row:
                col[p] = (-1, 0)
        require(all(sum(col.get(i, ZERO)[0] * s for i, s in row.items()) == 0
                    for row in rows), 'contraction kernel')
        cols.append(col)
    return cols


def restrict(h, columns):
    def bilinear(left, right):
        v = ZERO
        for i, a in left.items():
            for j, b in right.items():
                v = add(v, times(conj(a), times(h[i][j], b)))
        return v
    return [[bilinear(left, right) for right in columns] for left in columns]


def averaged_difference(hs, m):
    def entry(i, j):
        a, b, l = COORDS[i]
        c, d, n = COORDS[j]
        lifted = sum(m[3*k+l][3*q+n][0] for p, k in {(a, b), (b, a)}
                     for r, q in {(c, d), (d, c)} if p == r)
        return lifted - sum(h[i][j][0] for h in hs)

    def character(abc):
        a, b, j = abc
        return tuple((int(j == k) - int(a == k) - int(b == k)) % 4 for k in (0, 1))

    swap = (1, 0, 2)
    perm = [COORDS.index((*sorted((swap[a], swap[b])), swap[j])) for a, b, j in COORDS]
    chars = list(map(character, COORDS))
    return [[((entry(i, j) + entry(perm[i], perm[j])) if chars[i] == chars[j] else 0, 0)
             for j in range(18)] for i in range(18)]


def main():
    geometry()
    with gzip.open(Path(__file__).with_name('certificate.json.gz'), 'rt') as f:
        data = json.load(f)
    hs = [hermitian(t, 18) for t in data['H']]
    m = hermitian(data['M'], 9)
    require(len(hs) == len(WORDS) and all(b == 0 for row in m for _, b in row),
            'word count and real moment witness')
    largest = 0
    count = 0
    for h, word in zip(hs, WORDS):
        norm_bound = max(sum(abs(a) + abs(b) for a, b in row) for row in h)
        largest = max(largest, norm_bound)
        for columns in [*(fixed_columns(label) for label in word), kernel_columns()]:
            positive(restrict(h, columns), LOAD)
            count += 1
    positive(hs[0], LOAD)  # the first word can be omitted altogether
    positive(averaged_difference(hs, m), 2 * LOAD)
    pops = [sum(m[3*i+j][3*i+j][0] for i in range(3)) for j in range(3)]
    require(max(2 * pops[2], pops[0] + pops[1]) < -2 * LOAD, 'negative first moment')
    # On a unit vector in a fixed nominal support the form exceeds LOAD/2.
    # A vector in the perturbed support is within delta of its projection
    # onto the nominal support, giving the lower bound recorded in PROOF.md.
    require(LOAD * (DENOMINATOR**2 - 1) > 4 * largest * DENOMINATOR,
            'uniform perturbation allowance')
    print(f'PASS {count} word restrictions, averaged moment form, both populations; '
          f'fixed-support load {LOAD}/2, norm bound {largest}, radius 1/{DENOMINATOR}')


if __name__ == '__main__':
    main()
