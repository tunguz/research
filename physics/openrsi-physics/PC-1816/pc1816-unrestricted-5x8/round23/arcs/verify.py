"""Exact word and angular-interval certificates for equatorial companion bases."""

from itertools import combinations_with_replacement
from pathlib import Path
import gzip
import json

PAIRS = list(combinations_with_replacement(range(3), 2))
COORDS = [(a, b, j) for a, b in PAIRS for j in range(3)]
ZERO = (0, 0)
RADIUS_DENOMINATOR = 1000000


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


def positive(a):
    # Sylvester criterion by fraction-free elimination on realification.
    # At step i the pivot equals the (i+1)-st leading principal minor.
    n = len(a)
    require(all(a[i][j] == conj(a[j][i]) for i in range(n) for j in range(n)),
            'Hermitian tested matrix')
    b = [[a[i % n][j % n][0] if (i < n) == (j < n) else
          (1 if i >= n else -1) * a[i % n][j % n][1]
          for j in range(2 * n)] for i in range(2 * n)]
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


def restrict(h, left_columns, right_columns=None):
    if right_columns is None:
        right_columns = left_columns
    def bilinear(left, right):
        v = ZERO
        for i, a in left.items():
            for j, b in right.items():
                v = add(v, times(conj(a), times(h[i][j], b)))
        return v
    return [[bilinear(left, right) for right in right_columns] for left in left_columns]


def averaged_difference(hs, m, include_swap):
    def entry(i, j):
        a, b, l = COORDS[i]
        c, d, n = COORDS[j]
        lifted = sum(m[3*k+l][3*q+n][0] for p, k in {(a, b), (b, a)}
                     for r, q in {(c, d), (d, c)} if p == r)
        return lifted - sum(h[i][j][0] for h in hs)

    def character(abc):
        a, b, j = abc
        return tuple((int(j == k) - int(a == k) - int(b == k)) % 2 for k in (0, 1))

    swap = (1, 0, 2)
    perm = [COORDS.index((*sorted((swap[a], swap[b])), swap[j])) for a, b, j in COORDS]
    chars = list(map(character, COORDS))
    def average(i, j):
        if chars[i] != chars[j]:
            return ZERO
        value = entry(i, j)
        if include_swap:
            value += entry(perm[i], perm[j])  # twice the averaged entry
        return (value, 0)
    return [[average(i, j) for j in range(18)] for i in range(18)]


def lift_columns(columns):
    return [{3*i+j: a for j, a in column.items()}
            for i in range(6) for column in columns]


def anchor_columns(anchor):
    return lift_columns([{j: (1, 0)} for j in range(3) if j != anchor])


def moving_columns(anchor, sign, t):
    # At t/100 the ray is proportional to
    # (100-it) e_(1-anchor) + sign (100+it) w.
    # Its perpendicular contains the anchor and the vector with opposite sign.
    return lift_columns([{anchor: (100, 0)},
                         {1-anchor: (100, -t), 2: (-100*sign, -sign*t)}])


def check_mode(h, anchor, mode, bounds):
    if mode == 0:
        positive(restrict(h, anchor_columns(anchor)))
        return
    for sign, orientation in ((1, -1), (1 if mode == 1 else -1, 1)):
        q0, q1 = [moving_columns(anchor, sign, orientation*t) for t in bounds]
        positive(restrict(h, q0))
        positive(restrict(h, q1))
        cross = restrict(h, q0, q1)
        positive([[add(cross[i][j], conj(cross[j][i])) for j in range(12)]
                  for i in range(12)])


def verify(path):
    with gzip.open(path, 'rt') as f:
        data = json.load(f)
    bounds, swap, modes = data['bounds'], data['swap'], data['modes']
    require(len(bounds) == 2 and all(len(b) == 2 and
            all(type(t) is int for t in b) and 0 <= b[0] <= b[1] for b in bounds),
            'two ordered nonnegative hundredth intervals')
    require(type(swap) is bool and (not swap or bounds[0] == bounds[1]),
            'swap invariance of rectangle')
    require(modes and all(len(word) == 2 and
            all(type(i) is int and i in (0, 1, 2) for i in word) for word in modes),
            'word modes')
    hs = [hermitian(t, 18) for t in data['H']]
    m = hermitian(data['M'], 9)
    require(len(hs) == len(modes) and all(b == 0 for row in m for _, b in row),
            'word count and real moment witness')
    for word, h in zip(modes, hs):
        positive(restrict(h, kernel_columns()))
        for anchor, mode in enumerate(word):
            check_mode(h, anchor, mode, bounds[anchor])
    residual = averaged_difference(hs, m, swap)
    norm_sum = sum(max(sum(abs(a) + abs(b) for a, b in row) for row in h) for h in hs)
    # averaged_difference stores twice the group average when the swap is used.
    allowance = (4 if swap else 2) * norm_sum
    stable = [[(RADIUS_DENOMINATOR*a - (allowance if i == j else 0), 0)
               for j, (a, _) in enumerate(row)] for i, row in enumerate(residual)]
    positive(stable)
    pops = [sum(m[3*i+j][3*i+j][0] for i in range(3)) for j in range(3)]
    if swap:
        require(pops[2] < 0 and pops[0]+pops[1] < 0, 'two marginal endpoints')
    else:
        require(max(pops) < 0, 'three marginal vertices')
    return tuple(tuple(b) for b in bounds)


def main():
    paths = sorted(Path(__file__).with_name('certificates').glob('*.json.gz'))
    require(bool(paths), 'at least one certificate required')
    rectangles = []
    for path in paths:
        b0, b1 = verify(path)
        rectangles.extend(((b0, b1), (b1, b0)))
        print(f'PASS {path.name}  100 tan(angle/4) in {b0} x {b1}', flush=True)
    # 41 < 100*(sqrt(2)-1) < 42. All boundaries are integral in this scale.
    # A closed rectangle contains a unit-cell centre iff it contains that cell.
    # Each cell below 42 has open intersection with the physical parameter square.
    require(141**2 < 20000 < 142**2, 'endpoint of angle chart')
    uncovered = [(i,j) for i in range(42) for j in range(42)
                 if not any(a <= i and i+1 <= b and c <= j and j+1 <= d
                            for (a,b), (c,d) in rectangles)]
    require(not uncovered, f'{len(uncovered)} uncovered chart cells')
    print(f'PASS {len(paths)} certificates, {42**2}/{42**2} closed chart cells '
          f'covered including transposes, projector radius 1/{RADIUS_DENOMINATOR}')


if __name__ == '__main__':
    main()
