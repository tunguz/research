"""Exact obstruction for perfect play using both conditional Gram matrices."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round44"))
import loss


def coordinates(groups, start, support):
    # Index zero is the state. Eliminate the last possible answer of each input.
    row = {None: [(0, 1)]}
    for group in groups:
        options = [i for i in group if i in support]
        if not options:
            return 0, {}
        previous = []
        for i in options[:-1]:
            row[i] = [(start, 1)]
            previous.append((start, -1))
            start += 1
        row[options[-1]] = [(0, 1)] + previous
    return start, row


def layout(A, B, zeros):
    groups = [loss.indices(A), loss.indices(B)]
    sizes = [sum(A), sum(B)]
    global_rows = []
    n = 1
    for side, size in zip(groups, sizes):
        n, rows = coordinates(side, n, range(size))
        global_rows.append(rows)
    dimensions = [n]
    equations = []

    def terms(k, a, b, sign=1):
        return [(k, i, j, sign * x * y) for i, x in a for j, y in b]

    def joint(i, j):
        return terms(0, global_rows[0][i], global_rows[1][j])

    for i, j in sorted(divmod(x, sizes[1]) for x in zeros):
        equations.append(joint(i, j))
    for f in (0, 1):
        own, other = groups[f], groups[1 - f]
        rows = global_rows[f]
        locals_ = []
        for j in range(sizes[1 - f]):

            def pair(i):
                return (i, j) if f == 0 else (j, i)

            support = [
                i
                for i in range(sizes[f])
                if pair(i)[0] * sizes[1] + pair(i)[1] not in zeros
            ]
            d, r = coordinates(own, 1, support)
            k = len(dimensions)
            locals_.append((k, r))
            if d:
                dimensions.append(d)
                for g in own:
                    for i, h in combinations((v for v in g if v in r), 2):
                        equations.append(terms(k, r[i], r[h]))
            for i in support:
                equations.append(
                    joint(*pair(i)) + (terms(k, r[None], r[i], -1) if d else [])
                )
        # The sum of the conditional matrices for each opposite input
        # agrees with the same submatrix of the global Gram matrix.
        basis = [None] + [i for g in own for i in g[:-1]]
        for g in other:
            for z, i in enumerate(basis):
                for h in basis[: z + 1]:
                    eq = terms(0, rows[i], rows[h])
                    for j in g:
                        k, r = locals_[j]
                        if i in r and h in r:
                            eq.extend(terms(k, r[i], r[h], -1))
                    equations.append(eq)
    return dimensions, equations


def verify(A, B, zeros, multipliers):
    dimensions, eq = layout(A, B, zeros)
    loss.require(
        len(multipliers) == len(eq) and all(type(x) is int for x in multipliers),
        "invalid dual multipliers",
    )
    blocks = [[[0] * n for _ in range(n)] for n in dimensions]
    for x, row in zip(multipliers, eq):
        for k, i, j, c in row:
            blocks[k][i][j] += x * c
            blocks[k][j][i] += x * c
    for M in blocks:
        loss.require(loss.positive(M), "not positive definite")
    return True
