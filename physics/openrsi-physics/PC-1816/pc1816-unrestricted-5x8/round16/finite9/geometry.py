"""Hermitian projective bases over F3[i], i^2 = -1. All IDs use lexicographic order."""

from itertools import combinations, product

FIELD = range(9)
ADD = tuple(tuple((x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3) for y in FIELD) for x in FIELD)
MUL = tuple(
    tuple(
        (x % 3 * (y % 3) - x // 3 * (y // 3)) % 3 + 3 * ((x % 3 * (y // 3) + x // 3 * (y % 3)) % 3)
        for y in FIELD
    )
    for x in FIELD
)
BAR = tuple(x % 3 + 3 * ((-(x // 3)) % 3) for x in FIELD)
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def inner(x, y):
    a, b, c = (MUL[BAR[u]][v] for u, v in zip(x, y))
    return ADD[a][ADD[b][c]]


def action(matrix, x):
    return tuple(inner(tuple(BAR[z] for z in row), x) for row in matrix)


def geometries(form=I):
    rays = [
        x
        for x in product(FIELD, repeat=3)
        if next((v for v in x if v), 0) == 1 and inner(x, action(form, x)) != 0
    ]
    neighbors = [{j for j, y in enumerate(rays) if inner(x, action(form, y)) == 0} for x in rays]
    bases = [
        tuple(rays[t] for t in ids)
        for ids in combinations(range(len(rays)), 3)
        if all(j in neighbors[i] for i, j in combinations(ids, 2))
    ]
    return rays, bases


def option_rows(alice, bob):
    # Bit j in slot k indicates a zero with the kth ray of Bob basis j.
    hits = {
        r: tuple(sum(1 << j for j, b in enumerate(bob) if inner(r, b[k]) == 0) for k in range(3))
        for basis in alice
        for r in basis
    }
    for w in product(*alice):
        h = [0, 0, 0]
        for r in w:
            for k, z in enumerate(hits[r]):
                h[k] |= z
        yield h[0] & h[1] & h[2]
