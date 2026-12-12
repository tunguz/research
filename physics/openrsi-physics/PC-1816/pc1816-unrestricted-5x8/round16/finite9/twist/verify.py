"""Reconstruct two full-rank twisted F9 zero covers and their tensor norms."""

from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from geometry import ADD, BAR, MUL, I, action, geometries, inner

CASES = [
    (
        "zeros.json",
        ((0, 1, 1), (1, 0, 1), (1, 1, 0)),
        0,
        (0, 1, 2, 45, 55),
        (0, 6, 11, 15, 27, 28),
        [27, 27, 27, 45, 115, 120],
        41,
    ),
    (
        "normalized_zeros.json",
        ((0, 1, 1), (1, 0, 4), (1, BAR[4], 0)),
        1,
        (0, 1, 6, 26, 33),
        (2, 13, 14, 15, 27, 36),
        [33, 35, 57, 66, 114, 84],
        45,
    ),
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(name, form, norm, alice, bob, expected_counts, zero_count):
    _, first = geometries()
    _, second = geometries(form)
    aa = [first[j] for j in alice]
    bb = [second[j] for j in bob]
    require(len(first) == len(second) == 63, "wrong basis count")
    # Form an explicit invertible twist T. Its columns come from the first
    # K-orthogonal basis, scaled to satisfy T^* K T = I. This identity implies
    # T^{-1} sends the displayed Bob triples to ordinary Hermitian bases.
    cols = []
    for d in bb[0]:
        n = inner(d, action(form, d))
        v = next(a for a in range(1, 9) if MUL[MUL[BAR[a]][a]][n] == 1)
        cols.append(tuple(MUL[v][x] for x in d))
    require(
        tuple(tuple(inner(x, action(form, y)) for y in cols) for x in cols) == I,
        "the twist does not take a standard basis to a K-unit basis",
    )
    norms = [inner(c, c) for c in cols]
    require(ADD[norms[0]][ADD[norms[1]][norms[2]]] == norm, "wrong field tensor norm")
    zeros = [
        [x, a, y, b]
        for x, A in enumerate(aa)
        for y, B in enumerate(bb)
        for a, r in enumerate(A)
        for b, t in enumerate(B)
        if inner(r, t) == 0
    ]
    require(
        zeros == json.loads((HERE / name).read_text()) and len(zeros) == zero_count,
        "cross-zero pattern differs",
    )
    forbidden = set(map(tuple, zeros))
    counts = [0] * 6
    for w in product(range(3), repeat=5):
        killed = [
            y
            for y in range(6)
            if all(any((x, a, y, b) in forbidden for x, a in enumerate(w)) for b in range(3))
        ]
        require(killed, "uncovered Alice word")
        for y in killed:
            counts[y] += 1
    require(counts == expected_counts, "wrong individual masks")
    print(f"Verified 5-by-6 F9 cover with tensor norm {norm}, {len(zeros)} zeros, masks {counts}.")


if __name__ == "__main__":
    for case in CASES:
        check(*case)
