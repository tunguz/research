"""Cabello's actual joint and conditional Gram matrices satisfy every equation."""

from fractions import Fraction
from pathlib import Path
import sys
from consistent import layout, loss

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round48"))
from reference import ref


def matrix(v):
    return [
        [ref.scale(Fraction(1, ref.norm(v)), ref.mul(x, ref.conj(y))) for y in v]
        for x in v
    ]


def product(a, b):
    return [
        [ref.total(ref.mul(x, y) for x, y in zip(row, col)) for col in zip(*b)]
        for row in a
    ]


def gram(block):
    vec = [[z for row in a for z in row] for a in block]
    return [[ref.inner(v, w)[0] / Fraction(3) for v in vec] for w in vec]


def main():
    a, b = ref.cabello()
    mask, G = ref.check_decompositions(a, b)
    Z = loss.forbidden(mask)
    A, B = mask["alice"], mask["bob"]
    ref.verify_cabello(mask, a, b, G)
    side = [[matrix(v) for g in part for _, v in g] for part in (a, b)]
    eye = [[(int(i == j), 0) for j in range(3)] for i in range(3)]
    blocks = [
        gram([eye] + [v for party in side for i, v in enumerate(party) if i % 3 != 2])
    ]
    for f in (0, 1):
        for h in side[1 - f]:
            vectors = [h]
            for k in range(0, len(side[f]), 3):
                viable = []
                for p in side[f][k : k + 3]:
                    m = product(p, h) if f == 0 else product(h, p)
                    if any(c != ref.Z for row in m for c in row):
                        viable.append(m)
                loss.require(viable, "nonempty support")
                vectors += viable[:-1]
            blocks.append(gram(vectors))
    dims, eq = layout(A, B, Z)
    loss.require(
        dims == list(map(len, blocks)) and blocks[0][0][0] == 1, "Gram dimensions"
    )
    for row in eq:
        loss.require(
            sum(c * blocks[k][i][j] for k, i, j, c in row) == 0, "Gram equation"
        )
    print(
        "PASS Cabello", len(blocks), "Gram matrices satisfy", len(eq), "exact equations"
    )


if __name__ == "__main__":
    main()
