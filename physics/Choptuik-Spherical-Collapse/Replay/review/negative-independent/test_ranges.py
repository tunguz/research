"""Exact tests of the default field enclosure files, without a numerical solver."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
import gzip
import json
import struct


def require(ok, word):
    if not ok:
        raise ValueError(word)


def inverse(matrix):
    """Invert an evaluation matrix over Q and clear a common denominator."""
    n = len(matrix)
    rows = [[F(x) for x in row] + [F(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        h = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[h] = rows[h], rows[j]
        pivot = [x / rows[j][j] for x in rows[j]]
        rows = [pivot if i == j else [x - row[j] * y for x, y in zip(row, pivot)]
                for i, row in enumerate(rows)]
    den = lcm(*(x.denominator for row in rows for x in row[n:]))
    return [[int(den*x) for x in row[n:]] for row in rows], den


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def transform(samples, matrix):
    return [[dot(row, x) for x in zip(*samples, strict=True)] for row in matrix]


def read(file):
    with gzip.open(file) as f:
        return json.load(f)


def cases(raw):
    # name, slab index, time count, radial count, field inputs, phase endpoints
    sides = [-2, -1, 0, 1, 2]
    for key, k in (("central", 0), ("pred", 128)):
        yield key, k, 16, 1024, [read(raw / f'stage4-shape/lin/{i}/{k:03}.gz')
                                   for i in sides], None
    for key, k, a, b in (("base", 13, 0, 0), ("cut", 127, 0, 24),
                        ("p0", 0, F(3, 16), F(3, 8)),
                        ("p1", 119, F(5, 16), F(3, 8)),
                        ("p13", 78, 16, 24)):
        sub = int(key.startswith("p"))
        nodes = [read(raw / f'stage4-late/{-453000000*h}/{sub}/{k:04}.gz')
                 for h in range(1 if key == "base" else 9)]
        yield key, k, 2 if sub else 16, 512 if sub else 1024, nodes, (F(a, 24), F(b, 24))
    for g, tile, k in ((0, 0, 0), (2, 7, 319), (4, 3, 242), (9, 7, 89), (13, 7, 229)):
        nodes = [read(raw / f'stage4-negative/{g}/{h}/{k:04}.gz') for h in range(9)]
        yield f"g{g}b{tile}", k, 4, 512, nodes, (F(tile, 8), F(tile+1, 8))


def vertex(T, R, sub, cells, ti, xi):
    # Integer basis weights via the exact forward recurrence for Chebyshev
    # polynomials. The kth row uses common denominator sub^(T-1).
    a = 2*ti-sub
    b = 2*xi-cells
    den = sub**(T-1)*cells**(R-1)
    radial = [1, b]
    while len(radial) < R:
        radial.append(2*b*radial[-1]-cells*cells*radial[-2])
    radial = [x*cells**(R-1-j) for j, x in enumerate(radial[:R])]
    return [a**k*sub**(T-1-k)*x for k in range(T) for x in radial], den


def audit(directory, key, k, sub, cells, fields, endpoints):
    sample_cells = [(0, 0), (sub//2, cells//3+1), (sub-1, cells-1)]
    if len(fields) == 5:
        matrix, den = inverse([[x**j for j in range(5)] for x in range(-2, 3)])
        den *= 2**164
    elif len(fields) == 9:
        l, r = endpoints
        coords = [(F(j, 8)-l)/(r-l) for j in range(9)]
        matrix, den = inverse([[comb(8, j)*x**j*(1-x)**(8-j) for j in range(9)]
                               for x in coords])
        den *= 2**104
    else:
        matrix, den = [[1]], 2**104
    count = 0
    with (directory/(key+'.bin')).open('rb') as stream:
        for f, nodes in enumerate(zip(*fields, strict=True)):
            T = max(len(node) for node in nodes)
            R = max(len(row) for node in nodes for row in node)
            vectors = [[node[t][j] if t < len(node) and j < len(node[t]) else 0
                        for t in range(T) for j in range(R)] for node in nodes]
            b = transform(vectors, matrix)
            widen = 0
            if len(fields) == 5:
                radius = F("3.63e-6")*2**27 if key == "pred" else F(0)
                widen = sum(F(sum(map(abs, v)), den) * radius**j
                            for j, v in enumerate(b) if j)
                b = b[:1]
            weights = [3*cells**2*t*(t-1)+sub**2*j*j*(j*j-1)
                       for t in range(T) for j in range(R)]
            charges = [widen+F(dot(map(abs,v), weights), den*6*cells**2*sub**2)
                       for v in b]
            for step, cell in sample_cells:
                offset = (((k*sub+step)*cells+cell)*7+f)*16
                stream.seek(offset)
                lo, hi = map(F, struct.unpack("<2d", stream.read(16)))
                for t in (step, step+1):
                    for i in (cell, cell+1):
                        basis, divisor = vertex(T, R, sub, cells, t, i)
                        for v, charge in zip(b, charges, strict=True):
                            value = F(dot(basis, v), den*divisor)
                            require(lo <= value-charge <= value+charge <= hi,
                                    (key, k, step, cell, f, float(lo-value+charge),
                                     float(hi-value-charge)))
                count += 1
    return count


def layout():
    for key in ("base", "central", "pred", "cut"):
        yield key, 129*16*1024
    for g in range(14):
        yield f"p{g}", 120*2*512
        slabs = 320 if g <= 2 else 275 if g <= 4 else 230
        for tile in range(8):
            yield f"g{g}b{tile}", slabs*4*512


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument('raw', type=Path)
    parser.add_argument('ranges', type=Path)
    args = parser.parse_args()
    for key, n in layout():
        require((args.ranges/f'{key}.bin').stat().st_size == n*7*16, key)
    print("Validated default dimensions for", len(list(layout())), "files,",
          sum(n for _, n in layout()), "space-time cells.")
    print("Exact rational hull and curvature tests passed on",
          sum(audit(args.ranges, *case) for case in cases(args.raw)), "field boxes.")
