"""All-cell polynomial bounds with integer matrix products. No floating arithmetic."""
import gzip
import json
import hashlib
from pathlib import Path
from functools import lru_cache

import numpy as np


ROOT = Path(__file__).resolve().parents[2]
GRID = 1 << 30
D = 272
SAMPLE = 1 << 23


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def up(a, b):
    return -((-a) // b)


@lru_cache(maxsize=2)
def table(n):
    # T_j(x/n)=(integer)/n**j. Even the endpoint signs are exact.
    require(n >= 32 and n <= 8192 and n & (n - 1) == 0, "non-dyadic mesh")
    bits = n.bit_length()-1
    cells = []
    for i in range(n+1):
        x = 2*i - n
        p, q = 1, x
        row = []
        for j in range(D+1):
            row.append((SAMPLE*p) >> (bits*j))
            p, q = q, (2*x)*q - (n*n)*p
        cells.append(row)
    return np.array(cells, dtype=np.int64)


def diff(row):
    # derivative in y of shifted Chebyshev series, ordinary T_0 convention
    a = [0] * (len(row)+1)
    for j in range(len(row)-1, 0, -1):
        a[j-1] = a[j+1] + 4*j*row[j]
    a[0] //= 2
    return a[:-1]


def mass(r):
    return sum(map(abs, r))


def enclose(i, n, hashes, root=ROOT):
    packets = []
    for slot, index in enumerate(range(-2, 3)):
        path = root / f'tmp/stage4-shape/lin/{index}/{i:03d}.gz'
        data = gzip.decompress(path.read_bytes())
        require(hashlib.sha256(data).hexdigest() == hashes[slot], "candidate identity")
        packets.append(json.loads(data))
    mat = table(n)
    base = 1 << 164
    tangent = 12 << 137
    boxes = []
    # [0:7] uniform cells, [7:10] global absolute first derivative bounds for l,k,n
    for f in range(7):
        pol = packets[2][f]
        row = []
        tails = 0
        for a, co in enumerate(pol):
            if a < 3:
                v = [(c * GRID)//base for c in co] + [0]*(D+1-len(co))
                require(len(v) == D+1 and mass(v)*SAMPLE < 2**62, "integer dot")
                row.append(v)
                # coefficient floors, node floors and cell linear interpolation
                tails += (D+1) + up(mass(v), SAMPLE)
                tails += up(mass(diff(diff(co))) * GRID, 8*n*n*base)
            else:
                tails += up(GRID*mass(co), base)
        # Each partial sum fits signed 64 bits, independent of summation order.
        pts = (mat @ np.array(row, dtype=np.int64).T) // SAMPLE
        radii = np.abs(pts[:,1:]).sum(axis=1) + 2
        require(tails < 2**56, "range")
        lo = pts[:,0] - radii - tails
        hi = pts[:,0] + radii + 1 + tails
        lo, hi = np.minimum(lo[:-1],lo[1:]), np.maximum(hi[:-1],hi[1:])
        deriv = 0
        tang = 0
        d_tang = 0
        for a in range(24):
            rows = [b[f][a] for b in packets]
            require(all(0 < len(r) <= D+1 for r in rows), "degree")
            tangent_row = [sum(m*v for m, v in zip((1,-8,0,8,-1), col))
                           for col in zip(*(r+[0]*(D+1-len(r)) for r in rows))]
            tang += mass(tangent_row)
            if f in (0,3,4):
                deriv += mass(diff(rows[2]))
                d_tang += mass(diff(tangent_row))
        boxes.append((lo.tolist(), hi.tolist(), up(GRID*tang, tangent),
                      up(GRID*deriv, base), up(GRID*d_tang, tangent)))
    return boxes
