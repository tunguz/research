#!/usr/bin/env python3
"""Integer replay of the fifth-outcome population upper bound."""
import gzip
import json
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Exact checks require Python assertions; run without -O.")


def matrix(row):
    a, b, c, d, e, f = row
    return [[a,b,c], [b,d,e], [c,e,f]]


def bilinear(x, a, y):
    return sum(x[i]*a[i][j]*y[j] for i in range(3) for j in range(3))


def psd2(a, b, c):
    return a >= 0 and c >= 0 and a*c >= b*b


def adj(a):
    # Symmetry makes cofactor and adjugate identical.
    def cofactor(i,j):
        p,q=[s for s in range(3) if s!=i]
        r,s=[s for s in range(3) if s!=j]
        return (-1)**(i+j)*(a[p][r]*a[q][s]-a[p][s]*a[q][r])
    return [[cofactor(i,j) for j in range(3)] for i in range(3)]


def check_cell(pivot, x, y, level, rows, numerator, scale):
    remaining = [i for i in range(3) if i != pivot]
    u, v = remaining
    size = 2**level
    assert 0 <= x < size and 0 <= y < size and len(rows) == 4
    total = [[0]*3 for _ in range(3)]
    corners = list(product((x, x+1), (y, y+1)))
    for modes, row in zip(product((0,1),repeat=2),rows):
        h = matrix(row)
        for anchor, mode in enumerate(modes):
            a,b = [i for i in range(3) if i != anchor]
            if mode == 0:
                assert psd2(h[a][a], h[a][b], h[b][b])
            else:
                s = h[a][a] + h[b][b]
                assert s >= 0 and h[anchor][anchor] >= 0
                assert h[anchor][anchor]*s >= h[a][anchor]**2+h[b][anchor]**2
        for xx,yy in corners:
            e,f = [0]*3, [0]*3
            e[u],e[pivot] = size,-xx
            f[v],f[pivot] = size,-yy
            loss = max(0,h[pivot][pivot])
            assert psd2(4*bilinear(e,h,e)-loss,4*bilinear(e,h,f),
                        4*bilinear(f,h,f)-loss)
        for i,j in product(range(3),repeat=2):
            total[i][j] += h[i][j]

    a = [[(numerator if i == j else 0)-total[i][j] for j in range(3)]
         for i in range(3)]
    cof = adj(a)
    det = sum(a[0][i]*cof[0][i] for i in range(3))
    assert a[0][0] > 0 and cof[2][2] > 0 and det > 0
    j = [[(det if i == k else 0)-scale*cof[i][k] for k in range(3)]
         for i in range(3)]
    loss = max(0,j[u][u])+max(0,j[v][v])
    for xx,yy in corners:
        f = [0]*3
        f[pivot],f[u],f[v] = size,xx,yy
        assert 4*bilinear(f,j,f) >= loss


def main():
    with gzip.open(Path(__file__).with_name("columns.json.gz"),"rt") as f:
        data = json.load(f)
    numerator, scale = data["numerator"], data["scale"]
    assert numerator == 510000 and scale == 1000000
    cells=set()
    max_level=0
    for pivot,x,y,level,rows in data["cells"]:
        assert pivot in (0,2) and 0 <= level <= 16
        key=(pivot,x,y,level)
        assert key not in cells
        cells.add(key)
        max_level=max(max_level,level)
        check_cell(pivot,x,y,level,rows,numerator,scale)

    def cover(pivot,x,y,level):
        key=(pivot,x,y,level)
        if key in cells:
            cells.remove(key)
            return
        assert level < max_level
        for i,j in product((0,1),repeat=2):
            cover(pivot,2*x+i,2*y+j,level+1)
    for pivot in (0,2):
        cover(pivot,0,0,0)
    assert not cells
    print(f"PASS fifth-basis population <= 51/100 everywhere: {len(data['cells'])} closed cells")


if __name__=="__main__":
    main()
