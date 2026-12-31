"""Check the folded polynomial walk recurrence by literal 12-by-12 powers."""
from itertools import product
import numpy as np


def literal(a, b, x, y, c, u, v):
    p, i = 101, 10
    assert i*i % p == p-1
    T = np.zeros((12, 12), dtype=np.int64)
    for j, k in product(range(6), repeat=2):
        if j == k:
            block = np.diag([a+i*b, a-i*b])
        elif j//2 == k//2:
            block = np.diag([c-i*c, c+i*c])
        else:
            sign = 1 if (k//2-j//2)%3 == 1 else -1
            block = [[x+i*y, sign*u], [sign*v, x-i*y]]
        T[2*j:2*j+2, 2*k:2*k+2] = block
    roots = [(r, pow(r, -1, p)) for r in range(1, p) if pow(r, 25, p) == 1]
    assert len(roots) == 25
    grid = np.array(list(product(roots, repeat=3)), dtype=np.int64).reshape(-1, 6)
    M = (grid.repeat(2, axis=1)[:, :, None]*T) % p
    square = (M @ M) % p
    power = square
    for n in range(2, 25, 2):
        if n > 2:
            power = (power @ square) % p
        trace = int(power.trace(axis1=1, axis2=2).sum())
        yield n, (trace * pow(6*len(grid), -1, p)) % p


def compare(rows):
    assert set(rows) == set(range(2, 25, 2))
    for args in ((2, 7, 11, 3, -4, 9, 13), (7, -2, 1, 5, 6, 0, 9)):
        for n, value in literal(*args):
            assert int(rows[n](*args[:5], args[5]*args[6])) % 101 == value, n
    print('Cyclic direct Fourier checks through 24 passed', flush=True)
