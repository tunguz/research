"""Exact Eisenstein-integer arithmetic for the E57 library (independent of search/).

An element a + b*w (w = exp(2 pi i/3)) is stored as the int64 pair (a, b) in the
last array axis.  Vectors in C^3 are arrays of shape (..., 3, 2).
All orthogonality / parallelism tests below are EXACT (integer arithmetic).
"""
import itertools
from math import gcd

import numpy as np

# sixth roots of unity exp(2 pi i k/6), k = 0..5, as Eisenstein integers
ZETA6 = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def emul(x, y):
    a, b = x[..., 0], x[..., 1]
    c, d = y[..., 0], y[..., 1]
    return np.stack([a * c - b * d, a * d + b * c - b * d], axis=-1)


def econj(x):
    return np.stack([x[..., 0] - x[..., 1], -x[..., 1]], axis=-1)


def inner(u, v):
    """<u, v> = sum_i conj(u_i) v_i, broadcasting over leading axes."""
    return emul(econj(u), v).sum(axis=-2)


def cross(u, v):
    c0 = emul(u[..., 1, :], v[..., 2, :]) - emul(u[..., 2, :], v[..., 1, :])
    c1 = emul(u[..., 2, :], v[..., 0, :]) - emul(u[..., 0, :], v[..., 2, :])
    c2 = emul(u[..., 0, :], v[..., 1, :]) - emul(u[..., 1, :], v[..., 0, :])
    return np.stack([c0, c1, c2], axis=-2)


def perp(u, v):
    """conj(u x v): orthogonal to both u and v (zero iff u, v parallel)."""
    return econj(cross(u, v))


def is_zero_vec(v):
    return not np.any(v)


def parallel(u, v):
    return is_zero_vec(cross(u, v))


def key(v):
    """Canonical key of the ray through the nonzero Eisenstein vector v:
    multiply by conj(first nonzero entry) (making it a positive integer) and
    divide by the gcd of all integer coordinates.  Two vectors are parallel
    over Q(w) iff their keys coincide."""
    v = np.asarray(v, dtype=np.int64)
    k = next(i for i in range(3) if np.any(v[i]))
    w = emul(v, econj(v[k])[None, :])
    g = 0
    for t in w.flatten():
        g = gcd(g, int(abs(t)))
    w = w // g
    assert w[k, 1] == 0 and w[k, 0] > 0
    return tuple(int(t) for t in w.flatten())


def to_complex(v):
    om = np.exp(2j * np.pi / 3)
    z = v[..., 0] + v[..., 1] * om
    return z


def e57_library():
    """Rays and bases of E57 in the SAME order as search/library_sweep.py:
    itertools.product over [0] + sixth roots (k = 0..5), first occurrence of each
    ray kept; bases = mutually orthogonal triples i<j<k in lexicographic order."""
    vals = [(0, 0)] + ZETA6
    rays, keys = [], set()
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=np.int64)
        if not np.any(v):
            continue
        kk = key(v)
        if kk in keys:
            continue
        keys.add(kk)
        rays.append(v)
    R = np.array(rays)
    n = len(R)
    O = np.all(inner(R[:, None], R[None, :]) == 0, axis=-1)
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i, j]:
                continue
            for k in range(j + 1, n):
                if O[i, k] and O[j, k]:
                    bases.append((i, j, k))
    return R, bases
