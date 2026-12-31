"""Spot-check a serialized ternary ideal against uncompressed matrix walks.

Pass the solver input path and its case, for example
python -B -m scripts.onsager_reversal_q_direct case.in -8.
Or call verify_case(path, q) just after writing each input.
"""

import argparse
import random
from pathlib import Path

import numpy as np

from scripts.pressure import Z30_MOD_3, target


def trace(m):
    return int(m[0, 0]) + int(m[1, 1])


def det(m):
    return int(m[0, 0]) * int(m[1, 1]) - int(m[0, 1]) * int(m[1, 0])


def samples(q):
    """Generate five triples with c=2r, det C=2r² and i=b²+e−qZ modulo 3."""
    rng = random.Random(151 + q)

    def matrix():
        return np.array(
            [[rng.randrange(-5, 6) for _ in range(2)] for _ in range(2)], dtype=np.int16
        )

    for r, upper in ((0, 1), (1, 1), (2, 1), (1, -1), (2, 2)):
        C = np.array([[r, upper], [-r * r // upper, r]], dtype=np.int16)
        while True:
            A, B = matrix(), matrix()
            b, e, i = trace(B), det(B), trace(B @ C)
            diff = (b * b + e - i) % 3
            if (q == 0) == (diff == 0):
                break
        z = q * diff % 3  # Each nonzero residue is its own inverse.
        coords = (trace(A @ C), trace(A @ B), e, b, trace(A), det(A), r, z)
        yield (A, B, C), coords


def traces(A, B, C):
    """Fixed first step +x on a torus with no possible winding through step 34."""
    v = np.zeros((6, 35, 35, 35, 2, 2), dtype=np.int16)
    v[0, 1, 0, 0] = np.eye(2, dtype=np.int16)
    out = {}
    for n in range(2, 35):
        total = v.sum(0, dtype=np.int16)
        w = np.empty_like(v)
        for j in range(6):
            turns = total - v[j] - v[j ^ 1]
            # Each entry before reduction is bounded by 6 * 8 * 2 * 5.
            u = v[j] @ A + v[j ^ 1] @ C + turns @ B
            w[j] = np.roll(u, 1 - 2 * (j % 2), axis=j // 2) % 9
        v = w
        if n % 2 == 0:
            u = v[:, 0, 0, 0]
            out[n] = trace(u[0] @ A + u[1] @ C + u[2:].sum(0) @ B) % 9
    return out


def polynomials(stream):
    while line := stream.readline():
        degree, count = map(int, line.split())
        arr = np.loadtxt(stream, max_rows=count, dtype=np.uint64, ndmin=2)
        if arr.shape != (count, 2):
            raise ArithmeticError("bad term count")
        yield degree, arr


def evaluate(arr, coords):
    m, v = arr[:, 0], arr[:, 1].copy()
    for x in coords:
        e = m % 64
        m = m // 64
        if x % 3 == 0:
            v[e != 0] = 0
        elif x % 3 == 2:
            v *= 1 + e % 2
    if m.any():
        raise ArithmeticError("unexpected variable in solver input")
    return int(v.sum()) % 3


def verify_case(path, q):
    """Compare every serialized polynomial and the membership query at five points."""
    fixtures = [(traces(*m), c) for m, c in samples(q)]
    z_n = dict(zip(range(4, 31, 2), [*target(), Z30_MOD_3], strict=True))
    order = ([4] if q else []) + [12, 18, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28, -1]
    with Path(path).open("rb") as stream:
        info = tuple(map(int, stream.readline().split()))
        if info != ((8, 2, 2, 2, 1, 1, 2, 1, 2) if q else (7, 2, 2, 2, 1, 1, 2, 1)):
            raise ArithmeticError("unexpected variable weights")
        for n, (degree, arr) in zip(order, polynomials(stream), strict=True):
            for t, coords in fixtures:
                z = coords[-1]
                if n == -1:
                    want = z**16 if q else t[4] ** 8
                    d = -32
                else:
                    a, b = t[n], q * z_n[n]
                    if n == 18:
                        a, r = divmod(a - t[6] ** 3, 3)
                        b, s = divmod(b - (q * z_n[6]) ** 3, 3)
                        if r or s:
                            raise ArithmeticError("nonintegral divided row")
                    # A cube root in F_3 is the element itself.
                    d = n // 3 if n % 6 == 0 else n
                    want = a - b * z ** (d // 2)
                got = evaluate(arr, coords[: info[0]])
                if degree != d or got != want % 3:
                    raise ArithmeticError((q, n, coords, degree, d, got, want % 3))
    return len(fixtures)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("q", type=int, choices=(-8, 2, 4, 5, 7, 8, 0))
    args = parser.parse_args()
    print("Direct matrix checks passed", verify_case(args.path, args.q))
