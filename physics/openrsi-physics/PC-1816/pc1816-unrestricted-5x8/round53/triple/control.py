"""Cross-check expansions on a complex example by direct Gaussian-integer arithmetic.

These tests exercise the implementations. The proof uses the sign checks in
states.py and verify.py, never the values on this one example.
"""

import gzip
import json
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import states
import verify

zero, one = (0, 0), (1, 0)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u)


def bar(a):
    return (a[0], -a[1])


def scale(a, k):
    return (a[0] * k, a[1] * k)


def total(z):
    out = zero
    for a in z:
        out = add(out, a)
    return out


def dot(a, b):
    return total(mul(bar(x), y) for x, y in zip(a, b))


def outer(a, b):
    return tuple(mul(x, bar(y)) for x in a for y in b)


# Every column has squared norm 3, without a real coordinate convention.
Q = (
    ((1, 1), (0, -1), (0, 0)),
    ((0, 1), (1, 0), (-1, 0)),
    ((1, 0), (0, 0), (1, -1)),
    ((1, 0), (0, -1), (0, 1)),
)
H = [[dot(r, s) for s in Q] for r in Q]
assert all(H[i][i] == (3, 0) for i in range(4))
assert all(H[i][j] != zero for i in range(4) for j in range(4))
assert any(
    mul(mul(H[i][j], H[j][k]), H[k][i])[1]
    for i in range(4)
    for j in range(4)
    for k in range(4)
)
ID = tuple((int(i == j), 0) for i in range(3) for j in range(3))
TRACER = tuple(add(x, scale(y, -1)) for x, y in zip(outer(Q[3], Q[3]), ID))


@lru_cache(None)
def monomial(s, swap=False):
    result = one
    for i, j in zip(s[::2], s[1::2]):
        u, v = map(int, (i, j))
        if swap:
            u, v = (3 if t == 2 else t for t in (u, v))
        result = mul(result, H[u][v])
    return result


@lru_cache(None)
def unpacked(m):
    val = one
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            m, power = divmod(m, 16)
            for _ in range(power):
                val = mul(val, H[i][j])
    assert m == 0
    return val


def evaluate(p):
    return total(scale(unpacked(m), z) for m, z in p.items())


def direct(row, tag, swap=False):
    if tag in "ACD":
        p = total(scale(monomial(s), a) for s, a in row)
        return mul(bar(p), p)
    out = [zero] * ({"B": 1, "R": 9, "V": 3, "F": 10}[tag])
    for s, i, j, a in row:
        if swap:
            i, j = (3 if k == 2 else k for k in (i, j))
        if tag == "B":
            vec = (one,)
        elif tag == "V":
            vec = Q[i]
        elif tag == "R":
            vec = outer(Q[i], Q[j])
        elif i == 3:
            vec = (zero,) * 9 + (one,)
        else:
            vec = outer(Q[i], Q[j]) + (zero,)
        weight = scale(monomial(s, swap), a)
        out = [add(x, mul(weight, y)) for x, y in zip(out, vec)]
    return out


def matrix(row, hi, K):
    f = direct(row, "F")
    y, u = f[:-1], f[-1]
    tr = dot(ID, y)
    norm = 3 * dot(y, y)[0] - mul(bar(tr), tr)[0]
    cross = 6 * mul(u, dot(y, TRACER))[0]
    return (K * (norm + cross + 3 * hi * mul(bar(u), u)[0]), 0)


def spectral(cone, lo, hi, K):
    U, V = (mul(H[i][j], H[j][i])[0] for i, j in ((0, 1), (2, 3)))
    W = mul(mul(H[0][1], H[1][2]), H[2][0])
    t = add(W, (6 - 3 * U, 0))
    b = Fraction(1 + math.isqrt(K * K * hi // 6), K)
    vals = []
    for tag, extra, idx, rows in cone:
        for c in rows:
            if tag == "X":
                val = math.prod(c[0] + c[1] * (t - 3) for t in (U, V))
            elif tag == "L":
                val = c[0] ** 2 * (V - 3 - lo)
            elif tag == "I" and extra:
                assert idx == 0
                val = (
                    U ** extra[0]
                    * sum(z * U**i for i, z in enumerate(c)) ** 2
                    * (V - 3 - lo)
                )
            elif tag == "I" and not extra and idx == 2:
                vals.append(scale(add((b * (U - 3), 0), scale(t, -1)), c[0] ** 2))
                continue
            else:
                raise ValueError("unrecognized control term")
            vals.append((val, 0))
    return scale(total(vals), K)


def check(data):
    lo, hi = (Fraction(*data[t]) for t in ("lo", "hi"))
    K = 10**15 * math.lcm(lo.denominator, hi.denominator) ** 2
    for tag, rows in data["squares"]:
        if tag in "ACD":
            expected = total(direct(row, tag) for row in rows)
            actual = evaluate(verify.square_list(rows, {"A": 7, "C": 6, "D": 4}[tag]))
        elif tag == "F":
            expected = total(matrix(row, hi, K) for row in rows)
            actual = evaluate(states.matrix_rows(rows, hi, K))
        else:
            expected = total(
                dot(direct(row, tag), direct(row, tag, True)) for row in rows
            )
            actual = evaluate(states.conditional(rows, tag))
        verify.need(expected == actual, "direct evaluation of " + tag)
    verify.need(
        spectral(data["cone"], lo, hi, K)
        == evaluate(states.spectral(data["cone"], lo, hi, K)),
        "scalar expansion",
    )
    return sum(len(rows) for _, rows in data["squares"])


def main():
    verify.need(evaluate(verify.determinant()) == zero, "rank")
    a, b, c = (mul(H[i][j], H[j][i])[0] for i, j in ((0, 1), (1, 2), (2, 0)))
    C = 9 - a - b - c
    for k, v in zip("ACD", (1, C, 9 * C * C - 4 * a * b * c)):
        verify.need(evaluate(verify.multipliers()[k][0]) == (v, 0), "triple multiplier")
    count = 0
    for file in sorted((Path(__file__).parent / "all_states").glob("*.json.gz")):
        with gzip.open(file, "rt") as src:
            count += check(json.load(src))
    verify.need(count > 0, "missing examples")
    print("PASS direct complex arithmetic on", count, "rows and all scalar terms")


if __name__ == "__main__":
    main()
