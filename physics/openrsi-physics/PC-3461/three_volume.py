"""Order-three volume inequalities. Integer bounds rounded outwards at 12 places."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")
S = 10**12


def d(s):
    a = Q(s) * S
    assert a.denominator == 1
    return a.numerator


def mul(a, b):
    return (a * b + S - 1) // S


def div(a, b):
    assert b > 0
    return (a * S + b - 1) // b


def radius(*args):
    return 1 + isqrt(sum(x * x for x in args))


def exclude(box):
    (t0, t), (x0, x), (z0, z) = box
    cap = mul(185 * S // 100, t)
    slack = cap * cap - x0 * x0 - z0 * z0
    if slack < 0:
        return 0
    if cap <= 45 * S // 1000 and t <= 55 * S // 1000:
        return 1
    h = mul(t, t)
    c = isqrt(slack) + 1
    v = mul(410 * S // 100, cap) + mul(350 * S // 100, h)
    assert v < S
    v = div(v, isqrt(S * S - v * v))
    w = radius(mul(1246 * S // 1000, x), mul(161 * S // 1000, z))
    p = radius(mul(936 * S // 1000, x), mul(566 * S // 1000, z))
    for _ in range(16):
        m = min(cap, radius(x, z, c))
        alpha = min(
            mul(114 * S // 100, x) + mul(64 * S // 100, z) + mul(410 * S // 100, c),
            mul(410 * S // 100, m),
        ) + mul(350 * S // 100, h)
        beta = min(
            mul(155 * S // 100, x) + mul(56 * S // 100, z) + mul(54 * S // 10, c),
            mul(54 * S // 10, m),
        ) + mul(350 * S // 100, h)
        dw = mul(105 * S // 100, c) + mul(alpha, v)
        v = min(v, w + dw)
        u = mul(217 * S // 1000, mul(min(cap, radius(m, h)), radius(S, v)))
        dc = div(mul(z, mul(11 * S // 10, c) + mul(beta, v) + mul(u, p)), S - u)
        c = min(c, mul(z, p) + dc)
    if t <= 55 * S // 1000 and radius(m, h) <= 45 * S // 1000:
        return 1
    dw2 = (
        mul(105 * S // 100, dc)
        + mul(alpha, dw)
        + mul(mul(41 * S // 10, c) + mul(35 * S // 10, h), w)
    )
    dc2 = div(
        mul(
            z,
            mul(11 * S // 10, dc)
            + mul(beta, dw)
            + mul(mul(54 * S // 10, c) + mul(35 * S // 10, h), w)
            + mul(u, p + mul(11 * S // 10, c) + mul(beta, v)),
        ),
        S - u,
    )
    err = (
        mul(381 * S // 1000, dc2)
        + mul(mul(392 * S // 1000, x) + mul(70 * S // 1000, z), dw2)
        + mul(11 * S // 10, mul(dc, v) + mul(mul(p, z), dw))
        + mul(67 * S // 1000, mul(z, mul(x, x) + mul(z, z)))
    )
    if 1000 * t0 * t0 + 104 * x0 * x0 + 204 * z0 * z0 > 1000 * S * (
        S // 10000 + mul(4627 * S // 100000, z) + err
    ):
        return 2
    # Volume entropy in modes 1 and 6.
    U = (
        mul(186 * S // 10, h) + mul(mul(73 * S // 10, t), mul(39 * S, h) + 30 * m) + 39
    ) // 40
    a = max(0, x0 - mul(33 * S // 100, h))
    b = max(0, z0 - mul(68 * S // 100, h) - mul(4 * S // 10, U))
    clip = mul(85 * S // 1000, mul(174 * S // 100, a) + mul(1083 * S // 100, b))
    assert clip < S
    if 3 * a * a + 15 * b * b > mul(657 * S // 100, h) * (
        S + div(clip, 3 * (S - clip))
    ):
        return 3
    return None


def main():
    todo = [((0, d(".09")), (0, d(".167")), (0, d(".167")))]
    count = [0] * 4
    while todo:
        box = todo.pop()
        decision = exclude(box)
        if decision is not None:
            count[decision] += 1
            continue
        k = max(range(3), key=lambda i: box[i][1] - box[i][0])
        lo, hi = box[k]
        mid = (lo + hi) // 2
        assert hi - lo >= 1000000, box
        todo.extend(box[:k] + (part,) + box[k + 1 :] for part in ((lo, mid), (mid, hi)))
    print("PASS norm, capture, compatibility and entropy leaves", count)
    print("PASS sigma <= .055 and volume L2 norm <= .045")


if __name__ == "__main__":
    main()
