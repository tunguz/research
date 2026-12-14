"""The angular interval above m=449/1024 in AXIS_SLICE.md."""

from fractions import Fraction as Q
from hashlib import sha256

import large_x
import ten_x


def margins():
    low, high = Q(449, 1024), Q(462, 1024)

    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return 4 * A(m) * (1 - m) * (1 - 2 * m)

    assert low == Q(".4384765625") and high == Q(".451171875")
    assert Q(1, 64) > Q(1, 150) > Q(81, 2**32) > Q(1, 2**48)
    assert large_x.exp_bounds(10 * (3 * low - 1))[0] > Q(1000, 43)
    assert Q(".0216") < K(high) < K(low) < Q(".0262")
    assert Q(".00147") < A(low) / 64 < A(high) * Q(".043") < Q(".0044")
    assert 2 * (1 - high) * (1 - 2 * high) / Q(".043") > Q(19, 8)
    assert 2 * (1 - low) * (1 - 2 * low) * 64 < 9
    assert 2 * A(high) / (2 + Q(19, 8)) < Q(3, 8) ** 3
    assert 2 * A(high) * 9**3 / 11 < Q(5, 2) ** 3
    assert Q(".00147") / Q(3, 8) ** 2 > Q(".01")
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") < Q(8, 32)
    assert Q(".00147") / Q(".223") > Q(5, 64) ** 2
    assert Q(19, 8) * Q(5, 64) > Q(1, 8)
    assert large_x.exp_bounds(Q(5, 2))[0] ** 2 > 64
    print("PASS axis and angular margins")


def band_solver():
    s = ten_x.band_solver()
    if (
        sha256(s.encode()).hexdigest()
        != "86448af3cddf36ba3724823cf68510ec0210d71fc8b7119a2e49846d0930544d"
    ):
        raise ValueError("Parent solver changed")

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.002 || P.lo()>.223 || K.lo()>.0314 || (D-4.25*G).lo()>0 || (P.lo()>.125 && K.lo()>.026496)",
        "P.hi()<.01 || P.lo()>.223 || K.lo()>.0262 || K.hi()<.0216 || (D-9*G).lo()>0 || (D-2.375*G).hi()<0",
    )
    sub(
        "(G*G*P).lo()>.0078125 || (G*G*P).hi()<.00055",
        "(G*G*P).lo()>.0044 || (G*G*P).hi()<.00147",
    )
    sub("double l=.421875,r=.5;", "double l=.4384765625,r=.451171875;")
    sub("t.lo()>.0625 || t.hi()<.0066", "t.lo()>.043 || t.hi()<.015625")
    sub("(V-9*z).hi()<0 || (V-10*z).lo()>0", "(V-10*z).hi()<0")
    sub(
        "n<0 || n>7 || i<3 || i>31 || j<0 || j>=17",
        "n<0 || n>7 || i<5 || i>23 || j<1 || j>=20",
    )
    sub("++restarts > 18000", "++restarts > 12500")
    return s


def refined_solver():
    s = band_solver()

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "n<0 || n>7 || i<5 || i>23 || j<1 || j>=20",
        "n<0 || n>31 || i<10 || i>47 || j<2 || j>=40",
    )
    sub("I((n+.5)/32,1./64)", "I((n+.5)/128,1./256)", 2)
    sub("double d=1./64;", "double d=1./128;")
    sub("I((j+.5)/8,1./16)", "I((j+.5)/16,1./32)")
    sub("++restarts > 12500", "++restarts > 220000")
    return s


def basic_jobs():
    return [
        (n, i, j)
        for n in range(8)
        for i in range(5, 24)
        for j in range(1, 20)
        if (n + 1) * (i + 1) ** 2 * 100000 >= 147 * 32 * 64**2
        and n * i**2 * 10000 <= 44 * 32 * 64**2
        and 2 * (n + 1) * (i + 1) * (j + 1) * 10000 >= 216 * 32 * 64 * 8
        and 2 * n * i * j * 10000 <= 262 * 32 * 64 * 8
        and j * 64 <= 9 * (i + 1) * 8
        and (j + 1) * 64 * 8 >= 19 * i * 8
    ]


REFINE = {(4, 10, 4), (5, 8, 3), (6, 7, 3)}


def source(part):
    return band_solver() if part == "band" else refined_solver()


def jobs(part):
    if part == "band":
        return [k for k in basic_jobs() if k not in REFINE]
    return [
        (4 * n + a, 2 * i + b, 2 * j + c)
        for n, i, j in sorted(REFINE)
        for a in range(4)
        for b in range(2)
        for c in range(2)
    ]


def grid_checks():
    # Independent of the integer screening in basic_jobs().
    def possible(n, i, j):
        p, g, d = Q(n, 32), Q(i, 64), Q(j, 8)

        P, G, D = p + Q(1, 32), g + Q(1, 64), d + Q(1, 8)
        return (
            g * g * p <= Q(".0044")
            and G * G * P >= Q(".00147")
            and 2 * g * p * d <= Q(".0262")
            and 2 * G * P * D >= Q(".0216")
            and d <= 9 * G
            and D >= Q(19, 8) * g
        )

    full = {
        (n, i, j)
        for n in range(8)
        for i in range(5, 24)
        for j in range(1, 20)
        if possible(n, i, j)
    }
    assert set(basic_jobs()) == full and len(full) == 362
    band = set(jobs("band"))
    assert band.isdisjoint(REFINE) and band | REFINE == full
    refined = set(jobs("refined"))
    assert len(refined) == 16 * len(REFINE)
    assert {(a // 4, b // 2, k // 2) for a, b, k in refined} == REFINE
    assert Q(4, 128) == Q(1, 32) and Q(2, 128) == Q(1, 64) and Q(2, 16) == Q(1, 8)
    print("PASS exact grid and subdivision")


if __name__ == "__main__":
    ten_x.replay(__doc__, margins, grid_checks, jobs, source)
