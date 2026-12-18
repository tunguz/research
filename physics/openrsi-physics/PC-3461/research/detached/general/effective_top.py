"""Exact scalar margins and varying-parameter identities for effective_top.md."""

from fractions import Fraction as Q
from pathlib import Path
import sys

import sympy as s

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import bounded_cap
import long_cap

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 10**16
N_LONG = 10**12
M = 8 * 10**10
A = 3 * 10**11


def long_margins():
    # Exponents of e. Bound log(10) by 3. The old I, H and log(1/b*)
    # are all reduced, with B left unchanged.
    B, I, H, b = 200, 8 * 10**7, 1250000, 8 * 10**6
    upper_omega = Q("1.83")
    assert upper_omega**2 > Q(10, 3)
    assert Q("3.14") * M / upper_omega - 1 > Q("1.36") * 10**11
    assert Q("1.36") * 10**11 / 2 > 64 * 10**9 + 6
    assert Q(".4") * 64 * 10**9 - 10 > 25 * 10**9
    assert N_LONG // 2 - 28 * 3 > 25 * 10**9
    assert min(2 * 25 * 10**9, N_LONG // 4 - 60 * 3) - 30 > 4 * 12 * 10**9
    assert N_LONG // 4 - (130 + 50 + 100) * I - 30 > 2 * 10**11 > 1000 * I
    assert 12 * 10**9 - 120 * I - 10 > 2 * 10**9
    assert I - b == Q(".9") * I
    assert I - 3 * b // 2 - 40 > Q(".8") * I
    assert 2 * I - 3 * (I - b) // 2 + 100 < Q(".7") * I
    assert 2 * I - (I - b) + 100 < Q("1.12") * I
    assert Q(".9") * I / 2 - 50 > Q(".44") * I
    assert max(Q("1.12") - Q(".88"), Q(".7") - Q(".44")) * I + 280 < Q(".4") * I
    assert b - 3 * (B + 2 * H) - 60 > 0
    assert b // 2 - 80000 - 10 > 3000000
    assert (
        max(
            500000 + 101000,
            210000 + 3 * 111,
            300000 + 150 + 3 * 10 + 10,
            3 * 38 + 3 * 8 + 3,
        )
        < H // 2
    )
    assert Q("1.36") * 10**11 - I - B > 10**11 > 300 * I + 300000 + 20
    assert 5 * 4**2 < 3 * M**4
    print("PASS long-case overlap, axis accuracy and all length-dependent margins")


def bounded_margins():
    w = Q("1.82")
    assert w**2 < Q(10, 3) - 3 * Q(1, 10**12)
    assert Q(22, 7) * M / w + 1 < Q(".47") * A
    # The corrected radial coefficient is at least -2.01, hence
    # corrected length exceeds 2.1. Use coth(2)<3/2.
    assert Q("3.14") ** 2 > Q("2.01") * Q("2.1") ** 2
    assert Q("2.1") > 2 * Q("1.01")
    assert Q(".235") * Q("1.01") < Q(".24")
    assert 1 + 4 + 4**2 / 2 > 5
    assert 3 * Q(".24") < Q(".8")
    assert 4 * Q(".24") < 1
    assert 7 * Q(".47") < 4
    # Cauchy and propagation. Even allowing 400 A for the axis errors.
    assert N // 4 - 400 * A > 5 * 1500 * A
    assert N - 300 * A - 40 * 3 > 4 * 1500 * A
    assert 35 + 1000 + 100 + 50 + 1 < 1500
    assert 100 - 24 > 35
    assert 1900 - 100 > 1000 and 200 - 30 > 1
    assert 2 * 200 * A + 3 * 4 + 3 < 410 * A
    assert 500 - 50 > 417 and 100 + 420 + 1 < 530 < 1500
    # j=10^(N/2)
    assert N // 2 > 9 * 50 and Q(10, 9) ** 9 > 2
    assert N > N_LONG and 2**50 > M
    print("PASS shorter bounded regime, Cauchy budget and period margins")


def forcing():
    h, a, u, f, q, w, n, v = s.symbols("h a u f q w n v")
    m = (1 + h * a) / 3
    k = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    V = 2 * m**3 * (1 - m)

    def zero(x):
        assert s.cancel(x) == 0, x

    zero(
        s.diff(s.log(k), a) / h**2
        + 3 * a * (5 - 4 * a * h) / ((1 + a * h) * (2 - a * h) * (1 - 2 * a * h))
    )
    zero(s.diff(s.log(V), a) / h - (3 / (1 + a * h) - 1 / (2 - a * h)))
    b, c = 2 * (1 - m), 2 * (1 - 2 * m)
    z = [f, -3 * f - u, 3 * f + 2 * u]
    coef = [6 * m, b, c]
    first = sum(x * y for x, y in zip(z, coef))
    second = sum(x * x * y / 2 for x, y in zip(z, coef))
    zero(first + 2 * a * h * u)
    zero(second.subs(h, 0) - 10 * (f + 2 * u / 5) ** 2 - 2 * u**2 / 5)
    zero((2 * m * f + b * z[1]).subs(h, 0) + s.Rational(10, 3) * (f + 2 * u / 5))
    x = a - 2 * u / 5
    zero(-2 * (a * u - u * u / 5) / 5 - (x * x - a * a) / 2)
    zero(q * (x * w + 1) - x * q * w - q)
    zero(q * (x * v + n * q) - x * q * v - n * q * q)
    assert 2 * 8 + 5 - 100 < -35
    assert 2 * 8 + 5 - 1000 < -500
    assert 120 + 24 + 50 < 1500
    print("PASS varying angular constant, scaled oscillator and both Wronskians")


if __name__ == "__main__":
    long_cap.initial()
    long_cap.corrected()
    long_cap.pulse()
    long_cap.margins()
    bounded_cap.deficit()
    bounded_cap.equations()
    bounded_cap.period()
    long_margins()
    bounded_margins()
    forcing()
