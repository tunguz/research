"""Order-four complete upper strip by real residual comparison. See four_capture.md."""

from fractions import Fraction as D
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from runpy import run_path
from hashlib import sha256

import sympy as sp
import four_band as band
from four_band import b, q, m, cb, low, norm, sqrt, up, seed, entropy, tilt, arb
from detach_finite import source, replace
from even_disk_jets import jets, rfrom, frac
from odd_maximum import A, X, P, Q, mean, solve_polynomial, ZERO, ONE

if not __debug__:
    raise RuntimeError("Assertions required")

width = D(1, 64)
Y = D(".184")
H = D(".014")
Z = D(".075")
inner = D(".062")
N = 16


def all_phase(work, d, drift):
    s = source(4)
    for letter, r in zip("glj", (3, 2, 1)):
        s = replace(
            s,
            f"{letter} = {letter} - 0x1p-20;",
            f"{letter} = {letter} - {entropy.dyadic(r * d)};",
        )
    s = replace(
        s,
        '#include "matrix.inc"',
        '#ifdef __clang__\n__attribute__((optnone))\n#endif\n#include "matrix.inc"',
    )
    if drift != 10:
        s = replace(
            s,
            "I(-width, 0.), I(0., width)",
            f"I(-{entropy.dyadic(drift)}, 0.), I(0., {entropy.dyadic(drift)})",
        )
    print(
        "Retained",
        d,
        "drift",
        drift,
        "digest",
        sha256(s.encode()).hexdigest(),
        flush=True,
    )
    (work / "proof.cpp").write_text(s)
    run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "proof.cpp",
            "-o",
            "check",
        ],
        cwd=work,
        check=True,
    )
    run([str(work / "check")], cwd=work, check=True)


def positive(p, x, start=-1, stop=1):
    a = sp.Poly(p, x)
    assert a.eval(start) > 0 and a.count_roots(start, stop) == 0


def matrices():
    old = entropy.data[4]
    try:
        entropy.data[4] = (width, 220, 4, 28, D(19, 1024), D(3, 2))
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            entropy.algebra(work, 4)
            algebra = run_path(str(work / "algebra.py"))
            x, j = algebra["x"], algebra["jj"]
            avg = sp.Rational(440, 3)
            assert sp.integrate(j, (x, -1, 1)) == 2 * avg
            r = sp.cancel(sp.integrate(j - avg, x) / (1 - x * x))
            assert sp.expand((r * (1 - x * x)).subs(x, -1)) == 0
            for sign in [-1, 1]:
                positive(sp.Rational(361, 10) + sign * r, x)
                positive(73 + sign * (j - avg), x)
            all_phase(work, 4, 10)
            all_phase(work, 8, 3)
            entropy.matrix(work, 4)
    finally:
        entropy.data[4] = old


def capture():
    eps = b * b * width
    beta = 2 - 4 * m
    a = 1 - b * cb
    assert seed(4) * (1 - eps) > D(26, 625)
    assert (1 - eps / 2) ** 3 < 1 - eps and 1 + a < 2 - eps
    var = D(32, 3) / D("3.14") ** 2 - 1
    assert 1 + 3 * m / b * ((1 - a) * var / (1 + low(a)) ** 2 + eps / (1 - a)) < D(
        "1.06"
    )
    assert (1 - D("5.1") * b / 8) ** (-8) < D("1.5")
    assert (1 + 4 * m * b / beta * width / (3 * cb * (1 - eps))) / (1 - eps) < D(
        "1.001"
    )

    def phase(d, price):
        S = D("1.001") * price * width / d
        assert S >= width / (1 - eps)
        y = sqrt(5 * S / 12)
        D0 = q * (S / (3 * cb) + y / low(3))
        xi = sqrt((1 + D0) / (1 - D0))
        drift = (xi - 1) * (xi + D(11, 7)) + q * y / (low(3) * (1 - D0))
        return S, b * D0, drift

    assert phase(4, 220)[2] < 3
    _, gap, drift = phase(8, 220)
    assert gap < D(19, 1024) and drift < D(3, 2)
    for C, C1 in [(220, 170), (170, 167)]:
        S, _, drift = phase(28, C)
        shifted = S + width / (1 - eps) * 4 * m * b * S / (3 * cb * beta)
        assert 2 * D("2.001") * shifted < D("4.01") * S
        correction = 73 * sqrt(D("4.01") * S) * b
        assert (D(440, 3) * D("1.001") + D("36.1") * drift + correction) / (
            1 - eps
        ) < D("1.001") * C1
    S = phase(28, 167)[0]
    assert S / (3 * cb) < H
    assert (1 - b * sqrt(35 * S) / 8) ** -8 < D("1.13")
    x = sp.Symbol("x")
    aa = sp.Rational(113, 100)
    bb = sp.Rational(107, 100)
    assert bb**2 > aa
    positive(bb * (x**2 - aa) ** 2 - 3 * aa**2 * (x - 1) ** 2 * (x - bb), x, bb, sp.oo)
    assert D("1.07") * S < 3 * Y**2
    assert D("1.07") * D("1.001") * width < 3 * Z**2
    print("PASS averaged price 167, warp norm < .184, mean modulus < .014", flush=True)


def trial(t):
    """Finite Taylor polynomials in the unnormalized coordinates (t,1) along a ray."""
    p = P.legendre_p(7)
    w0 = p.derivative().derivative().derivative()
    E = [ZERO]
    W = [w0]
    D0 = [ZERO]
    for n in range(1, N + 1):
        d = W[n - 1] + sum((E[i] * W[n - 1 - i] / 16 for i in range(1, n)), ZERO)
        u = d.integral().integral().integral()
        u0 = (
            -(
                W[n - 1][1]
                + sum(
                    D0[i][0] * W[n - 1 - i][1] + 3 * D0[i][1] * W[n - 1 - i][0]
                    for i in range(1, n)
                )
            )
            / 50
        )
        u += X**2 * u0 / 2
        u = u - mean(u) + X * ((t if n == 1 else 0) - 3 * mean(X * u))
        E.append(u)
        D0.append(rfrom(u, Q(15, 16)))
        src = sum(
            (
                D0[i] * W[n - i].derivative().derivative()
                + 4 * D0[i].derivative() * W[n - i].derivative()
                + Q(35, 4) * E[i] * W[n - i]
                for i in range(1, n + 1)
            ),
            ZERO,
        )
        w, shift = solve_polynomial(-src, 4, 8, A**3, w0)
        E[n] += shift / 50
        D0[n] -= A * shift * Q(15, 800)
        corr = sum((E[i] * W[n - i] for i in range(1, n + 1)), ZERO)
        w -= w0 * mean(A**3 * w0 * corr) / (16 * mean(A**3 * w0 * w0))
        W.append(w)
        # Check the two equations directly, as polynomial identities.
        assert E[n].derivative().derivative().derivative() == d
        assert mean(X * E[n]) == (Q(t, 3) if n == 1 else 0)
        assert mean(p * E[n]) == (Q(1, 15) if n == 1 else 0)
        assert mean(A**3 * w0 * (w + corr / 16)) == 0
        r = n
        mode = A * w.derivative().derivative() - 8 * X * w.derivative() + 44 * w
        extra = sum(
            (
                D0[i] * W[r - i].derivative().derivative()
                + 4 * D0[i].derivative() * W[r - i].derivative()
                + Q(35, 4) * E[i] * W[r - i]
                for i in range(1, r + 1)
            ),
            ZERO,
        )
        assert mode + extra == ZERO
        r = n - 1
        assert (
            sum(
                (
                    D0[i] * W[r - i].derivative() + 3 * D0[i].derivative() * W[r - i]
                    for i in range(1, r + 1)
                ),
                ZERO,
            )
            + A * W[r].derivative()
            + 3 * A.derivative() * W[r]
            + 50 * E[n].derivative().derivative()
            == ZERO
        )
    return E, W


def residual():
    values = [trial(i) for i in range(N + 1)]

    def row(k, n):
        out = [ZERO] * (n + 1)
        basis = ONE
        for j in range(n + 1):
            t = (
                values[j][k][n] - sum((Q(j**i) * p for i, p in enumerate(out)), ZERO)
            ) / basis(j)
            for i in range(j + 1):
                out[i] += t * basis[i]
            basis *= X - j
        for j, v in enumerate(values):
            assert v[k][n] == sum((Q(j**i) * p for i, p in enumerate(out)), ZERO)
        return out

    def sums(k):
        p = values[0][1][0] if k else ONE
        weight = A**3 if k else ONE
        mass = mean(weight * p * p)
        for n in range(N + 1):
            rad = mu = 0
            for i, f in enumerate(row(k, n)):
                scale = D(3**i * 15 ** (n - i), comb(n, i))
                rad += scale * frac(mean(f * f * weight) / mass)
                mu += scale * frac((mean(p * f * weight) / mass) ** 2)
            yield sqrt(rad), sqrt(mu)

    e, h = list(zip(*sums(0)))
    w, c = list(zip(*sums(1)))

    def total(row, k=2):
        return sum(row[i] * Y**i for i in range(k, N + 1))

    assert D("3.5") ** 2 + D("4.13") ** 2 < 6**2
    assert D("4.48") ** 2 + D("4.13") ** 2 < 7**2
    assert total(c) < D(".002")
    assert total(e) < D(".039")
    assert total(w) < D(".047")
    assert c[1] == h[1] == D("1e-12")  # Upper square root at exactly zero.
    assert all(
        mean(v[0][1]) == 0 and mean(A**3 * v[1][0] * v[1][1]) == 0 for v in values
    )
    assert total(h, 3) < D(".01") * Y**2
    a = sum(
        e[i] * w[j] * Y ** (i + j)
        for i in range(N + 1)
        for j in range(N + 1)
        if i + j > N
    )
    d = sum(
        e[i] * w[j] * Y ** (i + j + 1)
        for i in range(N + 1)
        for j in range(N + 1)
        if i + j + 1 > N
    )
    assert 6 * a < D("1e-7") and 7 * d < D("1e-7"), (float(a), float(d))
    print(
        "PASS real Taylor polynomial and four residuals",
        float(6 * a),
        float(7 * d),
        flush=True,
    )


def stability():
    C, D0, r, B = D("1.002"), D(".998"), D(".047"), D(".039")
    residual = D("1e-7")
    m0 = 1 - D("3.5") * Y - D("4.13") * H
    assert m0 > 0
    v0 = up(D("1.666") * Y / m0)
    bound = 0

    def box(s, z, w):
        nonlocal bound
        a, c = s + w, z + w
        square = Y**2 - s * s - z * z
        if square < 0:
            return 0
        x, v = sqrt(square), v0
        F = sqrt((D("1.467") * a) ** 2 + D(".47") * a * c + (D(".193") * c) ** 2)
        T = sqrt((D("1.192") * a) ** 2 + D(".328") * a * c + (D(".58") * c) ** 2)
        for _ in range(20):
            n = min(Y, sqrt(x * x + a * a + c * c))
            den = 1 - D(".2") * n * norm(1, v)
            f = (
                min(D("3.5") * Y, D("1.27") * a + D(".507") * c + D("3.5") * x)
                + D("4.13") * H
            )
            t = (
                min(D("4.48") * Y, D("1.692") * a + D(".476") * c + D("4.48") * x)
                + D("4.13") * H
            )
            q0 = min(D(".8") * Y, D(".398") * a + D(".063") * c + D(".8") * x)
            v = min(v, up(F + D(".804") * x + f * v))
            x = min(x, up(c * (T + D(".776") * x + t * v) / den))
        U = F + r
        assert den * D0 > D(".89")
        M = [
            [f, D(".804") * C + D("3.5") * U, D("4.13") * U],
            [
                (c * t + B * D(".2") * n) / (den * D0),
                (c * (D(".776") * C + D("4.48") * U) + B * D(".2") * norm(C, U))
                / (den * D0),
                c * D("4.13") * U / (den * D0),
            ],
            [q0 / D0, (D(".354") * C + D(".8") * U) / D0, D(0)],
        ]
        # Seek a positive vector y = 1 + My, eliminating the third row first.
        (j, k, l), (o, p, r0), (u, h, _) = M
        A1, B1, C1, D1 = 1 - j - l * u, k + l * h, o + r0 * u, 1 - p - r0 * h
        det = A1 * D1 - B1 * C1
        if det > 0 and A1 > 0 and D1 > 0:
            y1 = ((1 + l) * D1 + (1 + r0) * B1) / det
            y2 = ((1 + r0) * A1 + (1 + l) * C1) / det
            y = [y1, y2, 1 + u * y1 + h * y2]
            assert all(
                1 + sum(a * b for a, b in zip(y, row)) == c and c >= 1
                for row, c in zip(M, y)
            )
            if max(y) <= 200:
                bound = max(bound, max(y))
                return 1
        assert w > Y / 4096, (s, z, w, M)
        return sum(
            box(s + i * w / 2, z + j * w / 2, w / 2) for i in [0, 1] for j in [0, 1]
        )

    n = box(D(0), D(0), Y)
    err = 2 * residual * 200
    assert err < D(".09") * Z**2
    assert B + err < band.x_real
    assert (D("1.666") * Z + r + err) / D0 < band.v_real
    assert D(".234") * Z**2 + err < band.h_real
    print("PASS stability boxes", n, "max positive weight", float(bound), flush=True)


def curvature():
    degree = 36
    R = band.R
    margin = D(".003")
    data = list(jets(4, degree))
    norms = [{}, {}, {}]
    # Tilt's three inputs are Phi through degree two, h and I=s/sqrt(3).
    polys = [(0, 1, tilt.ZERO), (2, 1, tilt.X / 3)]
    hess = [[D(0), D(0), D(0)] for _ in range(2)]
    for f, i, row in data:
        if f == 2 or (f == 0 and i == 2):
            pp = sum(
                (Q(x.numerator, x.denominator) * tilt.X**j for j, x in enumerate(row)),
                tilt.ZERO,
            )
            polys.append((int(f == 2), i, pp))
        if i == 1:
            assert f == 1 and row[0] == 0 and row[1] == -2 * q / 3
            assert low(3) * abs(row[1]) > 1
        if i == 2:
            zz, sz, ss = 15 * row[0], row[1], 3 * row[2]
            if f == 0:
                assert -17 < ss < -D("4.35") and -17 < zz < -D("4.35")
                for val in (D("4.35"), 17):
                    assert (ss + val) * (zz + val) > 45 * sz**2 / 4
            else:
                assert (
                    f == 2 and -D(".224") < ss < -D(".1") and -D(".224") < zz < -D(".1")
                ), (float(ss), float(zz))
                assert (ss + D(".224")) * (zz + D(".224")) > 45 * sz**2 / 4
                assert (ss + D(".1")) * (zz + D(".1")) > 45 * sz**2 / 4
        coeff = [abs(x) * sqrt(3**j * 15 ** (i - j)) for j, x in enumerate(row)]
        norms[f][i] = sum(coeff)
        if i >= 3 and f != 2:
            for j, x in enumerate(coeff):
                z = i - j
                for l, cost in enumerate((j * (j - 1), j * z, z * (z - 1))):
                    if cost == 0:
                        continue
                    # Both powers positive after differentiation gives |sz| <= r^2/2.
                    mixed = j > 2 - l and z > l
                    hess[f][l] += x * cost * inner ** (i - 2) / (2 if mixed else 1)

    prices = (D(1), D(1), D(".007"))
    powers = (38, 37, 38)
    major = (200001, 2, band.H + prices[2])
    for f, row in enumerate(norms):
        assert set(row) == set(range(1 if f == 1 else 2, degree + 1, 2))
        assert sum(x * R**i for i, x in row.items()) < prices[f]

    def error(f, t):
        return (
            sum(x * t ** (i - 2) for i, x in norms[f].items() if i >= 3)
            + major[f] * (t / R) ** powers[f] / t**2
        )

    assert inner + margin < Z < R
    assert error(2, Z) < D(".08")
    assert error(0, Z) < D(".19"), float(error(0, Z))
    assert D("4.16") * inner**2 > width
    for f, (ss, sz, zz) in enumerate(hess):
        tail = 2 * major[f] * ((inner + margin) / R) ** powers[f] / margin**2
        drift = max(ss, zz) + sz + tail
        assert drift < D(".8"), (f, float(drift))
    # The slope winding check from EVEN_DISK §4.
    assert 2 * q / sqrt(3) - D(".8") * inner > D(".98")
    assert 7 / (35 * inner) > D(".8") / D(".98")
    print(
        "PASS 37 rational rays, negative mean, angular and slope Hessians", flush=True
    )

    old = tilt.CASES[4]
    try:
        tilt.CASES[4] = (str(R), str(inner), str(margin), degree)
        reg, ext = tilt.direction(4, polys, False)
        zz, g = tilt.direction(4, polys, True)
        # tilt.direction uses a .4 drift for Phi. Add .4/.98 rounded upward.
        extra = arb("0 +/- 0.41")
        zz += extra
        reg += extra / 256
        ext += extra / 256
        assert zz > -60 and zz < -20 and g == 0
        assert reg > arb(".58") and ext > arb(".27")
        print(
            "PASS modified comparison Jss, extended Jss lower bounds",
            reg.lower().str(7),
            ext.lower().str(7),
            "Jzz/b² enclosure",
            zz.str(7),
            flush=True,
        )
    finally:
        tilt.CASES[4] = old


if __name__ == "__main__":
    capture()
    band.columns()
    band.charts()
    band.conserved()
    residual()
    stability()
    matrices()
    curvature()
    print("PASS order four K >=", seed(4) * (1 - width * b**2))
