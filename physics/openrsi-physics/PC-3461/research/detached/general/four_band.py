"""Order-four angular exclusion and disk. See four_band.md."""

from fractions import Fraction as D
from functools import lru_cache
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import even_attachment as entropy
import tilt_direct as tilt
from all_attachment import bounds, k, low, norm, sqrt, up
from angular_orders import seed
from detach_finite import replace, source
from even_disk_jets import jets
from one_disk import A, X, Q, mean, p, scale

if not __debug__:
    raise RuntimeError("Enable assertions.")
ctx.prec = 180

b = D(1, 16)
q = 1 - b
m = q / 3
cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
width = D(1, 200)
schedule = (width, 220, 4, 28, D(15, 1024), D(5, 4))
R, H, V, B = map(D, (".134", ".040", ".36", ".035"))
outer, inner = D(".117"), D(".042")
h_real, v_real, x_real = D(".0058"), D(".406"), D(".057")


def matrices():
    # Keep the original phase and drift boxes for the global calculation.
    _, _, d0, _, _, _ = schedule
    s = source(4)
    for letter, mult in zip("glj", (3, 2, 1)):
        s = replace(
            s,
            f"{letter} = {letter} - 0x1p-20;",
            f"{letter} = {letter} - {entropy.dyadic(mult*d0)};",
        )
    s = replace(
        s,
        '#include "matrix.inc"',
        '#ifdef __clang__\n__attribute__((optnone))\n#endif\n#include "matrix.inc"',
    )
    print("Global interval source", sha256(s.encode()).hexdigest(), flush=True)
    old = entropy.data[4]
    try:
        entropy.data[4] = schedule
        with TemporaryDirectory(prefix="pc3461-four-") as tmp:
            work = Path(tmp)
            entropy.algebra(work, 4)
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
            entropy.matrix(work, 4)
    finally:
        entropy.data[4] = old


def capture():
    # Scalar hypotheses of ALL_ATTACHMENT §6 for the wider angular strip.
    w, C, d0, d1, phase, drift = schedule
    eps = w * b**2
    beta = 2 - 4 * m
    a = 1 - b * cb
    assert seed(4) == 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert seed(4) * (1 - eps) > D(26, 625)
    assert (1 - eps / 2) ** 3 < 1 - eps and 1 + a < 2 - eps
    var = D(32, 3) / D("3.14") ** 2 - 1
    assert 1 + 3 * m / b * ((1 - a) * var / (1 + low(a)) ** 2 + eps / (1 - a)) < D(
        "1.06"
    )
    assert (1 - D("5.1") * b / 8) ** (-8) < D("1.5")
    assert (1 + 4 * m * b / beta * w / (3 * cb * (1 - eps))) / (1 - eps) < D("1.001")
    assert 1 / (1 - eps) < D("1.001") * C / d1
    a0 = D("1.001") * C * w / d0
    Y0 = sqrt(5 * a0 / 12)
    gap = q * (a0 / (3 * cb) + Y0 / low(3))
    xi = sqrt((1 + gap) / (1 - gap))
    assert b * gap < phase
    assert (xi - 1) * (xi + D(11, 7)) + q * Y0 / (low(3) * (1 - gap)) < drift

    # Normalization, rough bounds on the real complement and projections.
    a1 = a0 * d0 / d1
    Y = sqrt(5 * a1 / 12)
    assert a1 / (3 * cb) < h_real
    price = 1 - D("3.5") * Y - D("4.13") * h_real
    assert price > 0 and D("1.666") * Y < price * v_real
    den = 1 - D(".2") * Y * norm(1, v_real)
    assert den > 0
    assert (
        Y * (D("1.389") * Y + (D("4.48") * Y + D("4.13") * h_real) * v_real)
        < x_real * den
    )
    projection = 1 + b * Y * sqrt(18)
    assert projection * a1 < 3 * outer**2
    assert projection * D("1.001") * w < 3 * inner**2
    print(
        "PASS entropy margins, normalization, radius reductions",
        outer,
        inner,
        flush=True,
    )


@lru_cache(None)
def nu(i):
    if i == 1:
        return -Q(15, 16) * X / 3
    assert i >= 2
    return 2 * Q(15, 16) * A * p(i, 2) * factorial(i - 2) / factorial(i + 2)


def ball(x):
    return arb(x.numerator) / x.denominator


@lru_cache(None)
def coefficients(i, j, a):
    """Exact rational Legendre entries multiplied by certified square roots."""
    if i + j < a or j + a < i or i + a < j or (i + j + a) % 2:
        return (arb(0),) * 3
    mul = scale(j, 0) * scale(a, 3)
    if i == 2:
        t = -2 * mean(A**3 * p(2, 2) * nu(j).derivative() * p(a, 3)) / 50
        return arb(0), arb(t) * ball(mul * scale(2, 2) * 6300).sqrt(), arb(0)
    c = i * (i + 1) - 6
    mul *= scale(i, 3)
    raw = mean(
        A**3
        * (
            (c * nu(j) - Q(50, 16) * p(j, 0)) * p(i, 3)
            - 2 * c * nu(j).derivative() * p(i, 2)
        )
        * p(a, 3)
    )
    if i == 7:
        return arb(0), arb(0), arb(-raw / 50) * ball(mul).sqrt()
    f = raw / (50 - c)
    t = f + mean(A**3 * p(i, 3) * p(j, 0) * p(a, 3)) / 16
    return (
        arb(f) * ball(mul).sqrt(),
        arb(t) * ball(mul * D(151200 * factorial(i - 3), factorial(i + 3))).sqrt(),
        arb(0),
    )


def columns():
    assert tuple(t * 7 for t in bounds(7)[1:5]) == tuple(
        map(D, ("3.5", "4.13", "4.48", "4.13"))
    )
    assert bounds(7)[5:7] == (D(".8"), D(".2"))
    goals = {
        -1: ("1.666", "1.389"),
        0: (".804", ".776"),
        1: ("1.270", "1.692"),
        7: (".507", ".476"),
    }
    d = 37 * 38 - 6
    for z in (0, 1):

        def entry(i, j, a):
            return coefficients(i, j, a)[z]

        for j, target in goals.items():
            u = arb_mat(
                [
                    (
                        [entry(i, j, a) for a in range(3, 37 + j) if a != 7]
                        if j > 0
                        else [entry(i, h, 7) for h in range(2 + j, 44)]
                    )
                    for i in range(2, 37)
                ]
            )
            y = u * u.transpose()
            for _ in range(6):
                y = y * y
            trace = sum(y[i, i] for i in range(y.nrows()))
            if j <= 0:
                S = arb("7.5").sqrt()
                a = 2 * ball(q) * S / arb(30 * 31 * (30 * 31 - 2)).sqrt()
            else:
                S = arb(2 * j + 1).sqrt()
                a = (
                    ball(q) / arb(3).sqrt()
                    if j == 1
                    else 2 * ball(q) * S / arb(2 * 3024).sqrt()
                )
            gamma = (
                (arb(151200) * factorial(34) / factorial(40)).sqrt() if z else arb(1)
            )
            tail = (
                gamma
                * (
                    d * a
                    + 4 * ball(q) * arb(d).sqrt() / arb(3).sqrt()
                    + ball(b) * (d if z else 50) * S
                )
                / (d - 50)
            )
            goal = arb(target[z])
            assert tail < goal and trace < (goal**2 - tail**2) ** 64

        # Fixed-vector pair on the linear part of E.
        first, last, mixed = [
            arb(a[z]) for a in [("1.467", "1.192"), (".193", ".580"), (".470", ".328")]
        ]
        assert sum(entry(i, 1, 7) ** 2 for i in range(2, 15)) < first**2
        assert sum(entry(i, 7, 7) ** 2 for i in range(2, 15)) < last**2
        assert (
            2 * abs(sum(entry(i, 1, 7) * entry(i, 7, 7) for i in range(2, 15))) < mixed
        )

    for j, target in [(1, ".398"), (7, ".063")]:
        assert coefficients(7, j, 7)[2] == 0
        assert (
            sum(coefficients(7, j, a)[2] ** 2 for a in range(3, 15) if a != 7)
            < arb(target) ** 2
        )
    assert sum(coefficients(7, j, 7)[2] ** 2 for j in range(2, 15)) < arb(".354") ** 2
    print("PASS Legendre bounds through output 36 and the infinite tails", flush=True)


def charts():
    def verify_segment(i, count):
        # Overlap all parameter pieces strictly, even on the outer circle.
        extra = D(".000001")
        S = R * sqrt(1 - D(i, count) ** 2) + extra
        Z = R * D(i + 1, count) + extra
        radius = R + extra
        a = sqrt((D("1.467") * S) ** 2 + D(".470") * S * Z + (D(".193") * Z) ** 2)
        c = sqrt((D("1.192") * S) ** 2 + D(".328") * S * Z + (D(".580") * Z) ** 2)

        def step(v, x, real=False):
            h = D(".354") * x + (D(".398") * S + D(".063") * Z + D(".8") * x) * v
            if real:
                h = min(h, h_real)
            delta = 1 - D(".20") * norm(radius, x) * norm(1, v)
            assert delta > 0
            f = (
                a
                + D(".804") * x
                + (D("1.27") * S + D(".507") * Z + D("3.50") * x + D("4.13") * h) * v
            )
            t = (
                c
                + D(".776") * x
                + (D("1.692") * S + D(".476") * Z + D("4.48") * x + D("4.13") * h) * v
            )
            return up(f), up(Z * t / delta), up(h)

        v, x = v_real, x_real
        for _ in range(20):
            v, x, _ = step(v, x, True)
        v0, x0 = v, x
        for _ in range(60):
            v, x, _ = step(v, x)
        # Search only. The next strict inequalities prove the enclosure.
        v, x = v + D(".0001"), x + D(".00001")
        f, t, h = step(v, x)
        assert v0 < v <= V and x0 < x <= B, (i, v0, x0, v, x)
        assert f < v and t < x and h < H, (i, v, x, f, t, h)

    for i in range(64):
        verify_segment(i, 64)
    print("PASS 64 overlapping complex charts and real capture", flush=True)


def conserved():
    radius, gb, gq, gm, n, j = R, b, q, m, 4, 7
    N = norm(R, B)
    DEN = 1 - D(".2") * N * norm(1, V)
    P = gq * (H + N / low(3))
    assert P < 1 and 2 * P / (1 - P) < 1 and DEN > 0
    M = D(".45") / gb
    x3 = k(j) * radius * (V + gb * M * norm(1, V)) / DEN
    assert H + sqrt(18) * radius + sqrt(5) * B + x3 / low(80) < M
    d3 = k(j) * radius * (1 + gb * M) * norm(1, V) / DEN
    gp = gm * (1 + gb * M)
    inv = 1 / (gm * (1 - gb * M))
    d1 = sqrt(6 * N**2 + d3 * d3 / 60)
    d2 = sqrt(24 * N**2 + d3 * d3 / 6)
    u, v, t = [
        3 * gm * gb * val / low(D(".75") ** i) for i, val in enumerate((d1, d2, d3), 1)
    ]
    a = gb * (1 + P)
    y = gb * (1 + 4 * gq * norm(H, N))
    h = 2 * gb * (1 + gq * M)
    p = y * u + a * v + a * u * u * inv + 2 * gp * (1 + gp)
    dp = (
        h * u
        + 2 * y * v
        + a * t
        + y * u * u * inv
        + 2 * a * u * v * inv
        + a * u**3 * inv**2
        + 2 * u * (1 + 2 * gp)
    )
    U = u * inv
    cap = (
        gp
        * (
            y * (2 * U * p * p + p * dp)
            + a * (U * U * p * p + U * p * dp + dp * dp)
            + (4 + 6 * gp) * p * p
        )
        + p**3
    )
    assert (cap / seed(n) + 1) / gb**2 < 200000
    print("PASS sup bound and angular price 200000", flush=True)


def curvature():
    degree = 28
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
                assert -17 < ss < -4 and -17 < zz < -4
                for val in (4, 17):
                    assert (ss + val) * (zz + val) > 45 * sz**2 / 4
            else:
                assert f == 2 and ss < -D(".1") and zz < -D(".1")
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
    powers = (30, 29, 30)
    major = (200001, 2, H + prices[2])
    for f, row in enumerate(norms):
        assert set(row) == set(range(1 if f == 1 else 2, degree + 1, 2))
        assert sum(x * R**i for i, x in row.items()) < prices[f]

    def error(f, t):
        return (
            sum(x * t ** (i - 2) for i, x in norms[f].items() if i >= 3)
            + major[f] * (t / R) ** powers[f] / t**2
        )

    assert inner + margin < outer < R
    assert error(2, outer) < D(".08")
    assert error(0, inner) < D(".1")
    assert D("3.9") * inner**2 > width
    for f, (ss, sz, zz) in enumerate(hess):
        tail = 2 * major[f] * ((inner + margin) / R) ** powers[f] / margin**2
        drift = max(ss, zz) + sz + tail
        assert drift < D(".4"), (f, float(drift))
    # The slope winding check from EVEN_DISK §4.
    assert 1 - D(".4") * inner > D(".98")
    assert 7 / (35 * inner) > D(".4") / D(".98")
    print(
        "PASS 29 rational rays, negative mean, angular and slope Hessians", flush=True
    )

    old = tilt.CASES[4]
    try:
        tilt.CASES[4] = (str(R), str(inner), str(margin), degree)
        reg, ext = tilt.direction(4, polys, False)
        zz, g = tilt.direction(4, polys, True)
        assert zz > -60 and zz < -20 and g == 0
        assert reg > arb(".594") and ext > arb(".288")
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
    columns()
    charts()
    conserved()
    matrices()
    curvature()
    print("PASS order four K >=", seed(4) * (1 - width * b**2))
