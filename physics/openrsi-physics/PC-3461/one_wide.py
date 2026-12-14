"""Extra checks for the order-one interval with triple width. See ONE_WIDE.md."""

import argparse
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

import one_capture as capture
import one_comparison as comparison
import one_disk as disk
import sympy as sy

if not __debug__:
    raise RuntimeError("Enable assertions.")

b = F(5, 26)
m = F(7, 26)
cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
delta = F(".006") * b**2
loss = delta / (1 - delta)
shift = F(".00106")
H = F(".021")
rho = F(".068")


def annulus():
    a = [F(0)]
    for j, i, row in disk.jets(capture.d):
        if j == 0:
            a.append(
                sum(abs(x) * capture.up(F(3) ** (2 * i - k)) for k, x in enumerate(row))
            )
    assert len(a) == 35
    for r in (F(".075"), F(".25")):
        assert F(".746") ** 2 / (4 * F("12.8")) - F("3.84") * r * r + r**3 * capture.ev(
            a[3:], r
        ) < -F(".007")
    print("PASS outer angular exclusion .075 through .25", flush=True)


def curvature():
    d = 59
    eps = F(".0023")
    rows = [[], []]
    for flag, k, row in disk.jets(d):
        if flag in (0, 1):
            rows[flag].append(row)
    for flag, seq in enumerate(rows):
        assert len(seq) == d
        c = [
            sum(abs(a) * disk.root(3) ** i * 3 ** (k - i) for i, a in enumerate(row))
            for k, row in enumerate(seq, 1)
        ]
        bound = F(1 if flag else 1000001)
        price = sum(a * disk.R**i for i, a in enumerate(c, 1))
        assert price + (F(".28") if flag else 10**6) < bound
        drift = 2 * bound * ((rho + eps) / disk.R) ** (d + 1) / eps**2 + sum(
            i * (i - 1) * a * rho ** (i - 2) for i, a in enumerate(c, 1) if i >= 3
        )
        if flag:
            assert seq[0][1] == -2 * disk.frac(disk.q) / 3
            assert drift + 2 * c[1] < F(".45")
            assert abs(seq[0][1]) * disk.low(3) - F(".45") * rho > F(".89")
            assert F(".45") * (F(".746") + 36 * rho) < 5 * F(".89")
        else:
            t = -3 * seq[1][2]
            z = -9 * seq[1][0]
            assert t > F("3.84") and z - t > F("12.8")
            assert drift < 2 and 2 * t - drift > 5 and 2 * z + drift < 36
            for y in (rho, F(".075")):
                err = sum(a * y**i for i, a in enumerate(c, 1) if i >= 3) + bound * (
                    y / disk.R
                ) ** (d + 1)
                assert F(".746") ** 2 / (4 * F("12.8")) - F("3.84") * y * y + err < -F(
                    ".006"
                )
    print(
        "PASS degree-59 annulus, Hessian, slope gradient and extrema on radius .068",
        flush=True,
    )


def real_capture():
    n = capture.N
    v = capture.upper(F("1.08") * n / (1 - F("3.05") * n - F("2.21") * H))
    u = F(".408") * n * capture.root(1 + v * v)
    assert 0 < v < F(".82") and u < 1 and n / (1 - u) < capture.L
    capture.boxes(n, H, u, v, capture.L)
    previous = capture.H, capture.V, capture.U
    try:
        capture.H, capture.V, capture.U = H, v, u
        capture.comparison()
    finally:
        capture.H, capture.V, capture.U = previous
    annulus()


def positive(expr, x):
    p = sy.Poly(expr, x)
    assert p.eval(0) > 0 and p.count_roots(-1, 1) == 0


def entropy(upper, a, B, N):
    s = 3 * cb * b**2 * (upper + shift)
    U = 3 * b * upper + disk.root(F(96, 11) * s)
    assert U < 1 and (1 - U / 128) ** (-128) < a
    t = sy.Symbol("t")
    Y = B + t
    assert B**2 > a and B > 1
    p = sy.Poly(B * (Y**2 - a) ** 2 - 3 * a * a * (Y - 1) ** 2 * t, t)
    assert p.eval(0) > 0 and p.count_roots(0, sy.oo) == 0
    assert B * cb * (upper + shift) < N * N
    return s


def estimates():
    assert (
        disk.frac(disk.seed) * (1 - delta) == F(5021146473, 130516915360) > F(".03847")
    )
    a = 2 * m / (3 * (1 - m)) + 2 * m / (3 * (1 - 2 * m))
    assert (1 + F(".34") * delta) ** 3 * (1 - delta) > 1
    assert F(".796") ** 2 < a < 1
    v = F(32, 3) / F("3.1415") ** 2 - 1
    assert (1 - b) / b * (
        (1 - a) * v / F("1.796") ** 2 + F(".34") * delta / (1 - a)
    ) < F(".04")
    assert 4 * loss * m / (3 * cb * b * 2 * (1 - 2 * m)) < F(".001")
    assert F("1.001") * loss < 3 * cb * b * b * shift
    assert 20 * loss < F(".0045")
    h0 = F(".0232")
    assert 16 * loss < F(".0015") + 3 * b * (h0 - F(".0196"))
    with TemporaryDirectory() as work:
        alg = comparison.algebra(Path(work), 3, comparison.CUTS[5:])
        j, x = alg["jj"], alg["x"]
        positive(j - F("3.5"), x)
        positive(16 - j, x)
        positive(F("3.52") + F("14.4") * x * x - j, x)
    N = F(".228")
    S = entropy(h0, F("1.253"), F("1.125"), N)
    X2 = (1 + F(1, 26) + (1 - b) * (h0 + N / 2) / F(".8")) / 3
    assert F("3.52") + F("14.4") * X2 + F("6.25") * disk.root(2 * S) < 10
    assert 10 * loss < F(".0015") + 3 * b * (H - F(".0196"))
    entropy(H, F("1.24"), F("1.12"), capture.N)
    print("PASS phase, both mean tests, entropy and phase moment", flush=True)


def low_phase(jobs):
    raw = (comparison.ROOT / "one_comparison_coefficients.txt").read_bytes()
    assert comparison.hashlib.sha256(raw).hexdigest() == comparison.DIGEST
    rows = raw.decode("ascii").strip().split("\n\n")
    assert len(rows) == 10
    with TemporaryDirectory() as directory:
        work = Path(directory)
        alg = comparison.algebra(work, 0, comparison.CUTS[:6])
        channel = alg["channel"]
        diagonals = 0

        def modified(i, j, data, weight, phase, z):
            nonlocal diagonals
            poly, tail = channel(i, j, data, weight, phase, z)
            if i == j:
                diagonals += 1
                poly -= weight * sy.Rational(3, 1000)
            return poly, tail

        alg["data"].__globals__["channel"] = modified
        data = [[alg["R"](int(z), 10**8) for z in row.split()] for row in rows[:5]]
        assert len(data) == 5 and all(len(v) == 51 for v in data)
        alg["params"](work / "parameters.inc")
        alg["generate"](work / "matrix.inc", data)
        assert diagonals == 20
        comparison.build(work)
        n = comparison.replay(work, 10, jobs)
    print("PASS low phase, correction .0045, total visits", n, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    assert 1 <= args.jobs <= 256
    estimates()
    low_phase(args.jobs)
    curvature()
    real_capture()
