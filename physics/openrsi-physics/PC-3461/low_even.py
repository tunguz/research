"""Rigorous even transition bands at n = 0, 2, 4, 6. See LOW_EVEN.md.

Default replay runs the interval checks. --bounds-only omits those checks.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
from math import factorial
from detach_finite import source as base_source, checked, replace
from fractions import Fraction as Q
from odd_extend_bounds import root, low, up, basis
from odd_extend_jets import hessian

R, rho = Q(".005"), Q(".001")
delta, Pm = Q(".30"), Q(".25")
F, U, Fmax, Umax, Z, v, j, g, gd, kap, V = map(
    Q,
    ("1.22", "3.6", "3.5", "4.8", "9", "4", "6", "1.2", ".9", "2", "9"),
)


WIDTH = Q(1, 10**8)
# Fraction of 3R(f) + 2R(v) + R(zeta) retained, upper bound on j_*.
RETAIN = {0: (Q(1, 32), 5), 2: (Q(1, 2), 60), 4: (Q(2), 400), 6: (Q(8), 900)}


def source(n):
    s = base_source(n)
    weight, bound = RETAIN[n]
    # Every replacement literal is exactly representable in binary64.
    letters = "GLJ" if n == 0 else "glj"
    for letter, factor in zip(letters, [3, 2, 1]):
        literal = float(weight * factor)
        assert Q(literal) == weight * factor
        s = replace(
            s,
            f"{letter} = {letter} - 0x1p-20;",
            f"{letter} = {letter} - {literal.hex()};",
        )
    cutoff = float(bound - weight)
    assert Q(cutoff) == bound - weight
    return replace(s, f"{letter}.h < 10000", f"{letter}.h < {cutoff.hex()}")


def replay(n, jobs):
    print("Order", n, "source", sha256(source(n).encode()).hexdigest(), flush=True)
    with TemporaryDirectory(prefix="pc3461-low-even-") as tmp:
        work = Path(tmp)

        def invoke(*args):
            run(args, check=True, cwd=work)

        if n == 0:
            (work / "check.cpp").write_text(source(n))
            invoke(
                "c++",
                "-std=c++17",
                "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "check.cpp",
                "-o",
                "check",
            )
            invoke(str(work / "check"))
            return
        if n == 2:
            for suffix in (".py", ".cpp"):
                name = "verify_order_two" + suffix
                (work / name).write_text(
                    checked(name) if suffix == ".py" else source(n)
                )
            invoke(executable, "-B", "verify_order_two.py")
            return
        (work / "verify_order_higher.cpp").write_text(source(n))
        (work / "verify_order_higher.py").write_text(
            replace(
                checked("verify_order_higher.py"),
                "K = m**3 * L**2 * J",
                "K = m**3 * L**2 * J * (1 - R(1,10**9))",
            )
        )
        if n == 4:
            name = "order_4_coefficients.txt"
            (work / name).write_text(checked(name))
            invoke(executable, "-B", "verify_order_higher.py", "4")
        else:
            name = f"verify_maxima_{n}.txt"
            (work / name).write_text(checked(name))
            (work / "verify_maxima_orders.py").write_text(
                checked("verify_maxima_orders.py")
            )
            invoke(
                executable, "-B", "verify_maxima_orders.py", str(n), "--jobs", str(jobs)
            )


def chart(ell):
    lam = ell * (ell + 1)
    b = Q(10, 3 * lam - 8)
    al, be = (4 + 2 * b) / 3, (2 + 4 * b) / 3
    kn = Q("1.35")
    # The complementary gap estimate and its even diagonal improvement.
    p, c = basis.diagonal(ell)
    assert c * basis.integral(p) == 1
    assert c**2 * basis.integral(basis.square(p)) < kn**2
    S = sum(
        up((Q("1.9") if i <= 201 else Q("12.1")) / abs(lam - i * (i + 1)))
        for i in range(3, 401)
        if i != ell
    ) + Q(".044")
    assert Q(49, 108) < Q(".674") ** 2
    assert b * (3 * Fmax + 2 * Umax + kap) * root(ell) * R < 1
    h = up(1 / (1 - delta * R))
    er = up(1 / (1 - b * (3 * Fmax + 2 * Umax + kap) * root(ell) * R / 3))
    assert S < 1
    den = Q(".95") - V * R * S
    assert den > 0
    rem = b * er * Fmax * root(ell) * F * R / 2

    def phase_bound(z):
        return up(Q("1.05") * (1 - b) * h * (z + rem) + g * g * R)

    a = phase_bound(F)
    Ve = up(Q(35, 6) * phase_bound(Pm) + Q(35, 4) * g * g * R)
    tau = up(kn * (Ve + V**2 * R * S / den))
    assert tau * R < Q(ell, 10) and tau / (lam - Q(8, 3) - tau * R) < delta
    assert Q(2, 3) * (a + g * g * R) ** 2 < g * g and (a + g * g * R) ** 2 < 3 * gd * gd
    assert Q(35, 6) * a + Q(35, 4) * g * g * R < V and Q(22, 7) * g * R < Q(".1")
    tmax = up(1 / (1 - Q(22, 7) * g * R))
    td = up(g * tmax / low(2))
    N2 = up(er * (Q(2, 3) * F * Fmax + al * v * (Umax + 3 * Fmax)) / 2)
    B1 = up(
        h * (2 * delta * U + er * (2 * F * F + al * v * v + be * j * j) / 2) + gd * Z
    )
    B2 = up(
        h
        * (
            2 * delta * U / low(ell)
            + er
            * (
                2 * F * Fmax
                + al * v * (Umax + 3 * Fmax)
                + be * j * (3 * Fmax + 2 * Umax + kap)
            )
            / 2
        )
        + gd * Z / low(ell)
    )
    inv = Q(".674")
    U2 = inv * B1
    Us = inv * B2
    Uz = 2 * U2 + Q("3.5") * B1
    J = up(h * (N2 / low(ell) + lam * delta * F / ell) + g * F)
    r = up(h * al / (b * (lam - 2)))
    assert r < Q(".45")
    # Complement off degrees 0, 1 and ell, in units of R squared.
    F2 = up(r * (U2 + B2 / (2 * low(ell))) + J / 2)
    Fs = up(
        r * (Us + root(2 * ell + 1) * B2 / (lam - 2) + Q("1.3") * B2 / low(ell))
        + Q("1.3") * J
    )
    Fa = up(r * Q("1.18") * B2 / low(ell) + Q(".56") * J)
    for i in (ell - 1, ell + 1):
        assert i * (i + 1) < Q(".56") ** 2 * (lam - i * (i + 1)) ** 2
    cf = up(
        (delta / R + (1 + delta * R) * g * g * Q("1.28")) / (1 - b)
        + Q(".29") * F2
        + Q("1.28") * er * b * F * F / 2
    )
    e0 = b * lam / al
    assert 2 < e0 < 3
    uerr = up(b / al * (N2 * root(ell) + h * g * F * ell))
    assert 1 + (cf * cf + F2 * F2) * R**2 < F * F
    assert 1 + Q(1, ell) + (Fa * R) ** 2 < F * F
    assert root(2 + Q(4, ell)) + (cf / low(ell) + Fs) * R < Fmax
    assert root(e0**2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + uerr * R < U
    assert (root(3) * e0 + (e0 * cf + 2 * uerr) * R) / low(ell) + Us * R < Umax
    assert root(3) * (e0 + uerr * R) + Uz * R < Z
    assert root(9 + ((3 - e0) * cf * R) ** 2 + (3 * F2 * R) ** 2) + (uerr + U2) * R < v
    assert (
        root(9 + ((2 * e0 - 3) * cf * R) ** 2 + (3 * F2 * R) ** 2)
        + 2 * (uerr + U2) * R
        + kap
        < j
    )
    mean = up(cf + td * F + tmax * er * b * F * F / 2)
    assert Q(25 * lam, (lam - 1) * (lam + 4)) / b < Q("7.51")
    K = up(Q("7.51") * mean + tmax * er * (3 * F**2 + 2 * v**2 + j**2) / 2)
    assert F2 * R < Pm
    assert K < 900 and b * K * R < kap

    xi = b * (lam - 2) / al
    assert 2 * b * delta * R / al < min(xi, 3 - xi)
    assert Q(32, 3) / Q("3.14") ** 2 < Q("1.05") ** 2
    ierr = up((1 + tmax) * td * F + (1 + td * R) * tmax * er * b * F * F / 2)
    sl = up(1 / low(3) + (mean + ierr) * R)
    assert sl * R < 1
    slope_hess = up(2 * (2 * ierr + sl * sl / (1 - sl * R)) * (R / (R - rho)) ** 2)
    gradient = 2 * (1 - b) / root(3) - slope_hess * rho
    assert slope_hess < 30 and gradient > Q(".7")
    degree, lo, hi, err = hessian(ell, rho, R, 900)
    assert degree == 10 and lo > Q("3.5") and hi < 38 and err < Q(".44")
    assert 38 * rho * 30 < Q("3.5") * Q(".7")
    assert Q("3.5") * rho**2 / 2 > WIDTH
    print(
        "Order",
        ell - 3,
        "chart passed. S, angular bound factor, slope Hessian bound, lower and upper curvature bounds (rounded):",
        *(round(float(t), 5) for t in (S, K, slope_hess, lo, hi)),
        flush=True,
    )


def capture(n):
    ell = n + 3
    lam = ell * (ell + 1)
    b = Q(10, 3 * lam - 8)
    m = (1 - b) / 3
    al, be = 2 - 2 * m, 2 - 4 * m
    K = m**3 * al**2 * be
    a = Q(2, 3) * (m / (1 - m) + m / (1 - 2 * m))
    cb = (4 * b + 5) / ((2 + b) * (1 + 2 * b))
    assert 1 - a == b * cb and Q("1.5") < cb < Q("2.5")
    eps = WIDTH * b * b
    # Enlarge the error in the inverse mean in DETACH_FINITE, section 1.
    assert 0 < a < Q(".96") and eps < Q(2, 10**9)
    assert (1 + a) * eps / (3 - eps) < Q(2, 10**9)
    assert Q(2, 10**9) / (1 - a) < Q(1, 10**7)
    if n == 0:
        assert (1 - Q(8, 3) * m / (1 + Q(1, 10**7))) / b < Q(6, 5) + Q(1, 10000)
    else:
        assert eps < Q(1, 10**9) and K * (1 - Q(1, 10**9)) > Q(26, 625)
        assert a > Q(".86") ** 2
        drift = (1 - a) * (Q(32, 3) / Q("3.14") ** 2 - 1) / Q("1.86") ** 2
        assert 3 * m / b * (drift + Q(2, 10**9) / (1 - a)) < (
            Q(".05") if n == 2 else Q(".06")
        )
    # Retained entropy, signed mean and shifted scale.
    weight, jmax = RETAIN[n]
    cap = Q(".0006")
    assert (1 + 4 * m * b * WIDTH / be) / (1 - eps) < Q("1.01")
    s2 = (1 + Q("1.01") * jmax / (3 * cb * weight)) * WIDTH
    assert s2 < cap**2 and 1 - 1 / (3 * cb) > Q(".77")
    assert (1 + a) / (3 - eps) < 1 and Q("2.5") * (1 + b * cap**2) < Q("1.6") ** 2
    assert Q("1.59") ** 2 > Q("2.5")
    u = b * cap
    assert Q("3.75") * al < 6 and 2 * be < 6 - 4 * m / al < 6
    for mult, lim in [(2, 4), (10, Q("8.8")), (7, Q("7.3"))]:
        assert root(Q("7.5") * mult) + Q("7.5") * u < lim
    q, H, T = Q(".94"), Q(".999"), Q(".998")
    assert cap + root(10 * (Q(1, 12) + Q(".4") * u)) < q
    assert 1 - q * cap > H and (1 - q * cap) / (1 + q * cap) > T
    assert 6 * m + al + 2 * be < 10
    assert 2 / u**2 < sum(Q(24**i, factorial(i)) for i in range(45))
    assert 12 * u * 25 / H < Q(".07") and 12 * u / H < Q(".003")
    assert (
        Q("1.59") * b + 2 * root(2) * (2 * m * Q("1.59") + 4 * al) / H + Q(".07") < 22
    )
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / H + Q(".07") < 18
    assert 3 * 22 + 2 * 18 + Q("7.5") * b * u < 103
    M = Q(".065")
    assert 103 * cap < M * (1 - Q(".015") * cap)
    assert 1 - M > Q(".93") and Q("2.5") / (1 - M) < Q("2.7")
    assert 1 / (2 * (1 - M / 3)) < Q(".52")
    A = root(Q("2.7") + q * q + 2 * q * cap) / H
    W = A / (T * low(T))
    assert W * root(Q(2, 3)) < Q("1.7") and W / low(3) < Q("1.2")
    assert Q(35, 6) * A / low(T) < 12 and 12 * cap < V * R
    assert 2 * ell - lam * q * cap > n * Q("1.9") * 12 * cap
    f, w, y, z = Q("1.61"), Q("7.4"), Q("4.1"), 9
    for src, out in [(Q("1.59"), f), (Q("7.3"), w), (4, y), (Q("8.8"), z)]:
        assert src**2 < out**2 * T
    assert 2 * w + 6 * cap < 16 * H * T and 6 < 14**2 * b * H * T * Q(".93")
    assert Q("7.5") * u < Q(".01")
    assert Q(".52") * (2 * m * f + 4 * al * y) < 16 * H
    assert Q(".52") * (6 * m * f + 4 * al * y + Q("5.01") * be * z) < 50 * H
    assert 2 * q * w / H + Q("1.2") * 16 < 35
    assert lam * q * f / H + Q("1.7") * 14 < 165
    assert al < Q(".45") * b * H * (lam - 2)
    assert Q("1.3") / low(ell) < Q(".76")
    assert Q(".45") * (Q(".674") + root(2 * ell + 1) / (lam - 2) + Q(".76")) < 1
    assert f * root(2 * ell + 5) < 15 and 2 * w < 15
    assert 50 + Q(".76") * 16 < 63 and 35 + Q(".76") * 165 < 161
    assert 15 + 161 * cap < 16 * (1 - 63 * cap)
    for row, limit in [
        (f, F),
        (f, Pm),
        (Q(14, ell), F),
        (16, Fmax * low(ell)),
        (16, Umax * low(ell)),
        (w, U),
        (16, Z),
        (y, v),
        (z, j),
        (Q("1.7"), g),
        (Q("1.2"), gd),
        (q, delta),
        (Q(".01"), kap),
    ]:
        assert row * cap < limit * R
    assert f * cap < rho
    print(
        "Order",
        n,
        "capture passed. Upper bound on sigma in millionths:",
        int(root(s2) * 10**6) + 1,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=list(RETAIN))
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--bounds-only", action="store_true")
    args = parser.parse_args()
    assert basis.bounds()[201][0] < Q("1.9")
    for n in RETAIN if args.order is None else [args.order]:
        capture(n)
        chart(n + 3)
        if not args.bounds_only:
            replay(n, args.jobs)
