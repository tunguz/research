"""Order zero at K/K0 >= 199/200. See ZERO_WIDE.md."""

from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from detach_finite import checked, replace
from odd_extend_bounds import root
from odd_extend_jets import frac
from zero_disk import B, R, analytic, jets, m, seed

if not __debug__:
    raise RuntimeError("Enable assertions.")

EPS = F(1, 200)
ORDER = 62
# In units 1/256: lower log r magnitude (None denotes infinity), upper
# log r, upper psi (None denotes infinity), a, c, delta. See (1).
STEPS = [
    (None, 49, None, 0, 12, 8),
    (None, 49, None, 20, 0, 20),
    (224, 49, 448, 56, 0, 12),
    (144, 49, 448, 128, 0, 16),
    (128, 36, 448, 0, 40, 8),
    (64, 36, 224, 208, 0, 16),
    (52, 28, 224, 480, 0, 16),
    (40, 20, 224, 0, 64, 16),
    (40, 20, 176, 528, 0, 16),
]
# Coefficients in ascending powers, denominator 10^7, last three steps.
STORAGE = (
    (0, 26567149, 0, 63235873, 0, -523316432, 0, 1044762738, 0, -990533783),
    (-1743699, 0, -99529900, 0, 397625900, 0, -741603470, 0, 445299883),
    (0, -495322, 0, -4780948, 0, -25710840, 0, 71443293, 0, -40456183),
)


def step(i):
    return tuple(None if v is None else F(v, 256) for v in STEPS[i])


def source(i):
    def lit(x):
        assert F(float(x)) == x
        return float(x).hex()

    h, g, psi, a, c, delta = step(i)
    s = checked("verify_order_zero.cpp")
    if i >= 6:
        for name, co in zip("pqt", STORAGE):
            assert len(co) <= 10
            assert all(not v for j, v in enumerate(co) if j % 2 == (name == "q"))
            if name == "t":
                assert sum(co) == 0
            prefix = "const Poly " + name + "0 = "
            (old,) = (line for line in s.splitlines() if line.startswith(prefix))
            s = replace(s, old, prefix + "{" + ",".join(map(str, co)) + "};")
        assert s.count("1e6") == 5 and s.count("2e6") == 1
        s = s.replace("1e6", "1e7").replace("2e6", "2e7")
    s = replace(
        s,
        "J = -8 * B / 7;",
        f"""J = -8 * B / 7 - {lit(c + delta)};
        G = G - {lit(3 * c)};
        L = L - {lit(2 * c)};""",
    )
    s = replace(s, "a.G*g + a.L*l", f"a.G*g - {lit(a)}*sq(I(m)) + a.L*l")
    s = replace(s, "constexpr double H = 47./256", f"constexpr double H = {lit(g)}")
    # The bounds on log r are now checked in bounds() below.
    s = replace(s, "assert(series(H).e.l > (I(6)/5).h);", "")
    if h is not None:
        s = replace(s, "{I(-12), I(-12,H)}", "{I(-" + lit(h) + ",H)}")
    if psi is not None:
        s = replace(
            s,
            "I m = mu(u);",
            f"if ((2*u+v).l > {lit(psi)}) return true;\n        I m = mu(u);",
        )
    s = replace(s, "J.l > 0.25", "J.l > 0.03125")
    s = replace(s, "series(14).n.l > 4000", "series(18).n.l > 32000")
    s = replace(s, "I(-14,U),I(-16,16)", "I(-18,U),I(-20,20)")
    return replace(s, "depth >= 70", "depth >= 94")


def matrix(i):
    s = source(i)
    print("Stage", i + 1, "SHA256", sha256(s.encode()).hexdigest(), flush=True)
    with TemporaryDirectory(prefix="pc3461-zero-") as temp:
        path = Path(temp)
        (path / "check.cpp").write_text(s)
        run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "check.cpp",
                "-o",
                "check",
            ],
            cwd=temp,
            check=True,
        )
        run([str(path / "check")], cwd=temp, check=True)


def exp_low(x):
    assert x >= 0
    return sum(x**j / factorial(j) for j in range(13))


def bounds():
    gm = frac(m)
    a0 = F(19, 44)
    tau = EPS / (2 * (1 - a0) - EPS)
    assert (1 - EPS / 2) ** 3 < 1 - EPS
    inv = (1 + a0 * tau) / (1 - EPS / 2)
    rmax = (1 - 8 * gm / (3 * inv)) / B
    tmax = (1 + 3 * tau / 4) / (1 - EPS)
    assert tmax < F("1.01")
    assert F(1, 8) / (2 * gm**3 * (1 - gm)) < exp_low(F("2.1"))
    assert F(3, 8) - F("2.1") / 32 > F(".30")
    j = [F(8 * 77 * x, 7 * 1250) for x in (5, 45, 15, -1)]
    j0 = sum(v / (2 * i + 1) for i, v in enumerate(j))
    assert j0 == F(1408, 875) and max(j0 - j[0], sum(j) - j0) < 3
    assert sum(
        v * w / (2 * i + 2 * k + 1) for i, v in enumerate(j) for k, w in enumerate(j)
    ) - j0**2 < F("1.45")
    S = e2 = None
    for i in range(len(STEPS)):
        h, g, psi, a, c, d = step(i)
        assert a >= 0 and c >= 0 and d > 3 * EPS
        if e2 is not None:
            rmax = min(rmax, 1 + F(9, 5) * (tau + root(e2 / 3)))
        assert rmax < exp_low(g)
        if h is not None:
            upper = 44 * S / 75
            assert (1 - F(9, 5) * (upper + root(e2 / 3))) * exp_low(h) > 1
        if psi is not None:
            assert 3 * 44 * S / 75 + root(10 * S) < psi
        rhs = EPS * (j0 * tmax + EPS * F("1.45") / (2 * (d - 3 * EPS)))
        if c:
            S = rhs / c
        if a:
            e2 = rhs / a
    assert gm * root(e2) < F(".015") and root(e2) / B < F(".18")
    print("PASS all nine input boxes, centered multiplier and radius < .18", flush=True)


def geometry(rows):
    norms = [{}, {}, {}]
    for f, k, row in rows:
        if f == 2 and k == 2:
            zz, sz, ss = 7 * row[0], row[1], 3 * row[2]
            cap = F(".12")
            assert ss < cap and zz < cap and (cap - ss) * (cap - zz) > 21 * sz**2 / 4
        norms[f][k] = sum(
            abs(a) * root(3) ** i * root(7) ** (k - i) for i, a in enumerate(row)
        )
    for f, co in enumerate(norms):
        assert set(co) == set(range(1 if f == 1 else 2, ORDER + 1, 2))
        assert sum(v * R**k for k, v in co.items()) < (1, F(".5"), F(".045"))[f]
    major = (10**8 + 1, 1, F(".21"))

    # Explicit polynomial bounds for the Jets hypotheses of ZeroWide.lean.
    for f, r, cap in [
        (2, ".18", ".021"),
        (2, ".142", ".013"),
        (0, ".136", ".35"),
        (0, ".127", ".31"),
        (0, ".12", ".27"),
    ]:
        assert sum(v * F(r) ** (k - 2) for k, v in norms[f].items() if k >= 3) < F(cap)
    print("PASS five normalized polynomial bounds used in Zero.Wide.Jets")

    def tail(f, r):
        return (
            sum(v * r ** (k - 2) for k, v in norms[f].items() if k >= 3)
            + major[f] * (r / R) ** (ORDER + 1) / r**2
        )

    r = F(".18")
    for z, y in [(".165", ".142"), (".134", ".136")]:
        z, y = F(z), F(y)
        assert F(".12") + tail(2, r) < z
        fac = 1 + B * (z * r * r + 3 * F(".068"))
        assert (3 * B**2 - fac * F(75, 44) * B * z) * y * y > fac * EPS * F("1.01")
        r = y
    print("PASS degree-62 interpolation on 63 rays, mean and entropy capture to .136")
    for a, y in [("2.45", ".127"), ("2.86", ".12"), ("2.92", ".116")]:
        a, y = F(a), F(y)
        assert F("3.2") - tail(0, r) > a and a * y * y > EPS / B**2
        r = y
    e = F(".004")
    for f, cap in enumerate([F("3.4"), F(".38")]):
        drift = 2 * major[f] * ((r + e) / R) ** (ORDER + 1) / e**2
        drift += sum(
            k * (k - 1) * v * r ** (k - 2) for k, v in norms[f].items() if k >= 3
        )
        assert drift < cap
    assert F(".74") - F(".38") * r > F(".69")
    assert 3 / (40 * r) > F(".38") / F(".69")
    print(
        "PASS annuli, curvature on .116, slope extrema and angular cutoff",
        frac(seed) * (1 - EPS),
    )


if __name__ == "__main__":
    bounds()
    for i in range(len(STEPS)):
        matrix(i)
    analytic()
    geometry(jets(ORDER, with_mean=True))
