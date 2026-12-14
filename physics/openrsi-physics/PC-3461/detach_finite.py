"""Recheck the six low even spectral estimates with a quantitative remainder."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

DIGESTS = {
    "verify_order_zero.cpp": "b602b46a3a103976454876be047b1dc1f4224175e1c7b723970fa016341c04b2",
    "verify_order_two.cpp": "979262f26fdd85065b4510cba4f4595814b8c5db5073c0a391c86d6fcb97487a",
    "verify_order_higher.cpp": "0f240a512bdb430c3c93306419834fa895f7e05fa0553af233ea492a69373bbe",
    "verify_order_two.py": "d30ab2866fa7b43f79cfe85693ea1f82278622921ddd426f84fe6c476920c73a",
    "verify_order_higher.py": "ff854634af222ef7dc2ff3e69f340e017d03af3e2cd62232b7a7d2aa2bf5ecce",
    "verify_maxima_orders.py": "08bf86074e009014874033c12c0a30d12dd64b8c9a209db6b813eacc1cb58fc6",
    "order_4_coefficients.txt": "57fa5bc9271cc56d6c9f2ebf66c50a07d03680c6a27dd94cd365321aa1f1d2d3",
    "verify_maxima_6.txt": "3df44b0791dfe2eb7ba6057bcfa11a45c3db73cd167c1368a93779a780dcad6f",
    "verify_maxima_8.txt": "8021f0cdbaf3201e50a4f36056915ee2bd6b9102fc4e26df519917c4ce2f99bb",
    "verify_maxima_10.txt": "a17fa36154038383a491201c47bda8fb53aa2cb5bd9fb9471acd71994c2c8267",
}


def checked(name):
    data = (ROOT / name).read_bytes()
    assert sha256(data).hexdigest() == DIGESTS[name]
    return data.decode()


def replace(s, a, b):
    assert s.count(a) == 1, a
    return s.replace(a, b)


def source(n):
    if n == 0:
        s = checked("verify_order_zero.cpp")
        s = replace(
            s,
            "J = -8 * B / 7;",
            """J = -8 * B / 7;
        G = G - 0x1p-20;
        L = L - 0x1p-20;
        J = J - 0x1p-20;
        assert(J.h < 10000);""",
        )
        return replace(s, "(I(6)/5).h", "(I(6)/5+I(1)/10000).h")
    s = checked("verify_order_two.cpp" if n == 2 else "verify_order_higher.cpp")
    s = replace(
        s,
        "j = val(source.j, x);",
        """j = val(source.j, x);
        g = g - 0x1p-20;
        l = l - 0x1p-20;
        j = j - 0x1p-20;
        assert(j.h < 10000);
        for(auto eta:seed.eta) assert(eta.l > 0);""",
    )
    return s


def replay(n, jobs):
    print("Order", n, "source", sha256(source(n).encode()).hexdigest(), flush=True)
    with TemporaryDirectory(prefix="pc3461-remainder-") as tmp:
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
                "K = m**3 * L**2 * J * (1 - R(1,10**15))",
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


def check_constants():
    # In the doubled contraction ball use F and U as bounds on the graph norms.
    def nonlinear(F, U):
        weight = U**2 + 3 * U * F + 3 * F**2
        # Bound N/(lambda*r^2) using sqrt(lambda) >= 17/5.
        N = Q("1.02") * (Q(2, 3) * F**2 + Q("1.58") * (U + 3 * F) ** 2) * Q(5, 17)
        base = Q("1.58") * weight / 2 + N
        return weight, base + 18 * Q("1.01") * F**2, base + Q("1.01") * F**2

    a, D, _ = nonlinear(Q(5), Q(6))
    assert a == 201 and D < 830
    assert (20 * a + Q(7, 8) * 830) * Q(1, 30000) < Q("0.16")
    assert nonlinear(Q("2.75"), Q(4))[2] < 150
    assert 1 + 300 / Q(".99") < 310
    assert 310 * 4 / (4096 * Q(".99") ** 2) < Q(".31")
    assert 2**20 * 2 * 16000 * 2 < 10**11
    assert 2**20 * 2 * 16000 * 2 < 400000**2 // 2
    # Direct branch-topology Hessian at degree three in t and z*sqrt(7).
    m = Q(3, 14)
    scale = Q(3, 48941984) / Q(3267, 117649)
    C = -Q(3, 2) * m
    assert scale * 11160240 * m**2 == Q(1095, 968)
    assert scale * (2 * 11160240 * m * C + 393120 * m * 15) == -Q(585, 968)
    assert 7 * scale * (11160240 * C**2 + 393120 * C * 15 + 8221 * 225) == Q(
        26915, 1573
    )
    assert Q(1095, 968) > 1 and 7 * Q(585, 968) ** 2 < 4 and Q(26915, 1573) > 17
    for n in range(0, 12, 2):
        degree = n + 3
        lam = degree * (degree + 1)
        b = Q(10, 3 * lam - 8)
        m = (1 - b) / 3
        alpha, beta = 2 - 2 * m, 2 - 4 * m
        K = m**3 * alpha**2 * beta
        assert Q(1, 54) < b < Q(".36")
        assert Q(4, 3) < alpha < Q("1.58") and Q(2, 3) < beta < Q("1.15")
        assert b * lam / alpha < 3
        assert (Q(1, degree) + Q(1, lam)) / b < degree
        a = Q(2, 3) * (m / (1 - m) + m / (1 - 2 * m))
        assert 0 < a < Q(".96")
        if n == 0:
            assert (1 - Q(8, 3) * m / (1 + Q(1, 10**12))) / b < Q(6, 5) + Q(1, 10000)
        else:
            assert K * (1 - Q(1, 10**15)) > Q(26, 625)
            V = Q(32, 3) / Q(157, 50) ** 2 - 1
            assert a > Q(".86") ** 2
            assert 3 * m / b * (
                (1 - a) * V / Q("1.86") ** 2 + Q(2, 10**15) / (1 - a)
            ) < (Q(".05") if n == 2 else Q(".06"))
            assert 4 * (2 * degree + 1) / degree**2 < 4
        # Small-scale Cauchy bounds and flux bootstrap.
        E = Q(1, 10**22 * lam * degree)
        d = 400000 * E
        r0 = Q(1, 10000 * lam * degree)
        r1 = r0 / 4096
        s = Q(4, 10**8) * r1
        assert 44 * r0 < Q(".001") and 8 * r0 < Q(".01")
        assert 2 * 14 * 21 * r0 < Q(".01") and 40 * d < b / 100
        assert 4 * 200 * d / b < Q(1, 2)
        assert 7 * d * 1000 * (200 * d / b) ** 3 < d * d
        assert 2 + Q("1.2") * 14 / (b * lam) < 8
        assert 9 + Q("1.2") * 36 / (b * lam) < 22
        assert 64 * d < r1 and 5 * d < s and 3 * r1 < b / 100
        assert 500 * r1 / b < Q(".001")
        ratio = 2 * s / (Q(".99") * r1)
        assert 64 * r1 * ratio**4 / (s**2 * (1 - ratio)) < Q(".17")
        assert Q(".4") * s**2 > E**2


def audit():
    for name in DIGESTS:
        checked(name)
    p = ROOT / "detach_finite_replay.txt"
    assert (
        sha256(p.read_bytes()).hexdigest()
        == "10b9c6f6fd948196778813b0a1e59aafe275378ff5e2a5fc9d7d809256afbc53"
    )
    lines = p.read_text().splitlines()
    for n in range(0, 12, 2):
        assert (
            lines.count(f"Order {n} source " + sha256(source(n).encode()).hexdigest())
            == 1
        )
    totals = [
        int(line.split("(")[-1].split()[0])
        for line in lines
        if "proved" in line or "All matrix" in line
    ]
    assert totals == [2812448, 6176888, 529308, 1917076, 2190678, 4325428]
    assert sum(totals) == 17951826
    print(
        "PASS exact bounds, source digests and saved counts. No interval integrations."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--order", type=int, choices=list(range(0, 12, 2)))
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument(
        "--audit",
        action="store_true",
        help="Check scalar bounds, digests and counts only",
    )
    opt = p.parse_args()
    check_constants()
    if opt.audit:
        audit()
        raise SystemExit
    for n in range(0, 12, 2) if opt.order is None else [opt.order]:
        replay(n, opt.jobs)
