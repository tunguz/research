"""Wider order-four and order-six attachment intervals. See ALL_ATTACHMENT.md.

Use Python 3 with SymPy and a C++17 compiler. This rechecks the new
algebraic bounds and the strengthened last matrix blocks. The initial
full-domain checks are unchanged, see low_even.py.
"""

from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

from sympy import Poly

from all_attachment import b, bounds, low, sqrt
from detach_finite import checked, replace, source

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Width divided by b^2, exact bound for j_*, retained coefficients,
# phase displacement, drift.
data = {
    4: (Q(".001"), 220, 2, 24, Q(11, 1024), Q(5, 8)),
    6: (Q(".0004"), 573, 8, 32, Q(1, 256), Q(3, 8)),
}


def constants(n):
    r, C, d0, d1, phase, drift = data[n]
    idx = n + 3
    B = b(idx)
    m = (1 - B) / 3
    beta = 2 - 4 * m
    K = m**3 * (2 - 2 * m) ** 2 * beta
    cb = (4 * B + 5) / ((2 + B) * (1 + 2 * B))
    a = 1 - B * cb
    eps = r * B**2
    assert K * (1 - eps) > Q(26, 625)
    assert (1 - eps / 2) ** 3 < 1 - eps and 1 + a < 2 - eps
    V = Q(32, 3) / Q("3.14") ** 2 - 1
    assert 1 + 3 * m / B * ((1 - a) * V / (1 + low(a)) ** 2 + eps / (1 - a)) < Q("1.06")
    assert (1 - Q("5.1") * B / 8) ** (-8) < Q("1.5")
    # Uniform J bound from the mean and the angular deficit.
    assert (1 + 4 * m * B / beta * r / (3 * cb * (1 - eps))) / (1 - eps) < Q("1.001")
    assert 1 / (1 - eps) < Q("1.001") * C / d0
    h = Q("1.001") * C * r / (3 * cb * d0)
    total = sqrt(Q("1.001") * 5 * C * r / (12 * d0))
    D = (1 - B) * (h + total / low(3))
    xi = sqrt((1 + D) / (1 - D))
    assert B * D < phase
    assert (xi - 1) * (xi + Q(11, 7)) + (1 - B) * total / (low(3) * (1 - D)) < drift
    threshold = bounds(7 if n == 4 else 8)[0] / idx
    final = sqrt(Q("1.001") * 5 * C * r / (12 * d1))
    assert final < threshold
    print("PASS order", n, "deficit / b^2 <=", r, "centered norm <=", final, flush=True)


def algebra(work, n):
    r, C, *_ = data[n]
    s = checked("verify_order_higher.py")
    # Preserve the same settings as verify_maxima_orders.py at n=6.
    if n == 6:
        entry = "6: (5, [48, 68, 106], 212, 11),"
        assert entry in checked("verify_maxima_orders.py")
        s = replace(s, "settings = {", "settings = {" + entry)
    s = replace(s, "n = int(sys.argv[1]) if len(sys.argv) == 2 else 4", f"n = {n}")
    K = "K = m**3 * L**2 * J"
    s = replace(s, K, K + f" * (1-b**2*R({r.numerator},{r.denominator}))")
    driver = work / "algebra.py"
    driver.write_text(s)
    d = run_path(str(driver))
    d["identities"]()
    # jj is evaluated in the phase variable on [-1,1].
    p = Poly(C - d["jj"], d["x"])
    assert p.eval(0) > 0 and p.count_roots(-1, 1) == 0
    name = "order_4_coefficients.txt" if n == 4 else "verify_maxima_6.txt"
    rows = checked(name).strip().split("\n\n")
    raw = [[d["R"](int(item), 10**8) for item in row.split()] for row in rows]
    assert len(raw) == 2 and all(len(row) == 5 * (n + 1) * (n + 4) + n for row in raw)
    d["params"](work / "parameters.inc")
    d["generate"](work / "matrix.inc", raw)
    print("PASS polynomial inequalities, j_* <", C, flush=True)


def dyadic(value):
    assert Q(float(value)) == value
    return float(value).hex()


def matrix(work, n):
    _, _, _, d1, phase, drift = data[n]
    s = source(n)
    for letter, k in zip("glj", [3, 2, 1]):
        s = replace(
            s,
            f"{letter} = {letter} - 0x1p-20;",
            f"{letter} = {letter} - {dyadic(k * d1)};",
        )
    s = replace(
        s,
        '#include "matrix.inc"',
        '#ifdef __clang__\n__attribute__((optnone))\n#endif\n#include "matrix.inc"',
    )
    s = replace(
        s,
        "I(-width, 0.), I(0., width)",
        f"I(-{dyadic(drift)}, 0.), I(0., {dyadic(drift)})",
    )
    s = replace(
        s,
        "I s = n == blocks - 1 ? phaseBand : I(0);",
        f"I s = I(-{dyadic(phase)}, phaseBand.h);",
    )
    s = replace(
        s, "for (int n = 0; n < blocks; n++)", "for (int n = blocks-1; n < blocks; n++)"
    )
    s = replace(
        s, "All order-%d inequalities proved", "Restricted order-%d block proved"
    )
    print("Restricted interval source", sha256(s.encode()).hexdigest(), flush=True)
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


if __name__ == "__main__":
    for n in data:
        constants(n)
        with TemporaryDirectory(prefix="pc3461-attach-") as tmp:
            work = Path(tmp)
            algebra(work, n)
            matrix(work, n)
