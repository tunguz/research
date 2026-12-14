"""Resonant Jacobi matrices. See FIVE_JACOBI.md and THREE_JACOBI.md.

Exact polynomial generation with SymPy, then outward-rounded interval replay.
All modified copies of the shared algebra and checker are temporary.
"""

import argparse
import hashlib
from pathlib import Path
import runpy
import sys
import tempfile
from verify_maxima_orders import replace_once, replay

ROOT = Path(__file__).resolve().parent
DATA = {
    3: (
        "three",
        [43, 70, 106],
        240,
        143,
        36,
        "52531383d3540d9c3e72693801a823377ba3b42931c709d0cd3d040e1f71d903",
    ),
    5: (
        "five",
        [45, 72, 106],
        216,
        275,
        115,
        "417379eea8b13f7ec2b3076fae9d8512ad68e6c8e04e7a0097a1218f316077bc",
    ),
}

PROJECTION = """
def avg(f):
    return sum(c/(i+1) for (i,), c in sy.Poly(f,x).terms() if i % 2 == 0)


p0 = sy.legendre(n+3, x)
NL = sy.cancel(avg(N*p0)*(2*n+7))
assert NL == -{3:R(10329600,1467389),5:R(2910208,369265)}[n]
N = sy.expand(N - NL*p0)
assert avg(N*p0) == 0
"""

SINGULAR = """if i == n+3:
            c = 0
            a = vec[1] / L
            assert T * sy.Matrix([a, c]) == vec
        else:
            a, c = T.inv() * vec"""

NORMALIZE = """
# Choose the free component so the P_(n+3) coefficient of B is zero.
dB = -avg(B*p0)*(2*n+7)
dA = dB*(L+2*J-b*(n+3)*(n+4))/L
A = sy.expand(A + dA*p0)
B = sy.expand(B + dB*p0)
assert avg(B*p0) == 0
"""


def weights(reserve):
    return f"""j = val(source.j, x);
        assert(j.h < 500);
        if (near) {{
            g = g - {3 * reserve};
            l = l - {2 * reserve};
            j = j - {reserve};
        }}"""


def generate(work, n):
    name, cuts, ceiling, count, _, digest = DATA[n]
    src = (ROOT / "verify_order_higher.py").read_text()
    src = replace_once(
        src, "settings = {", f"settings = {{{n}: (5, {cuts}, {ceiling}, 10),"
    )
    src = replace_once(src, "def solve_ab():", PROJECTION + "\ndef solve_ab():")
    src = replace_once(src, "a, c = T.inv() * vec", SINGULAR)
    src = replace_once(src, "A, B = solve_ab()", "A, B = solve_ab()\n" + NORMALIZE)
    # On the far block include the residual in the matrix. The last block
    # reserves all of the residual for the integrated comparison.
    src = replace_once(
        src,
        "V = -w * S * Z0",
        "V = -w*S*Z0 + (0 if S == z else NL*p0*e)",
    )
    src = replace_once(
        src,
        "V += weight * e * (T1 * S + H * w * D(A))",
        "V += weight * (e * (T1*S + H*w*D(A)) - (0 if S == z else R(1,500 if n == 3 else 25000)))",
    )
    src = replace_once(src, "n % 2 == 0 and n >= 4", "n in [3,5]")
    # Recheck the G²P bound at a lower rational angular cutoff.
    src = replace_once(
        src,
        "K = m**3 * L**2 * J",
        "K = m**3 * L**2 * J * (1 - R(1,10**(6 if n == 3 else 7)))",
    )
    tmp = work / "algebra.py"
    tmp.write_text(src)
    saved = sys.argv
    try:
        sys.argv = [str(tmp), str(n)]
        alg = runpy.run_path(str(tmp))
    finally:
        sys.argv = saved
    alg["identities"]()
    alg["jacobi_identities"]()
    assert alg["K"] > alg["R"](197641728, 4750104241) > alg["R"](26, 625)
    if n == 3:
        margin = alg["sy"].Poly(alg["jj"] - 60, alg["x"])
        assert margin.eval(0) > 0 and margin.count_roots(-1, 1) == 0
        upper = alg["sy"].Poly(120 - alg["jj"], alg["x"])
        assert upper.eval(0) > 0 and upper.count_roots(-1, 1) == 0
    raw = (ROOT / f"{name}_jacobi_coefficients.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    data = [
        [alg["R"](int(token), 10**8) for token in row.split()]
        for row in raw.decode("ascii").strip().split("\n\n")
    ]
    assert len(data) == 2 and all(len(row) == count for row in data)
    alg["params"](work / "parameters.inc")
    alg["generate"](work / "matrix.inc", data)
    print(
        f"PASS order {n} resonant identities, boxes and exact polynomial data",
        flush=True,
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--order", type=int, choices=sorted(DATA), default=5)
    args = cli.parse_args()
    n = args.order
    reserve = DATA[n][4]
    if not 1 <= args.jobs <= 256:
        cli.error("Use 1 to 256 jobs.")
    with tempfile.TemporaryDirectory(prefix="resonant-jacobi-") as folder:
        work = Path(folder)
        generate(work, n)
        cpp = (ROOT / "verify_order_higher.cpp").read_text()
        cpp = replace_once(cpp, "j = val(source.j, x);", weights(reserve))
        (work / "verify_order_higher.cpp").write_text(cpp)
        driver = work / "worker.py"
        driver.write_text((ROOT / "verify_maxima_orders.py").read_text())
        runpy.run_path(str(driver))["compile_checker"](work)
        total = replay(work, 3, args.jobs)
        print(f"PASS order {n}, reserve {reserve}, total visits", total)


if __name__ == "__main__":
    main()
