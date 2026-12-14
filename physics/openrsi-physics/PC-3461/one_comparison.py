"""Verify the order-one upper comparison in ONE_COMPARISON.md.

The order-two interval method is specialized to the two trial degrees 1,0.
All generated code and binaries live in a fresh temporary directory.
"""

import argparse
import hashlib
from pathlib import Path
import runpy
import sys
import tempfile

from verify_maxima_orders import replace_once as patch, replay

ROOT = Path(__file__).resolve().parent
DIGEST = "24676f2e2cc3aa86e0156348d0b313ef5624aedca370a29655b312312c83e392"
CUTS = (55, 60, 65, 70, 75, 80, 85, 90, 95, 100, 104)
if not __debug__:
    raise RuntimeError("Enable assertions.")


# Uniform settings within each group of five H/b intervals. Here N is the
# forcing used in the log identity and oldN is the original trial source.
MULTIPLIERS = """
oldN=N
N=oldN-chi
assert chi in (0,3)
A=( -R(548,65)*x**8 + R(567168,17875)*x**6
    -R(296301047,8179600)*x**4 - R(23491021,4089800)*x**2
    -R(4064706879 if chi==0 else 2692987959,204490000))
B=( R(76,65)*x**8 - R(126616,17875)*x**6 + R(4060224,511225)*x**4
    -R(55509032,3578575)*x**2
    -(R(606315764,89464375) if chi==0 else R(682286713,178928750)))
U0=-R(124869,139425)*sy.legendre(4,x)
V0=R(3477,1950)*sy.legendre(4,x)
assert sy.expand(U0-2*V0+R(41472,9295)*sy.legendre(4,x))==0
"""

BOUNDS = """
    assert n==1 and P==[4*x,1] and b==R(5,26) and m==R(7,26)
    assert R(55,100)<=bands[0]<bands[-1]<=R(104,100)
    assert all(a<c for a,c in zip(bands,bands[1:]))
    assert width==R(9,2) and ceiling>1/m-1
    assert 16*m-2 == b*(lam[0]+4)
    assert sy.expand(C-16*d**3*(3*x**2+1))==0
    assert sy.expand(Z0-16*x*d**3)==0
    # Only the analytical domain from ONE_PHASE.md is used.
    delta=b**2*R(2,1000)
    assert delta < R(1,12500)
    for f in (g,l,jj,20-jj):
        p=sy.Poly(f,x)
        assert p.eval(0)>0 and p.count_roots(-1,1)==0
    assert 20*delta/(1-delta) < R(15,10000)
"""


def algebra(work, chi, cuts):
    """Use the original trial matrix, log minimization and total derivative checks."""
    src = (ROOT / "verify_order_higher.py").read_text()
    src = patch(src, "settings = {", f"settings = {{1: (5, {cuts}, 272, R(9,2)),")
    src = (
        src[: src.index("def solve_ab():")]
        + f"chi={chi}\n"
        + MULTIPLIERS
        + src[src.index("T1, T2 =") :]
    )
    src = patch(src, "* B + N)", "* B + N - U0)")
    src = patch(src, "B)\ncheck(D(d * Z0)", "B - V0)\ncheck(D(d * Z0)")
    src = patch(src, "+ N * (u + Du)", "+ N * (u + Du) - U0*u - V0*v")

    # Both diagonals receive the mean and slack terms. The top term oldN*e
    # already canceled. The e coefficient includes the extra Cu contribution.
    src = patch(src, "V -= weight * N * e", "V -= weight * oldN * e")
    src = patch(
        src,
        "V += weight * e * (T1 * S + H * w * D(A))",
        "V += weight * (e * (U0+T1*S+H*w*D(A)) + chi*b*R(196,10000) - R(15,10000))",
    )
    src = patch(src, '(T2, "Tb"),', '(T2, "Tb"),(U0,"U0"),(V0,"V0"),')

    # Every block uses the fixed-multiplier endpoint test. There is no
    # special homogeneous block and no lifted quadratic form at the origin.
    src = patch(src, "near = band == len(bands) - 2", "near = False")
    src = patch(src, "range(2 if idx < len(bands) - 2 else 1)", "range(2)")
    src = (
        src[: src.index("                        if idx == len(bands) - 2:")]
        + src[src.index("                        terms = entries.setdefault") :]
    )
    src = patch(
        src,
        "{2*len(bands)-3}, degree={degree}, width={width}",
        "{2*len(bands)-2}, degree={degree}; constexpr double width=4.5",
    )
    src = patch(src, "pair(b*R(51,10))", "pair(b*R(496,100))")
    src = (
        src[: src.index("    c = 51 * b / 10")]
        + BOUNDS
        + src[src.index("    c = R(35, 100)") :]
    )
    driver = work / "algebra.py"
    driver.write_text(src)
    old = sys.argv
    sys.argv = [str(driver), "1"]
    try:
        ns = runpy.run_path(str(driver))
    finally:
        sys.argv = old
    ns["identities"]()
    ns["jacobi_identities"]()
    return ns


def build(work):
    """Add U0,V0 at every occurrence of Cu,Cv in the shared interval method."""
    cpp = (ROOT / "verify_order_higher.cpp").read_text()
    for old, new in [
        ("Bp, Ta, Tb;", "Bp, Ta, Tb, U0, V0;"),
        ("Ap, Bp, Ta, Tb, L;", "Ap, Bp, Ta, Tb, L, U0, V0;"),
        ("near(n == blocks - 1)", "near(false)"),
        (
            "Tb = val(source.Tb, x);",
            "Tb = val(source.Tb, x); U0=val(source.U0,x); V0=val(source.V0,x);",
        ),
        ("{{Tb * seed.S,", "{{V0+Tb * seed.S,"),
        (
            "I cu = Z(s) * Ta + H(s) * Ap * w, cv = Z(s) * Tb + H(s) * Bp * w;",
            "I cu = U0 + Z(s) * Ta + H(s) * Ap * w, cv = V0 + Z(s) * Tb + H(s) * Bp * w;",
        ),
        ("I s = n == blocks - 1 ? phaseBand : I(0);", "I s = I(0); (void) phaseBand;"),
    ]:
        cpp = patch(cpp, old, new)
    (work / "verify_order_higher.cpp").write_text(cpp)
    worker = work / "worker.py"
    worker.write_text((ROOT / "verify_maxima_orders.py").read_text())
    runpy.run_path(str(worker))["compile_checker"](work)


def group(work, chi, cuts, rows, jobs):
    ns = algebra(work, chi, cuts)
    data = [[ns["R"](int(z), 10**8) for z in row.split()] for row in rows]
    assert len(data) == len(cuts) - 1 == 5
    assert all(len(v) == 51 for v in data)
    ns["params"](work / "parameters.inc")
    ns["generate"](work / "matrix.inc", data)
    build(work)
    print(
        f"PASS order one, H/b in [{cuts[0]}/100,{cuts[-1]}/100], chi={chi}, exact identities and bounds",
        flush=True,
    )
    return replay(work, 2 * len(data), jobs)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    if not 1 <= args.jobs <= 256:
        cli.error("Use 1 to 256 jobs.")
    raw = (ROOT / "one_comparison_coefficients.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    rows = raw.decode("ascii").strip().split("\n\n")
    total = 0
    for chi, start in ((0, 0), (3, 5)):
        with tempfile.TemporaryDirectory(prefix="one-comparison-") as directory:
            total += group(
                Path(directory),
                chi,
                CUTS[start : start + 6],
                rows[start : start + 5],
                args.jobs,
            )
    assert len(rows) == 10
    print("PASS all 20 endpoint matrices, total visits", total)


if __name__ == "__main__":
    main()
