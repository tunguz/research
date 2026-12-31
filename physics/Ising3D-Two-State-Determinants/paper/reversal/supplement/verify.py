"""Run finite checks for the two-state reversal exclusion."""

import argparse
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from scripts import archive, onsager_reversal_q_three as main_cases
from scripts.onsager_reversal_jordan_three import secondary_chart
from scripts.pressure import Z30_MOD_3

ROOT = Path(__file__).resolve().parent
CASES = (-8, 2, 4, 5, 7, 8, 0)
SECONDARY = {
    0: ("degree 20, 99 columns, 218 rows, rank 71, dimension 28", 3),
    1: ("degree 27, 449 columns, 1318 rows, rank 330, dimension 119", 1),
    2: ("degree 27, 574 columns, 1687 rows, rank 420, dimension 154", 1),
}


def compile_cpp(tmp, name):
    src = ROOT / "scripts" / f"{name}.cpp"
    exe = tmp / name
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    subprocess.run([*compiler, "-std=c++17", "-O3", "-ftrapv", src, "-o", exe], check=True)
    return exe


def pressure(tmp, args):
    archive.check_file(ROOT / "boxes/pressure.tsv")
    order = 28 if args.mode == "full" else 12
    subprocess.run([sys.executable, "-B", ROOT / "boxes/check.py",
                    "--order", str(order), "--jobs", str(args.jobs)], check=True)
    lines = subprocess.check_output([compile_cpp(tmp, "pressure30")], text=True).splitlines()
    print(*lines, sep="\n", flush=True)
    if lines[-1] != f"z_30 mod 3 = {Z30_MOD_3}":
        raise ArithmeticError("inconsistent degree-30 pressure residue")


def products(tmp, walks, direct):
    if main_cases.CASES != CASES:
        raise ValueError("missing unit or pole case")
    binary = compile_cpp(tmp, "products")
    rows = main_cases.reduced(walks)
    for q in CASES:
        src, cof = tmp / f"{q}.in", tmp / f"cof_{q}.txt"
        with src.open("w", encoding="ascii", newline="\n") as stream:
            main_cases.write_case(stream, rows, q)
        archive.check_file(src)
        data = archive.read_cofactor(q)
        cof.write_bytes(data)
        cmd = [binary, str(q), src, cof]
        subprocess.run(cmd, check=True)
        if direct:
            from scripts.onsager_reversal_q_direct import verify_case

            if verify_case(src, q) != 5:
                raise ArithmeticError("incomplete matrix check")
            print(f"Direct walks agree at five triples for q={q}", flush=True)
        if q == 0:
            # The product check itself must detect a change, even without the hash.
            chunks = data.split(b"\n", 4)
            m, v = chunks[3].split()
            chunks[3] = m + b" " + str(3 - int(v)).encode()
            cof.write_bytes(b"\n".join(chunks))
            altered = subprocess.run(cmd, capture_output=True, text=True)
            if altered.returncode != 1 or "20 nonzero discrepancies" not in altered.stdout:
                raise ArithmeticError("negative control failed")
            print("Negative control detected the changed cofactor", flush=True)


def secondary(tmp, walks):
    binary = compile_cpp(tmp, "onsager_reversal_macaulay")
    for q in (0, 1, 2):
        path = tmp / f"secondary_{q}.in"
        with path.open("w", encoding="ascii", newline="\n") as stream:
            secondary_chart(stream, walks, q)
        archive.check_file(path)
        result = subprocess.check_output([binary], input=path.read_bytes()).decode().splitlines()
        dimensions, count = SECONDARY[q]
        if result[-2:] != [dimensions, f"Verified {count} containments"]:
            raise ArithmeticError(f"secondary case {q} returned unexpected data")
        print(f"Secondary q={q}", *result[-2:], flush=True)


def local(tmp):
    from scripts import onsager_reversal_three_norm as norm
    from scripts import onsager_reversal_three_residual as residual

    print("Exceptional coefficients", norm.verify(), flush=True)
    output = subprocess.check_output([compile_cpp(tmp, "exceptional")], text=True)
    if [row.strip() for row in output.splitlines()] != ["18=2 36=2 54=1 72=1"] * 3 + [
        "18=1 54=2 72=2", "54=1 72=2", "36=2", "18=1 72=2",
    ]:
        raise ArithmeticError("finite-torus determinant check failed")
    print("Finite-torus determinant check passed", flush=True)
    for name in ("onsager_reversal_tensor", "mixed", "onsager_reversal_three_split",
                 "straight", "onsager_reversal_three_boundary",
                 "onsager_reversal_repeated_residual", "moments", "rational_product"):
        print(name, flush=True)
        subprocess.run([sys.executable, "-B", "-m", "scripts." + name], cwd=ROOT, check=True)
    sizes = residual.verify()
    if sizes != (1946, 1820, 1567, 4476):
        raise ArithmeticError("unexpected rational certificate dimensions")
    print("Rational residual identity verified", sizes, flush=True)


def run(args):
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled. Remove -O and PYTHONOPTIMIZE.")
    complete = args.mode in ("certificates", "full")
    if complete and not shutil.which(args.singular):
        raise SystemExit("Set --singular to the Singular executable or put Singular on PATH.")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        pressure(tmp, args)
        walks = archive.load()
        archive.compare(walks, 34 if args.mode == "full" else 16)
        products(tmp, walks, complete)
        secondary(tmp, walks)
        if complete:
            from scripts import onsager_reversal_geometric_three as geometry

            geometry.verify(walks, args.singular)
        from scripts import onsager_reversal_shared as shared

        shared.verify(walks)
        del walks
        local(tmp)
    print(f"All checks in {args.mode} mode passed.")
    if not complete:
        print("Fast mode omits Singular and the 35 direct matrix samples.")
    if args.mode != "full":
        print("Used the supplied pressure table and walk archive above orders 12 and 16.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fast", "certificates", "full"), nargs="?", default="fast",
                        help="fast (default), certificates (adds Singular and direct samples), "
                             "or full (also regenerates pressure and walks)")
    parser.add_argument("--singular", default="Singular", help="path to Singular")
    parser.add_argument("--jobs", type=int, default=1, help="threads for the open-box transfer")
    run(parser.parse_args())
