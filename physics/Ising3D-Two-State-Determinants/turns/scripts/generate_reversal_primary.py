"""Generate the shortened primary reversal identities and two additional rows.

The unit and pole identities use no trace rows at 26 or 28. The full
supplement's product verifier checks them by padding two zero cofactors.
All paths are relative to the repository root except explicit output paths.
"""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from generate_reversal_charts import ORDERS, ROOT, table

SUPPLEMENT = ROOT / "paper/reversal/supplement"
sys.path.insert(0, str(SUPPLEMENT))
from scripts import archive, onsager_reversal_q_three as qc


def walk_rows(rows, check):
    # Cross-check coordinate order and normalization against all shared rows.
    existing = (ROOT / "turns/Turns/ReversalPolesChartData.lean").read_text()
    for n in ORDERS:
        if table(n, rows[n]) not in existing:
            raise ValueError(f"rows disagree at {n}")
    path = ROOT / "turns/Turns/ReversalWalkExtra.lean"
    src = """import Turns.ReversalPolesChartWeight

/-!
# The divided degree-18 row and the ordinary degree-22 row

These use the same packing as the eight sparse rows in ReversalPolesChartData.
The degree-18 polynomial is the ternary cube root after integral division.
The weight checks here concern the literals alone.
-/
namespace Turns.Reversal.Poles.Finite
open MvPolynomial
set_option maxRecDepth 200000
set_option maxHeartbeats 0

"""
    for n, w in [(18, 6), (22, 22)]:
        src += table(n, rows[n])
        src += f"""
theorem F{n}_weight : IsWeightedHomogeneous weight (polynomial F{n}) {w} :=
  polynomial_weight _ _ (by decide +kernel)

"""
    src += "end Turns.Reversal.Poles.Finite\n"
    if check:
        if path.read_text() != src:
            raise ValueError(f"generated content differs for {path}")
    elif not path.exists() or path.read_text() != src:
        path.write_text(src)
    print(f"{path} ({len(src.encode())} bytes)")


def short_case(rows, q):
    """Return the generators, without unused orders, and the target base."""
    gens = qc.equations(rows, q)
    if q:
        weights, base, power = qc.WEIGHTS, qc.Z, 16
    else:
        weights, base, power = qc.WEIGHTS[:-1], gens.pop(4), 8
    del gens[26], gens[28]
    return weights, tuple(gens.values()), base, power


def write_system(stream, weights, gens, base, power):
    print(len(weights), *weights, file=stream)
    for g in gens:
        qc.write_poly(stream, weights, g)
    qc.write_poly(stream, weights, base**power, test=True)


def primary(rows, out, cases, threads, verify):
    if not verify:
        out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="reversal-") as td:
        tmp = Path(td)
        solve = tmp / "solve"
        check = tmp / "check"
        for binary, source in (
            (solve, Path(__file__).with_name("cycle_cofactors.cpp")),
            (check, SUPPLEMENT / "scripts/products.cpp"),
        ):
            if binary == solve and verify:
                continue
            subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-pthread",
                            str(source), "-o", str(binary)], check=True)
        for q in cases:
            weights, gens, base, power = short_case(rows, q)
            system = out / f"p22in{q}.txt"
            proof = out / f"p22cof{q}.txt"
            short = tmp / "short.txt"
            with short.open("w") as s:
                write_system(s, weights, gens, base, power)
            if verify:
                if system.read_bytes() != short.read_bytes():
                    raise ValueError(f"generator mismatch for {q}")
            else:
                basefile = tmp / "base.txt"
                with basefile.open("w") as s:
                    qc.write_poly(s, weights, base)
                cert = tmp / "cof.txt"
                subprocess.run([str(solve), str(short), str(basefile), str(power),
                                str(power), str(cert), str(threads)], check=True)
            # Compare by direct multiplication against the longer input system.
            full = tmp / "full.txt"
            with full.open("w") as s:
                qc.write_case(s, rows, q)
            padded = tmp / "padded.txt"
            with padded.open("wb") as s:
                s.write((proof if verify else cert).read_bytes())
                for j, w in enumerate((26, 28, 32, 34), len(gens)):
                    s.write(f"{j} {32-w} 0\n".encode("ascii"))
            subprocess.run([str(check), str(q), str(full), str(padded)], check=True)
            if not verify:
                system.write_bytes(short.read_bytes())
                proof.write_bytes(cert.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="check saved files instead of writing them")
    parser.add_argument("--output", type=Path,
                        help="also generate or check reduced primary data in this directory")
    parser.add_argument("--case", type=int, choices=qc.CASES, action="append",
                        help="restrict optional primary work to these cases (repeatable)")
    parser.add_argument("--threads", type=int, default=4,
                        help="threads per certificate during optional generation")
    args = parser.parse_args()
    if args.threads < 1 or (args.case and args.output is None):
        parser.error("use positive --threads and provide --output with --case")
    rows = qc.reduced(archive.load(30))
    walk_rows(rows, args.check)
    if args.output is not None:
        primary(rows, args.output, args.case or qc.CASES, args.threads, args.check)


if __name__ == "__main__":
    main()
