"""Optional regeneration of the RUP archive. Requires python-sat."""

import argparse
import lzma
from pathlib import Path
import subprocess
import tempfile

from pysat.solvers import Solver

from four import HERE, instance


def generate(destination):
    n, cnf = instance()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)
        binary = path / "trim"
        base, raw, trim, used = [
            path / s for s in ("input.cnf", "raw.drup", "trim.lrat", "used.txt")
        ]
        subprocess.run(
            [
                "cc",
                "-O3",
                str(HERE.parents[1] / "round6" / "proj13" / "drup2lrat.c"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        with base.open("w") as stream:
            print("p cnf", n, len(cnf), file=stream)
            for line in cnf:
                print(*line, 0, file=stream)
        with Solver(name="cadical195", bootstrap_with=cnf, with_proof=True) as solver:
            for key in (
                "elim",
                "decompose",
                "vivify",
                "probe",
                "ternary",
                "transred",
                "subsume",
                "compact",
                "inprocessing",
            ):
                solver.configure({key: 0})
            if solver.solve() is not False:
                raise RuntimeError("Expected an UNSAT proof")
            with raw.open("w") as stream:
                for line in solver.get_proof():
                    print(line.rstrip(), file=stream)
        subprocess.run([str(p) for p in (binary, base, raw, trim, used)], check=True)
        # The replay checker recomputes unit propagation from scratch.
        with trim.open() as stream, lzma.open(destination, "xt", preset=4) as out:
            for line in stream:
                if line.startswith("d"):
                    print("d", *sorted(map(int, line.split()[1:-1])), file=out)
                else:
                    print(
                        "a",
                        *sorted(
                            map(int, line[: line.index(" 0 ")].split()[1:]), key=abs
                        ),
                        file=out
                    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("destination", type=Path)
    generate(parser.parse_args().destination)
