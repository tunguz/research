"""Produce fresh SAT proofs and independently check every required contradiction."""

from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys

from pysat.solvers import Cadical300

EXE = sys.argv[1]
PROFILES = ("01/01", "012/01", "012/012", "0012/023", "0123/0123")


def solve(key):
    raw = subprocess.check_output([EXE, key, "generate"])
    clauses = [list(map(int, row.split())) for row in raw.splitlines()]
    with Cadical300(bootstrap_with=clauses, with_proof=True) as solver:
        solver.conf_budget(6_000_000)
        if solver.solve_limited() is not False:
            raise RuntimeError(f"No refutation of {key}")
        proof = solver.get_proof()
    # A fresh verifier reconstructs the original formula from the profile.
    # Its only input from the solver is the proof stream.
    with subprocess.Popen([EXE, key, "verify"], stdin=subprocess.PIPE) as verifier:
        with verifier.stdin as pipe:
            for i in range(0, len(proof), 8192):
                pipe.write(("\n".join(proof[i:i + 8192]) + "\n").encode("ascii"))
    if verifier.returncode:
        raise RuntimeError(f"Proof failed for {key}")


if __name__ == "__main__":
    # An absent proof and the negation of a fixed source hit must both fail.
    for bad in (b"", b"-1 0\n"):
        result = subprocess.run(
            [EXE, "01/01", "verify"], input=bad, capture_output=True
        )
        if result.returncode != 1:
            raise RuntimeError("Negative control failed")
    # The longest proof runs alongside the other four.
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(solve, sorted(PROFILES, key=lambda p: p != "012/012")))
    print("PASS all five residual unit-effect profiles")
