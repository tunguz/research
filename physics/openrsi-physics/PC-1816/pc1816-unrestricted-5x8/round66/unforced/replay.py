"""Generate a proof with PySAT and require a fresh C++ verifier to accept it."""
import subprocess
import sys

from pysat.solvers import Cadical300

exe = sys.argv[1]
# No proof and an unjustified immediate contradiction both fail.
for bad in (b"", b"0\n"):
    control = subprocess.run([exe, "verify"], input=bad, capture_output=True)
    if control.returncode != 1:
        raise RuntimeError("negative control failed")
data = subprocess.check_output([exe, "generate"])
clauses = [list(map(int, row.split())) for row in data.splitlines()]
print(f"{len(clauses)} clauses", flush=True)
with Cadical300(bootstrap_with=clauses, with_proof=True) as solver:
    solver.conf_budget(4_000_000)
    if solver.solve_limited() is not False:
        raise RuntimeError("missing refutation")
    proof = solver.get_proof()
    print(f"Generated {len(proof)} proof lines", flush=True)

with subprocess.Popen([exe, "verify"], stdin=subprocess.PIPE) as verifier:
    with verifier.stdin as stream:
        for n in range(0, len(proof), 8192):
            stream.write(("\n".join(proof[n:n+8192]) + "\n").encode("ascii"))
if verifier.returncode:
    raise RuntimeError("refutation failed")
