"""Rebuild Comparison, check the non-Kerr lemmas, and replay their export.

Requires the same pinned inputs as verify.py. Generated modules remain under
official/audit. Run from PC-3461 with python3 -B lean/verify_nonkerr.py.
"""
from hashlib import sha256
import os
import re
import shutil
import sys

from replay_export import replay
from verify import HERE, OFFICIAL, environment, run


TARGETS = ["PC3461.NonKerr." + name for name in (
    "diagnostic_formula", "affine_diagnostic", "local_obstruction",
    "null_rotation_forces_zero", "obstructed_solution",
)]


def checked(args, cwd):
    result = run(args, cwd=cwd)
    if result.returncode:
        raise SystemExit(result.stdout)
    return result.stdout


def main():
    print("Rechecking the original challenge, construction and axiom audit", flush=True)
    base = checked([sys.executable, "-B", "lean/verify.py"], HERE.parent)
    if "PASS  kernel replay of local proofs" not in base:
        raise SystemExit("Comparison replay missing")
    print("PASS  fresh build and kernel replay of Comparison")
    environment()
    audit = OFFICIAL / "audit"
    os.environ["LEAN_PATH"] += os.pathsep + str(audit)
    shutil.copyfile(HERE / "NonKerr.lean", audit / "NonKerr.lean")
    for name in ("Comparison.lean", "NonKerr.lean"):
        print(name, "SHA256", sha256((audit / name).read_bytes()).hexdigest(), flush=True)
    output = checked(["lean", "-DwarningAsError=true", "-o", "NonKerr.olean",
                      "NonKerr.lean"], audit)
    print(output, end="", flush=True)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if {name for name, _ in reports} != set(TARGETS):
        raise SystemExit("Missing or unexpected axiom report")
    for name, deps in reports:
        if set(re.split(r",\s*", deps.strip())) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axioms for " + name)
    log = checked(["leanchecker", "--verbose", "NonKerr"], audit)
    if "replaying NonKerr" not in log:
        raise SystemExit("NonKerr replay missing")
    print("PASS  kernel replay of NonKerr and all five axiom checks", flush=True)
    replay(audit, "NonKerr", TARGETS)


if __name__ == "__main__":
    main()
