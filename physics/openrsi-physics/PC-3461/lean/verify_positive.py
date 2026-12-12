"""Check the positive-Lambda classification against the original OrbitData.

Run python3 -B lean/verify_positive.py from PC-3461. This rebuilds the
pinned challenge comparison, then builds a separate set of modules in a
fresh private directory. Only compiler transcripts are intended for sharing.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

from replay_export import replay
from verify import HERE, OFFICIAL, environment, run


# Build in dependency order. Modules at the same level are independent.
LEVELS = (
    ("PositiveReduction", "PositiveProfiles", "PositiveTwist", "PositiveKerr"),
    ("PositiveSpin", "PositiveFlow", "PositiveSingle", "PositiveUnique"),
    ("PositiveNecessity",),
    ("PositiveReconstruction",),
    ("PositiveClassification",),
)
AUDIT = {
    "PositiveReduction": "energy entryP entryY flux positive_affine base",
    "PositiveProfiles": "profile normalized admissible axis",
    "PositiveTwist": "twist_conserved omega_deriv twist_sq",
    "PositiveKerr": "parameters radial_factorization",
    "PositiveSpin": "value",
    "PositiveFlow": "flow",
    "PositiveSingle": "g22_eq regular",
    "PositiveUnique": "gram",
    "Positive": "necessary identify unique_gram transfer strict_axes sufficient classification",
}
TARGETS = [f"PC3461.{ns}.{name}" for ns, names in AUDIT.items() for name in names.split()]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def checked(cmd, cwd):
    result = run(cmd, cwd=cwd)
    if result.returncode:
        raise SystemExit(result.stdout or f"{cmd[0]} exited with status {result.returncode}")
    return result.stdout


def build_and_check(directory):
    # Only the freshly checked Comparison module is brought into this build.
    shutil.copyfile(OFFICIAL / "audit/Comparison.olean", directory / "Comparison.olean")
    os.environ["LEAN_PATH"] += os.pathsep + str(directory)

    def compile_module(module):
        source = directory / (module + ".lean")
        shutil.copyfile(HERE / source.name, source)
        output = checked(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                          source.name], directory)
        print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
        return output

    outputs = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        for level in LEVELS:
            for output in pool.map(compile_module, level):
                print(output, end="", flush=True)
                outputs.append(output)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", "\n".join(outputs))
    names = {name for name, _ in reports}
    if names != set(TARGETS) or len(reports) != len(TARGETS):
        raise SystemExit(f"Unexpected axiom reports: {names ^ set(TARGETS)}")
    for name, deps in reports:
        if set(re.split(r",\s*", deps.strip())) - PERMITTED:
            raise SystemExit("Unexpected axioms for " + name)
    print(f"PASS  {len(reports)} positive-Lambda axiom reports", flush=True)
    module = "PositiveClassification"
    log = checked(["leanchecker", "--verbose", module], directory)
    if "replaying " + module not in log:
        raise SystemExit("Missing kernel replay of " + module)
    print("PASS  kernel replay of " + module, flush=True)
    replay(directory, module, TARGETS)


def main():
    print("Rechecking challenge definitions, statement and base module", flush=True)
    base = checked([sys.executable, "-B", "lean/verify.py"], HERE.parent)
    if "PASS  kernel replay of local proofs" not in base:
        raise SystemExit("Missing kernel replay of Comparison")
    print("PASS  fresh build and kernel replay of Comparison")
    environment()
    audit = OFFICIAL / "audit"
    print("Comparison.lean SHA256", sha256((audit / "Comparison.lean").read_bytes()).hexdigest(),
          flush=True)
    with TemporaryDirectory(dir=audit) as directory:
        build_and_check(Path(directory))


if __name__ == "__main__":
    main()
