"""Check all reported axioms and optionally replay local modules in the kernel."""
import argparse
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--replay", action="store_true", help="also replay all local libraries")
args = parser.parse_args()


def run(*command):
    result = subprocess.run(["lake", "env", *command], cwd=root, text=True,
                            env={"LEAN_NUM_THREADS": "3", **os.environ},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


source = root / "scripts/Check.lean"
requested = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
output = run("lean", str(source))
reported = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    output, re.M)
if not requested or sorted(requested) != sorted(name for name, _ in reported):
    raise SystemExit("Missing or unexpected declarations\n" + output)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, items in reported:
    extra = {a.strip() for a in items.split(",") if a.strip()} - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms in {name} {extra}")
print(f"Signatures and {len(reported)} axiom checks passed.", flush=True)

if args.replay:
    subprocess.run(["lake", "env", "python3", "-B", "scripts/replay.py"], cwd=root, check=True)
