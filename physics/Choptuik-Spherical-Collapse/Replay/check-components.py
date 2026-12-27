"""Run the 45 archived checks that do not depend on a fresh solver output tree."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess
import sys

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("directory", type=Path, help="the new directory created by prepare.py prepare")
ap.add_argument("--jobs", type=int, default=4)
ap.add_argument("--output", type=Path, help="new directory for the 45 logs and checks.json")
args = ap.parse_args()
root = args.directory.resolve()
if (root / ".checked").read_text() != "prepare\n" or args.jobs < 1:
    ap.error("use a prepared work directory and a positive job count")
out = args.output.resolve() if args.output else root / "components"
os.chdir(root / "rebuild")
driver = "review/whole-reconstruction-audit/recheck.py"
checks = list(runpy.run_path(driver)["checks"])
if len(checks) != 45:
    raise ValueError("unexpected component inventory")
subprocess.run([sys.executable, "-E", "-B", "-S", driver, "--out", str(out),
                "--jobs", str(args.jobs), "--work", "tmp/whole-audit-repeat", *checks], check=True)
print("All 45 component jobs returned zero. The 11 jobs that use fresh outputs require a full run.")
