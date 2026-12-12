"""Reproduce the independent exact checks used in NEGATIVE.md."""
from pathlib import Path
import subprocess
import sys

import sympy

CHECKS = (
    "replay.py",
    "check_negative_matching.py",
    "check_flow.py",
    "check_positive_reduction.py",
    "check_statement.py",
    "check_spacetime_flow.py",
    "check_geometry.py",
    "check_kerr_twist.py",
    "check_positive_isometries.py",
    "check_modes.py",
)


def main():
    print("SymPy", sympy.__version__, flush=True)
    for script in CHECKS:
        print(script, flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=Path(__file__).resolve().parent,
                       check=True)


if __name__ == "__main__":
    main()
