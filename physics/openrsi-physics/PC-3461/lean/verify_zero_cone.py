"""Rebuild and replay the order-zero fixed-slope calculation from an empty directory.

The dependency pins and export checkers match verify_projection.py.
"""

from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import re

from replay_export import replay
from verify_projection import HERE, command, setup

NAMESPACE = "PC3461.Projection.Zero.Cone."
TARGETS = {
    "ZeroConeSchur": ["sound5"],
    "ZeroConeVertices": ["checked", "vertex_pos"],
    "ZeroConeMatrix": ["box", "positive"],
    "ZeroConeGrowth": [
        "energy_deriv", "Variation.growth", "OnRay.exponential_bound", "OnRay.unbounded",
    ],
    "ZeroConeForward": [
        "Return.acceleration", "Return.barrier", "Return.u_upper",
        "Return.a_upper", "Return.v_upper", "Return.t_upper",
    ],
    "ZeroConeCap": ["Linear.ray", "Cap.limit", "cap_obstruction", "fixed_slope_test"],
    "ZeroConeCorrect": ["Elapsed.correct", "terminal_test"],
    "ZeroConeCover": [
        "Jet.bounds", "radial_cover", "panels", "ridge_cover", "Terminal.success", "one_end",
    ],
}


def check(directory, module, expected):
    source = directory / (module + ".lean")
    copyfile(HERE / source.name, source)
    print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
    output = command(
        ["lean", "-DwarningAsError=true", "-o", module + ".olean", source.name], directory
    )
    print(output, flush=True)
    reports = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output
    )
    if sorted(t for t, _ in reports) != sorted(expected):
        raise SystemExit(f"Missing or unexpected axiom reports for {module}")
    for name, dependencies in reports:
        if name == NAMESPACE + "checked" and dependencies:
            raise SystemExit("The integer checks must reduce without axioms")
        if dependencies and set(re.split(r",\s*", dependencies)) - {
            "propext", "Classical.choice", "Quot.sound"
        }:
            raise SystemExit(f"Unexpected axioms for {name}")
    kernel = command(["leanchecker", "--verbose", module], directory)
    if f"replaying {module}" not in kernel:
        raise SystemExit(f"Kernel replay missing for {module}")
    print("PASS kernel replay", module, flush=True)


def main():
    with TemporaryDirectory(prefix="pc3461-zero-cone-") as tmp:
        directory = Path(tmp)
        setup(directory)
        names = []
        for module, targets in TARGETS.items():
            batch = [NAMESPACE + t for t in targets]
            check(directory, module, batch)
            names.extend(batch)
        root = "ZeroConeReplay"
        (directory / (root + ".lean")).write_text(
            "".join(f"import {module}\n" for module in TARGETS)
        )
        command(
            ["lean", "-DwarningAsError=true", "-o", root + ".olean", root + ".lean"],
            directory,
        )
        replay(directory, root, names)


if __name__ == "__main__":
    main()
