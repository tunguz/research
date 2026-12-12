"""Verify the classification of period lattices and isometries in LENS_SPACES.md.

Run python3 -B lean/verify_lens.py from PC-3461 with the pinned challenge
installed. Only compiler transcripts are shared. The generated Comparison
module and kernel exports stay in the private audit directory.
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
from verify import HERE, OFFICIAL, environment
from verify_positive import PERMITTED, checked


# Build in dependency order. Modules at the same level are independent.
LEVELS = (
    ("NonKerr", "NegativeLens", "LensAxes", "LensHomogeneous", "LensInterval"),
    ("LensRods", "LensTorus", "LensLabels", "LensBoost"),
    ("LensMaps", "LensLattice"),
    ("LensSingle",),
    ("LensClassification",),
)
AUDIT = {
    "NonKerr": (
        "diagnostic_formula affine_diagnostic local_obstruction "
        "null_rotation_forces_zero obstructed_solution"
    ),
    "NegativeLens": "cyclic projections order identity_iff classify flip_map flip_iff",
    "LensAxes": "unique Match.transport",
    "LensBoost": "null_rotation kernel vertical_iff",
    "Lens": "single_labels reversed_labels independent twisting_iff single_iff",
    "LensHomogeneous": "necessary conjugate_iff",
    "LensInterval": "rigidity interval warp affine_warp",
    "LensLabels": (
        "reflect_map both_signs coordinates bijective action_map determined "
        "signed_iff classification"
    ),
    "LensLattice": (
        "classify_discrete surjective periods_iff primitive_preimage recover "
        "primitive_iff index lattice_formula map_lattice admissible "
        "identity_iff classify flip_map flip_iff finite_phases finite_index "
        "periods_discrete lattice_discrete"
    ),
    "LensMaps": "of_single reversed single",
    "LensRods": "of_profile twisting single",
    "LensSingle": (
        "mirror_involutive linear_apply phase_involutive reduce_mirror deck_map "
        "deck_iff lattice_map lattice_iff swapped_iff conjugate_mem "
        "conjugate_involutive conjugate_rotate orbit_iff"
    ),
    "LensTorus": (
        "rotate_zero rotate_add rotate_mem free_iff torsion_injective "
        "in_torsion order deck_free identity_iff classify cyclic flip_map "
        "flip_iff reflect_mem reflect_involutive reflect_rotate"
    ),
}
TARGETS = [f"PC3461.{ns}.{name}" for ns, names in AUDIT.items() for name in names.split()]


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
    print(f"PASS  {len(reports)} lens-space and isometry axiom reports", flush=True)
    module = "LensClassification"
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
