"""Verify the AdS endpoint and local geometry proofs in ADS_VERIFICATION.md.

Run python3 -B lean/verify_ads.py from PC-3461 with the pinned challenge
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
    ("AdSAverage", "AdSImplicit", "AdSInverse", "AdSOrbit", "AdSPaths", "AdSPicard", "NonKerr"),
    ("AdSChart", "AdSDisk", "AdSFlux", "AdSResponse", "AdSUniqueField", "LensBoost"),
    ("AdSGeometryFrame", "AdSUnique", "AdSVolterra"),
    ("AdSEndpoint", "AdSGeometryBracket"),
    ("AdSFamily", "AdSGeometryPair"),
    ("AdSGeometryLeaves", "AdSSection", "AdSUniform"),
    ("AdSTwist", "AdSVelocity"),
    ("AdSBoost", "AdSNormal", "AdSThird", "AdSWeight"),
    ("AdSChange", "AdSJet", "AdSRiemann"),
    ("AdSPull",),
    ("AdSLocal",),
    ("AdSResolution",),
)
AUDIT = {
    "AdSAverage": "radial avg_zero bound delta cont real primitive diff",
    "AdSBoost": "smooth fixed differential localIso",
    "AdSChange": "natural",
    "AdSChart": "chart",
    "AdSDisk": "solve",
    "AdSEndpoint": "regular_sources uniform existence",
    "AdSGeometry": (
        "LeafIso.bracket LeafIso.jac_deriv of_dense LeafIso.onto LeafIso.horizontal "
        "LeafIso.leaves Profile.isometry pair LeafIso.area LeafIso.orientation "
        "LeafIso.warp LeafIso.angular_part recover"
    ),
    "AdSImplicit": "solve",
    "AdSInverse": "invert",
    "AdSJet": "Smooth.first Smooth.second Smooth.symm first second natural",
    "AdSLocal": "Patch.curvature Patch.invariant pair",
    "AdSNormal": "nondegenerate sym_d sym_dd connection_n connection_l normal",
    "AdSOrbit": "realize RightGerm.unique Germ.right Germ.unique",
    "AdSPaths": (
        "flux sample_val avg_apply norm_avg avg_const avg_at_zero avg_zero near tracks "
        "scales primitive"
    ),
    "AdSPicard": "fixed",
    "AdSResolution": "axis shooting",
    "AdSResponse": "limit equation family inv_at analytic response uniform_eqns eventual_eqns",
    "AdSRiemann": "exists_curvature",
    "AdSSection": "origin invert speed actual",
    "AdSThird": "sym",
    "AdSTwist": "null_frame mixed pair",
    "AdSUniqueField": "Flow.limit unique",
    "AdSVolterra": "local_bounds Local.bounds family",
    "AdSWeight": "preserves",
    "LensBoost": "null_rotation kernel vertical_iff",
    "NonKerr": (
        "diagnostic_formula affine_diagnostic local_obstruction null_rotation_forces_zero "
        "obstructed_solution"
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
    print(f"PASS  {len(reports)} AdS endpoint and isometry axiom reports", flush=True)
    module = "AdSResolution"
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
