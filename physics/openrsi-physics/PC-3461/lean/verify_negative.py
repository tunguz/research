"""Check the negative-Lambda classification against the original OrbitData.

Run python3 -B lean/verify_negative.py from PC-3461. The base proof is
rebuilt first. Classification modules and exports stay in a fresh private
directory, with no access to old classification builds via LEAN_PATH.
Add --sign to include the proposed two-sign affineness criterion.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import CycleError, TopologicalSorter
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


MODULE = "NegativeClassification"
# Explicitly require the main declarations even if a #print line disappears.
# Additional reports are checked against the same axiom policy and exported.
CORE = {
    "PositiveReduction": "energy entryP entryY flux positive_affine base",
    "PositiveTwist": "twist_conserved omega_deriv twist_sq",
    "PositiveUnique": "gram",
    "NegativeTwist": "current_deriv nonzero",
    "Negative": ("System.interior realize System.base_pos necessary System.congr unique "
                 "classification Represents.reduced parameters range normalized_iff unique_gram "
                 "non_affine Opposite.symm opposite_iff affine_iff off_locus"),
    "NegativeAffine": "affine_iff",
    "NegativeJet": "first second second_zero_iff",
    "NegativeLens": "cyclic projections order identity_iff classify flip_map flip_iff",
    "NegativeMean": "averages strict bound saturation",
    "NegativeReversal": "reflect reflect_iff",
    "NegativeSection": "crossing near_axis",
    "NegativeJunction": "glue",
    "NegativeBound": "warp_lt sharp",
    "NegativeNormalization": "scale normalize normalize_iff reparametrize rebase unitSlope",
    "NegativeMatching": "opposite_iff scaled_energy shell_of_flow rescale reciprocal_chart crossing",
    "NegativeEstimates": "slope_bound delta",
    "NegativeFlux": "bound delta",
    "NegativeGronwall": "lower vanish",
    "NegativeLipschitz": "bound",
}


def build_levels(directory, root=MODULE):
    """Follow the local imports of the final module back to Comparison."""
    graph = {}
    pending = [root]
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        source = directory / (name + ".lean")
        if not (HERE / source.name).is_file():
            raise SystemExit("Missing Lean source: " + source.name)
        shutil.copyfile(HERE / source.name, source)
        imports = set()
        for line in source.read_text().splitlines():
            words = line.partition("--")[0].split()
            if words and words[0] == "import":
                imports.update(words[1:])
        imports.discard("Comparison")
        for dep in imports:
            if not re.fullmatch(r"(?:Positive|Negative)\w+", dep):
                raise SystemExit(f"Unexpected import {dep} in {source.name}")
        graph[name] = imports
        pending.extend(imports)
    order = TopologicalSorter(graph)
    try:
        order.prepare()
    except CycleError as exc:
        raise SystemExit(f"Cyclic Lean imports: {exc}") from exc
    while order.is_active():
        level = sorted(order.get_ready())
        yield level
        order.done(*level)


def audit_reports(outputs):
    expected = {f"PC3461.{ns}.{name}" for ns, names in CORE.items() for name in names.split()}
    if "NegativeUniqueness" not in outputs:
        raise SystemExit("The classification must import NegativeUniqueness")
    targets = set()
    for module, output in outputs.items():
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        if not reports:
            raise SystemExit("Missing axiom reports in " + module)
        for name, deps in reports:
            if name in targets:
                raise SystemExit("Duplicate axiom report for " + name)
            if set(re.split(r",\s*", deps.strip())) - PERMITTED:
                raise SystemExit("Unexpected axioms for " + name)
            targets.add(name)
    if expected - targets:
        raise SystemExit(f"Missing axiom reports: {sorted(expected - targets)}")
    print(f"PASS  {len(targets)} negative-Lambda axiom reports", flush=True)
    return sorted(targets)


def build_and_check(directory, *, sign=False):
    root = "SignCriterion" if sign else MODULE
    shutil.copyfile(OFFICIAL / "audit/Comparison.olean", directory / "Comparison.olean")
    os.environ["LEAN_PATH"] += os.pathsep + str(directory)

    def compile_module(module):
        source = directory / (module + ".lean")
        output = checked(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                          source.name], directory)
        print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
        return output

    outputs = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for level in build_levels(directory, root):
            for module, output in zip(level, pool.map(compile_module, level)):
                print(output, end="", flush=True)
                outputs[module] = output
    targets = audit_reports(outputs)
    if sign and "PC3461.affineness_iff_positive" not in targets:
        raise SystemExit("Missing affineness criterion")
    for module in dict.fromkeys((MODULE, root)):
        log = checked(["leanchecker", "--verbose", module], directory)
        if "replaying " + module not in log:
            raise SystemExit("Missing kernel replay of " + module)
        print("PASS  kernel replay of " + module, flush=True)
    replay(directory, root, targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", action="store_true",
                        help="also check the proposed replacement statement for both signs")
    args = parser.parse_args()
    print("Rechecking challenge definitions, statement and base module", flush=True)
    base = checked([sys.executable, "-B", "lean/verify.py"], HERE.parent)
    if "PASS  kernel replay of local proofs" not in base:
        raise SystemExit("Missing kernel replay of Comparison")
    print("PASS  fresh build and kernel replay of Comparison", flush=True)
    environment()
    audit = OFFICIAL / "audit"
    print("Comparison.lean SHA256", sha256((audit / "Comparison.lean").read_bytes()).hexdigest(),
          flush=True)
    with TemporaryDirectory(dir=audit) as directory:
        build_and_check(Path(directory), sign=args.sign)


if __name__ == "__main__":
    main()
