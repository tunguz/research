"""Rebuild and kernel-replay projection and peak results without the gated task."""

import json
import os
import re
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

from replay_export import replay
from verify import BIN, HERE, MATHLIB

REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MANIFEST = "6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147"
PREFIX = "PC3461.Projection."
MODULES = {
    "FullProjection": ["signedGraph"],
    "FullProjectionSection": [
        "directional",
        "Section.proper",
        "Section.reciprocal",
        "Section.bothGraphs",
        "Section.unique",
    ],
    "FullProjectionBand": [
        "Band.tested_grad",
        "Band.eventualMargin",
        "Band.cutoffBound",
        "Band.finiteGradient",
        "Band.liftOfGrad",
        "Band.regularTail",
    ],
    "PeakEnclosure": [
        "Peak.rescale",
        "Peak.tangent",
        "Peak.unique",
        "Peak.enclosure",
        "Peak.peakBounds",
    ],
    "EffectivePassage": [
        "Passage.energy_nonneg",
        "Passage.energy_lower",
        "Passage.persist",
        "Passage.cellCost",
        "Passage.lengthBound",
        "Passage.fixedSign",
        "Passage.passage",
    ],
    "EffectivePassageODE": [
        "Passage.speeds",
        "Passage.rates",
        "Passage.controlledOfEquations",
        "Passage.passageOfEquations",
    ],
    "FiveEntropy": [
        "Five.dual_upper",
        "Five.entropy",
        "Five.gain",
        "Five.bessel",
        "Five.weighted",
    ],
    "FiveProjection": [
        "Five.quadratic",
        "Five.barrier",
        "Five.sigma_lt",
        "Five.radius_lt",
        "Five.first",
        "Five.second",
        "Five.capture",
    ],
    "FiveJacobi": [
        "Five.resonant",
        "Five.lowerMoment",
        "Five.kernel_le",
        "Five.updates",
        "Five.coarse",
        "Five.refined",
        "Five.globalRadius",
    ],
    "FiveWide": [
        "Five.shiftedResonant",
        "Five.shiftedLower",
        "Five.shiftedUpdates",
        "Five.shiftedBarrier",
        "Five.shiftedCapture",
        "Five.fullRadius",
    ],
    "FiveAnnulus": [
        "Five.schwarz",
        "Five.annulus",
        "Five.inner",
        "Five.logLevel",
        "Five.chartCapture",
    ],
    "ThreeAnnulus": [
        "Three.seed_pos",
        "Three.cutoff_lt",
        "Three.logValue_strict",
        "Three.log_cutoff",
        "Three.schwarz",
        "Three.barrier_convex",
        "Three.annulus",
        "Three.chartCapture",
    ],
    "ThreePeak": [
        "Three.Surface.represent",
        "Three.Surface.disk_convex",
        "Three.Surface.concavity",
        "Three.Surface.localToDisk",
        "Three.Surface.globalPeak",
        "Three.Surface.maximum",
    ],
    "ThreeTopology": [
        "Three.Surface.chordAbove",
        "Three.Surface.convexParams",
        "Three.Surface.upperImage",
        "Three.Surface.pathConnected",
        "Three.Surface.completed",
        "Three.Surface.attached",
        "Three.Surface.upperRange",
        "Three.Surface.angularRange",
    ],
    "OneVariance": ["One.matrix", "One.entries", "One.estimate", "One.meanBarrier"],
    "OneResidual": ["One.monotone", "One.compare", "One.improve", "One.fromBox"],
    "OneGrid": ["One.Grid.leaf"],
    "OneCover": ["One.Grid.cover"],
    "OneCells": ["One.Grid.checked", "One.Grid.residual"],
    "OneCapCells": ["One.Grid.capChecked", "One.Grid.capResidual"],
    "OneBarrier": [
        "One.initial",
        "One.radius",
        "One.polynomial",
        "One.variance",
        "One.outside",
    ],
    "ZeroEntropy": [
        "Zero.obstruction",
        "Zero.logBound",
        "Zero.dual",
        "Zero.pointwise",
        "Zero.retained",
        "Zero.centered",
    ],
    "ZeroDisk": [
        "Zero.warp",
        "Zero.energy",
        "Zero.smallVariance",
        "Zero.radius",
        "Zero.schwarz",
        "Zero.barrier",
        "Zero.annulus",
        "Zero.capture",
    ],
    "ZeroWide": [
        "Zero.Wide.deficit",
        "Zero.Wide.energy",
        "Zero.Wide.first",
        "Zero.Wide.second",
        "Zero.Wide.schwarz",
        "Zero.Wide.barrier",
        "Zero.Wide.meanCapture",
        "Zero.Wide.exclude",
        "Zero.Wide.annuli",
        "Zero.Wide.capture",
    ],
    "StripAttachment": [
        "Strip.onPath",
        "Strip.attached",
        "Strip.detached",
        "Strip.deficit",
        "Strip.belowSeed",
    ],
    "OneCap": [
        "One.Cap.meanBound",
        "One.Cap.entropySize",
        "One.Cap.start",
        "One.Cap.corner",
    ],
    "AdjacentCaps": ["Adjacent.small", "Adjacent.apart", "Adjacent.meet"],
    "OverlapSlope": [
        "Overlap.cauchy",
        "Overlap.Disk.bound",
        "Overlap.angular",
        "Overlap.slopeBound",
        "Overlap.direction",
        "Overlap.curvature",
        "Overlap.rotation",
        "Overlap.noReturn",
        "Overlap.Lift.cross",
        "Overlap.Lift.next",
        "Overlap.Lift.two",
    ],
    "FixedAxis": ["Axis.crossing", "Axis.greatest", "Axis.selection"],
    "AxisVolterra": [
        "Volterra.mass",
        "Volterra.avg_bound",
        "Volterra.contract",
        "Volterra.unique",
    ],
    "AxisEstimate": [
        "Volterra.guard",
        "Volterra.regular_bound",
        "Volterra.regular_rule",
        "Volterra.regular_forward",
        "Volterra.regular_inverse",
        "Volterra.divided_guard",
        "Volterra.divided_bound",
        "Volterra.divided_rule",
        "Volterra.divided_forward",
    ],
    "AxisHolomorphic": [
        "Volterra.hol_closed",
        "Volterra.hol_convex",
        "Volterra.step_eq",
        "Volterra.step_hol",
        "Volterra.solution_hol",
        "Volterra.analytic_regular",
        "Volterra.analytic_divided",
    ],
    "AxisTaylor": [
        "Volterra.extend_cont",
        "Volterra.term_small",
        "Volterra.general_tail",
        "Volterra.degree62",
    ],
    "AxisInverse": [
        "Volterra.regular_affine",
        "Volterra.along",
        "Volterra.inverse_solution",
        "Volterra.at_origin",
        "Volterra.cut_admissible",
        "Volterra.recovers",
        "Volterra.ratio_control",
        "Volterra.ratio_negative",
        "Volterra.first_deriv",
        "Volterra.last_deriv",
        "Volterra.ratio_initial",
        "Volterra.real_regular",
        "Volterra.real_divided",
        "Volterra.real_point",
    ],
    "MiddleStep": [
        "Middle.fence_deriv",
        "Middle.fence_le",
        "Middle.tube",
        "Middle.step_error",
        "Middle.power_defect",
        "Middle.flow_lip",
        "Middle.tail_defect",
        "Middle.certified_step",
        "Middle.candidate_deriv",
        "Middle.recurrence_step",
    ],
    "MiddleContinue": [
        "Middle.bounded_exists",
        "Middle.clip_mem",
        "Middle.clip_eq",
        "Middle.clip_lip",
        "Middle.clipped_lip",
        "Middle.clipped_scaled_lip",
        "Middle.clipped_exists",
        "Middle.candidate_box",
        "Middle.step_radius",
        "Middle.box_nonneg",
        "Middle.tube_clip",
        "Middle.exists_step",
        "Middle.continue_step",
        "Middle.vary_rows",
        "Middle.vary_amplitude",
        "Middle.perturbed_step",
        "Middle.nearby_step",
    ],
    "MiddlePolynomial": [
        "Middle.curve_coeff",
        "Middle.curve_eval",
        "Middle.curve_degree",
        "Middle.curve_product",
        "Middle.flow_coeff",
        "Middle.flow_eval",
        "Middle.flow_degree",
        "Middle.field_coefficients",
        "Middle.update_congr",
        "Middle.field_low",
        "Middle.jet_prior",
        "Middle.jet_start",
        "Middle.jet_recurrence",
        "Middle.jet_unique",
        "Middle.step_of_recurrence",
        "Middle.jet_data",
        "Middle.polynomial_step",
    ],
    "MiddleChain": [
        "Middle.solves_point",
        "Middle.solves_congr",
        "Middle.solves_union",
        "Middle.glue_steps",
        "Middle.local_mem",
        "Middle.local_start",
        "Middle.local_end",
        "Middle.unscale_step",
        "Middle.linked_step",
        "Middle.chain_order",
        "Middle.chain_steps",
        "Middle.solves_unique",
        "Middle.solves_prefix",
        "Middle.chain_enclosures",
    ],
    "UniformShot": [
        "Shot.ratio",
        "Shot.collinear",
        "Shot.speed",
        "Shot.levels",
        "Shot.comparison",
        "Shot.Orbit.half",
        "Shot.Orbit.length",
    ],
}


def command(args, cwd):
    proc = run(args, cwd=cwd, text=True, stdout=-1, stderr=-2)
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Failed {args}")
    return proc.stdout.strip()


def setup(directory):
    if BIN.is_dir():
        os.environ["PATH"] = str(BIN) + os.pathsep + os.environ["PATH"]
    version = command(["lean", "--version"], directory)
    if (
        "4.35.0," not in version
        or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version
    ):
        raise SystemExit(f"Unexpected Lean version {version}")
    print(version, flush=True)
    manifest = (MATHLIB / "lake-manifest.json").read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST:
        raise SystemExit("Unexpected Mathlib dependency manifest")
    paths = [str(directory)]
    deps = [(MATHLIB, REVISION)]
    for row in json.loads(manifest)["packages"]:
        deps.append((MATHLIB / ".lake/packages" / row["name"], row["rev"]))
    for folder, revision in deps:
        if command(["git", "rev-parse", "HEAD"], folder) != revision:
            raise SystemExit(f"Unexpected dependency version in {folder}")
        paths.append(str(folder / ".lake/build/lib/lean"))
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    print("Mathlib", REVISION, flush=True)


def check(directory, name, targets):
    source = directory / (name + ".lean")
    copyfile(HERE / source.name, source)
    print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
    output = command(
        ["lean", "-DwarningAsError=true", "-o", name + ".olean", source.name], directory
    )
    print(output, flush=True)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if sorted(t for t, _ in reports) != sorted(targets):
        raise SystemExit(f"Missing or unexpected axiom reports for {name}")
    for theorem, deps in reports:
        if set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms for {theorem}")
    replay_log = command(["leanchecker", "--verbose", name], directory)
    if f"replaying {name}" not in replay_log:
        raise SystemExit(f"Kernel replay missing for {name}")
    print("PASS kernel replay", name, flush=True)


def main():
    with TemporaryDirectory(prefix="pc3461-projection-") as tmp:
        directory = Path(tmp)
        setup(directory)
        targets = []
        for name, items in MODULES.items():
            batch = [PREFIX + t for t in items]
            check(directory, name, batch)
            targets.extend(batch)
        # Export all the compiled modules together through an import-only file.
        root = "ProjectionReplay"
        (directory / (root + ".lean")).write_text(
            "".join(f"import {name}\n" for name in MODULES)
        )
        command(
            ["lean", "-DwarningAsError=true", "-o", root + ".olean", root + ".lean"],
            directory,
        )
        replay(directory, root, targets)


if __name__ == "__main__":
    main()
