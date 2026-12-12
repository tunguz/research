"""Compile local Lean proofs against the unchanged task definitions.

No network requests. The authenticated challenge stays in official/, including
the assembled files generated here. See lean/README.md for setup and scope.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OFFICIAL = HERE.parent / "official"
TASK = OFFICIAL / "PC-003461"
CHALLENGE = TASK / "environment/task/files/lean/Challenge.lean"
MIRROR = TASK / "tests/verifier/lean/Challenge.lean"
CACHE = Path(os.environ.get("PC3461_CACHE", Path.home() / "Library/Caches/pc3461-lean"))
MATHLIB = CACHE / "mathlib"
BIN = CACHE / "lean-4.35.0-darwin_aarch64/bin"
TARGET = "biaxial_horizon_gamma_affine_of_regular_spherical_data"
SHA = "8a1121fcefb2b8549a8f099d4a5754d970f3d5a61c8fecadbb9985e04e1ea279"
MODULES = [
    "Data", "Axis", "Interior", "Restore", "Bounds", "Primitive", "Reduction",
    "Flow", "Profile", "Dirichlet", "Estimates", "Conflict", "Main", "Seed",
    "Positive", "Integral", "Smooth", "Solve", "TBounds", "Mean", "Beta",
    "Control", "Banach", "Mapping", "Existence",
]


def run(args, **kwargs):
    return subprocess.run(args, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, **kwargs)


def environment():
    if BIN.is_dir():
        os.environ["PATH"] = str(BIN) + os.pathsep + os.environ["PATH"]
    version = run(["lean", "--version"], check=True).stdout.strip()
    if "4.35.0," not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise SystemExit(f"Unexpected compiler: {version}")
    manifest = CHALLENGE.with_name("lake-manifest.json").read_bytes()
    if sha256(manifest).hexdigest() != "1ea5a71f83d7180a8909ef4469ad779435b678f129ccf453ef62b395af88471e":
        raise SystemExit("Unexpected dependency manifest")
    pins = json.loads(manifest)
    paths = []
    for row in pins["packages"]:
        if row["type"] != "git":
            continue
        path = MATHLIB if row["name"] == "mathlib" else MATHLIB / ".lake/packages" / row["name"]
        rev = run(["git", "rev-parse", "HEAD"], cwd=path, check=True).stdout.strip()
        if rev != row["rev"]:
            raise SystemExit(f"Wrong revision of {path}: {rev}")
        paths.append(str(path / ".lake/build/lib/lean"))
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    print(version, flush=True)


def source_parts():
    raw = CHALLENGE.read_bytes()
    if sha256(raw).hexdigest() != SHA or raw != MIRROR.read_bytes():
        raise SystemExit("Review required: unexpected challenge or different verifier copy")
    src = raw.decode()
    definitions, statement = src.split("open BiaxialHorizon in\ntheorem " + TARGET + " ")
    binders, conclusion = statement.removesuffix(" := by sorry\n").split(" :\n    ∃ ")
    # The three proof binders are unused in the proposition. Renaming
    # them avoids the unused-variable lint without changing the type.
    for name in ["nonzero", "regular", "vacuum"]:
        binders = binders.replace("(" + name + " :", "(_" + name + " :")
    for line in (HERE.parent / "SHA256SUMS").read_text().splitlines():
        digest, relative = line.split("  ", 1)
        if sha256((HERE.parent / relative).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed file in original research package: {relative}")
    catalog = json.loads((HERE.parent / "sources/PC-003461.json").read_text())
    for relative in ("instruction.md", "environment/task/task.md"):
        if catalog["statement"] not in (TASK / relative).read_text():
            raise SystemExit(f"Original problem differs in {relative}")
    scope = (TASK / "tests/verifier/problem.yaml").read_text()
    if catalog["checker_scope"] not in scope or f"theorems: [{TARGET}]" not in scope:
        raise SystemExit("Unexpected milestone or checker target")
    print("PASS  original catalog statement, task descriptions and checker scope match")
    return src, definitions, "∀ " + binders + ",\n    ∃ " + conclusion


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--only", nargs="+", choices=MODULES, help="compile selected fragments")
    mode.add_argument("--challenge", action="store_true", help="inspect only the original stub")
    args = parser.parse_args()
    src, definitions, prop = source_parts()
    environment()
    output = OFFICIAL / "audit"
    output.mkdir(mode=0o700, exist_ok=True)
    if args.challenge or not args.only:
        probe = output / "Original.lean"
        # Inspect the type in a separate process. The placeholder is never
        # in scope during compilation of the independent comparison proof.
        probe.write_text(src + "\n#print axioms " + TARGET + "\n" +
            "open BiaxialHorizon in\ndef CheckedTarget : Prop := " + prop +
            "\nopen Lean Elab Command Meta in\n" +
            "run_cmd liftTermElabM do\n" +
            "  let info ← getConstInfo ``" + TARGET + "\n" +
            "  unless ← isDefEq info.type (mkConst ``CheckedTarget) do\n" +
            '    throwError "Different target"\n')
        res = run(["lean", str(probe)])
        print(res.stdout, flush=True)
        if res.returncode or "sorryAx" not in res.stdout:
            raise SystemExit("Unexpected original result. Check the input and compiler.")
        print("PASS  Lean confirmed definitional equality with the registered proposition")
        strict = run(["lean", "-DwarningAsError=true", str(CHALLENGE)])
        if not strict.returncode or "declaration uses `sorry`" not in strict.stdout:
            raise SystemExit("Unexpected strict compilation result: " + strict.stdout)
        print(strict.stdout.strip())
        print("INCOMPLETE  strict compilation rejects the original placeholder", flush=True)
        if args.challenge:
            return 1
    parts = args.only or MODULES
    file = output / (("_".join(parts) if args.only else "Comparison") + ".lean")
    text = definitions + """
open Set Matrix BiaxialHorizon
open scoped ContDiff
noncomputable section
namespace PC3461

def AffineTarget : Prop :=
  """ + prop + "\n"
    for name in parts:
        print(f"{name} starts at line {text.count(chr(10))+3}", flush=True)
        text += f"\n-- {name}\n" + (HERE / (name + ".lean.inc")).read_text() + "\n"
    text += "\nend PC3461\nend\n"
    file.write_text(text)
    print(file, flush=True)
    command = ["lean", file.name] if args.only else [
        "lean", "-DwarningAsError=true", "-o", "Comparison.olean", file.name]
    res = run(command, cwd=output)
    print(res.stdout, end="")
    if res.returncode:
        return res.returncode
    if "sorryAx" in res.stdout or "declaration uses `sorry`" in res.stdout:
        return 1
    if not args.only:
        axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", res.stdout)
        expected = {"PC3461.homogeneous_seed", "PC3461.witness_of_fixed_point",
                    "PC3461.fixed_point_refutes_target", "PC3461.reduced_affine_of_positive",
                    "PC3461.analytic_existence", "PC3461.non_affine_exists",
                    "PC3461.not_affine_target"}
        if not expected <= {name for name, _ in axioms}:
            raise SystemExit("An expected theorem was not audited")
        for name, deps in axioms:
            if set(re.split(r",\s*", deps.strip())) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"Review unexpected dependencies of {name}")
        print(f"PASS  {len(axioms)} axiom reports use only permitted axioms", flush=True)
        os.environ["LEAN_PATH"] += os.pathsep + str(output)
        replay = run(["leanchecker", "--verbose", "Comparison"], cwd=output)
        print(replay.stdout, end="")
        if replay.returncode:
            return replay.returncode
        if "replaying Comparison" not in replay.stdout:
            raise SystemExit("Replay did not name the expected module")
        print("PASS  kernel replay of local proofs")
        print("PASS  unconditional non-affine existence and negation of the registered target")
    return 0


if __name__ == "__main__":
    sys.exit(main())
