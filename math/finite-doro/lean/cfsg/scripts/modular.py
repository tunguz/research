"""Check scripts/Full.lean with stock Lean using public CFSG imports.

Run after building DoroBridge and fetching upstream oleans. Source copies,
compiler output and logs are confined to .lake/modular. The local proof
bodies are kept intact. Only module boundaries and visibility change.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys

from lean_setup import write_setup

root = Path(__file__).resolve().parents[1]
scratch = root / ".lake/modular"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", "--jobs", type=int, default=4)
parser.add_argument("--locals-only", action="store_true", help="defer the final CFSG import")
parser.add_argument("--resume", action="store_true",
                    help="reuse previous local outputs if external dependencies have not changed")
parser.add_argument("--overlay", type=Path,
                    help="require both rebuilt upstream modules under this directory")
args = parser.parse_args()
if args.overlay is not None:
    args.overlay = args.overlay.resolve()
    for rel in ("CFSG/Statement.olean",
                "CFSG/HardMathSupport/Timmesfeld/Proving/SporadicOuterLeTwo.olean"):
        if not (args.overlay / rel).is_file():
            parser.error(f"missing rebuilt root {args.overlay / rel}")
    print(f"Using both rebuilt roots from {args.overlay}", flush=True)
scratch.mkdir(parents=True, exist_ok=True)
leanpath = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root,
                                   text=True).strip()
env = dict(os.environ, LEAN_PATH=str(scratch) + os.pathsep + leanpath)
cmd = ["lean", "-j2", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
graph = {}
sources = {}


def file(name, suffix):
    return Path(name.replace(".", "/") + suffix)


def prepare(name):
    if name in sources:
        return
    source = ((root / "scripts/Full.lean") if name == "Full" else
              (root.parent if name.startswith("DoroPilot.") else root) / file(name, ".lean"))
    text = source.read_text()
    header, body = text.split("\n\n", 1)
    original = body
    imports = re.findall(r"^import (\S+)", header, re.M)
    if not imports or re.search(r"^import ", body, re.M):
        raise ValueError(f"unexpected import block in {source}")
    deps = [n for n in imports if n.split(".")[0] in ("DoroPilot", "DoroIntegration")]
    if name == "Full":
        header = header.replace("import DoroIntegration", "public import DoroIntegration")
    else:
        header = re.sub(r"^import ", "public import ", header, flags=re.M)
    # A public definition must not mention private helpers in its exposed body.
    if name in {
        "DoroPilot.CanonicalTriality", "DoroPilot.CentralQuotient",
        "DoroPilot.D4Action", "DoroPilot.D4OrthogonalReflection",
        "DoroPilot.D4StatedMatrix", "DoroPilot.D4RootTriples",
    }:
        body = re.sub(r"^private (?=(?:noncomputable )?(?:def|abbrev|theorem|instance) )",
                      "", body, flags=re.M)
    if name in {
        "DoroPilot.D4Center", "DoroPilot.D4Similitude", "DoroPilot.D4Wall",
        "DoroPilot.ClassifiedGeneration", "DoroPilot.TrialityGeneration",
        "DoroPilot.PaigeAlgebra",
    }:
        body = re.sub(r"^private (?=(?:noncomputable )?(?:def|theorem) "
                      r"(?:norm_neg|frame_normalizes|left_cancel_adjoint|right_cancel_adjoint|"
                      r"pairWeyl|weight|sectionOf) )", "", body, flags=re.M)
    if re.sub(r"^private ", "", original, flags=re.M) != re.sub(r"^private ", "", body, flags=re.M):
        raise ValueError(f"unexpected source change in {source}")
    section = ("public section" if name in {"Full", "DoroIntegration.Linear"}
               else "@[expose] public section")
    # Recover the definitional reductions used by the original nonmodule files.
    unfold = {
        "DoroIntegration.Linear": ["Index", "Assembly.GraphTwisted", "Assembly.LieType"],
        "DoroIntegration.ReeSmall": ["Index"],
        "DoroIntegration.TrialityD4": ["Index"],
        "DoroIntegration.E6Twisted": ["Index"],
        "DoroIntegration.E6TwistedOdd": ["Index"],
        "DoroIntegration.ExceptionalEFG": ["Index"],
        "DoroIntegration.Catalogue": ["Index"],
        "DoroIntegration.Tits": ["Assembly.LieType"],
        "DoroIntegration": ["Classification"],
        "Full": ["Classification"],
    }
    for dep in unfold.get(name, []):
        header += f"\nimport all TauCeti.GroupTheory.SpecificGroups.CFSG.{dep}"
    sources[name] = "module\n" + header + "\n\n" + section + "\n\n" + body
    graph[name] = deps
    for dep in deps:
        prepare(dep)


def build(name):
    path = scratch / file(name, ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    obj = path.with_suffix(".olean")
    log = path.with_suffix(".log")
    same = path.exists() and path.read_text() == sources[name]
    if (args.resume and name != "Full" and same and
            all(path.with_suffix(ext).exists() for ext in
                (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")) and
            path.stat().st_mtime_ns <= obj.stat().st_mtime_ns and
            all((scratch / file(d, ".olean")).stat().st_mtime_ns <= obj.stat().st_mtime_ns
                for d in graph[name])):
        return "reused"
    obj.unlink(missing_ok=True)
    if not same:
        path.write_text(sources[name])
    options = []
    if name == "Full":
        setup = path.with_suffix(".setup.json")
        write_setup(name, setup, args.overlay)
        options.append(f"--setup={setup}")
    with log.open("w") as out:
        targets = ["-o", str(file(name, ".olean")), str(file(name, ".lean"))]
        result = subprocess.run(cmd + options + targets, cwd=scratch, env=env,
                                stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        obj.unlink(missing_ok=True)
        print(f"Failed {name}, see {log}\n" + log.read_text()[:1200], flush=True)
        return "failed"
    if name == "Full":
        output = log.read_text()
        print(output, flush=True)
        expected = {
            "CFSG.classification_finite_simple_groups",
            "CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds",
            "Doro.Imported.liebeck_of_full_cfsg", "Doro.Imported.hall_of_full_cfsg",
            "Doro.Imported.q0_of_full_cfsg", "Doro.Imported.finiteDoro_of_full_cfsg",
        }
        checks = re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
            output, re.M)
        if sorted(n for n, _ in checks) != sorted(expected):
            raise RuntimeError("missing or unexpected axiom reports")
        for theorem, items in checks:
            axioms = {a.strip() for a in items.split(",") if a.strip()}
            extra = axioms - {"propext", "Quot.sound", "Classical.choice"}
            if extra:
                raise RuntimeError(f"unexpected axioms in {theorem}: {extra}")
    return "built"


prepare("DoroIntegration" if args.locals_only else "Full")
sorter = TopologicalSorter(graph)
sorter.prepare()
failed = set()
running = {}
passed = 0
print(f"Checking {len(graph)} modules in {scratch}", flush=True)
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while sorter.is_active():
        for name in sorter.get_ready():
            running[pool.submit(build, name)] = name
        if not running:
            break
        for task in wait(running, return_when=FIRST_COMPLETED).done:
            name = running.pop(task)
            status = task.result()
            if status == "failed":
                failed.add(name)
            else:
                passed += 1
                print(f"[{passed}/{len(graph)}] {status} {name}", flush=True)
                sorter.done(name)

if passed != len(graph):
    sys.exit(f"{passed} passed, {len(failed)} failed, {len(graph)-passed-len(failed)} blocked")
