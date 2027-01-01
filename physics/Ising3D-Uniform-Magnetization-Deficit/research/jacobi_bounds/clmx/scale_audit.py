"""Rebuild and audit the critical cubic scaling-limit corollary and its finite-volume inputs."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from exports import AXIOMS, BUILTINS, PRIM, PROOF, STMT, WORK
import fetch
from rv_audit import digest, environment, hashes

SRC = Path(__file__).resolve().parent
OUT = WORK / "scale-audit"
LEAN = ["lean", "-j2", "-s262144"]
ROOT = "ScaleLimit"
REF = "ScaleStatement"
TARGET = "Ising3D.scaling_limit_deficit"
CHECK = """
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ScaleStatement
import ScaleLimit

open Lean Elab Command
set_option maxHeartbeats 1200000

example : Ising3D.expected_scaling_limit := Ising3D.scaling_limit_deficit

run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? ``Ising3D.scaling_limit_deficit
    | throwError "Missing scaling-limit theorem"
  let some (.defnInfo ref) := env.find? ``Ising3D.expected_scaling_limit
    | throwError "Missing independent definition"
  unless ← liftTermElabM (Meta.isDefEq th.type ref.value) do
    throwError "Scaling-limit theorem statement differs from the independent reference"
  logInfo "Matched the independently compiled scaling-limit proposition"
  let axs ← collectAxioms th.name
  unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError m!"Unexpected axiom at {th.name}, got {axs}"
  logInfo m!"{th.name} checked with {axs}"
"""


def check_pins():
    # fetch.py uses detached checkouts. Its 'sources' stage also checks tracked changes.
    for folder, expected in [(PROOF, fetch.PROOF), (STMT, fetch.STATEMENT)]:
        if (folder / ".git/HEAD").read_text().strip() != expected:
            raise RuntimeError(f"Expected the pinned checkout {folder.name} at {expected}")
        print(folder.name, expected)


def sources():
    """Follow all local imports from the theorem and its separate reference."""
    graph = {}
    for entry in (ROOT, REF):
        todo = [entry]
        while todo:
            name = todo.pop()
            if name in graph:
                continue
            src = (SRC / f"{name}.lean").read_text()
            imports = re.findall(r"^(?:public )?import (?:all )?([\w.]+)", src, re.M)
            graph[name] = [m for m in imports if (SRC / f"{m}.lean").is_file()]
            todo.extend(graph[name])
        if entry == ROOT and REF in graph:
            raise RuntimeError("The theorem imported the reference")
    if graph[REF]:
        raise RuntimeError("The independent reference must use only upstream definitions")
    return graph


def build():
    graph = sources()
    original = hashes(graph)
    directory = Path(tempfile.mkdtemp(dir=OUT, prefix="local-"))
    env = environment(directory)

    def compile_module(m):
        subprocess.run(LEAN + ["-o", directory / f"{m}.olean", f"{m}.lean"],
                       cwd=SRC, env=env, check=True)

    order = TopologicalSorter(graph)
    order.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=int(os.getenv("SCALE_JOBS", "4"))) as pool:
        while order.is_active():
            for m in order.get_ready():
                print("Checking", m, original[m])
                pending[pool.submit(compile_module, m)] = m
            for result in wait(pending, return_when=FIRST_COMPLETED).done:
                result.result()
                order.done(pending.pop(result))
    subprocess.run(LEAN + ["--stdin"], input=CHECK, text=True, env=env, cwd=OUT, check=True)
    if hashes(sources()) != original:
        raise ValueError("Local sources changed during build")
    state = {"dir": directory.name, "sources": original}
    (OUT / "build.json").write_text(json.dumps(state, indent=2))
    print("Checked", len(graph), "local modules including the reference in", directory)


def control(directory):
    # For the control comparisons keep exp and log abstract so that a wrong
    # input does not trigger normalization of their analytic constructions.
    # Test the unmodified specification in this same mode first. The build
    # and kernel replay use ordinary definitions and no such attributes.
    test = CHECK.replace("open Lean Elab Command", (
        "open Lean Elab Command\nattribute [local irreducible] Real.exp Real.log"))
    subprocess.run(LEAN + ["--stdin"], input=test, text=True, cwd=OUT,
                   env=environment(directory), check=True)
    ref = (SRC / f"{REF}.lean").read_text()
    for original, replacement, label in [
        ("∀ (φ : ℕ → ℕ) (f : ℂ → ℂ),", "∃ (φ : ℕ → ℕ) (f : ℂ → ℂ),",
         "existential in place of every subsequential limit"),
        ("HasDerivAt G (g t) t", "(¬ HasDerivAt G (g t) t)",
         "negated derivative identity"),
        ("≤ g t) ∧", "> g t) ∧", "violated pointwise response bound"),
        ("Real.log 2 / A ≤", "Real.log 2 / A >", "violated integrated lower bound"),
    ]:
        if ref.count(original) != 1:
            raise ValueError(f"Expected exactly one {original!r} in the reference")
        wrong = ref.replace(original, replacement)
        with tempfile.TemporaryDirectory(dir=OUT) as tmp:
            # Check the variant in isolation first. Require two separate rejections
            # of the modified statement, ruling out syntax and import failures.
            path = Path(tmp)
            (path / f"{REF}.lean").write_text(wrong)
            env = environment(directory)
            subprocess.run(LEAN + ["-o", f"{REF}.olean", f"{REF}.lean"],
                           cwd=path, env=env, check=True)
            env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
            run = subprocess.run(LEAN + ["--stdin"], input=test, text=True,
                                 capture_output=True, env=env, cwd=path)
        log = run.stdout + run.stderr
        if (run.returncode == 0 or "timeout" in log or "Type mismatch" not in log or
                "Scaling-limit theorem statement differs from the independent reference" not in log):
            raise RuntimeError(f"Expected both checks to reject {label}\n" + log)
        print(f"Proof-term typing and statement comparison rejected {label}")


def check_stage(stage):
    if stage == "build":
        return build()
    state = json.loads((OUT / "build.json").read_text())
    if state["sources"] != hashes(sources()):
        raise ValueError("Run build after changing local sources")
    directory = OUT / state["dir"]
    path = directory / "scale.jsonl"
    checksum = path.with_suffix(".sha256")
    if stage == "trace":
        subprocess.run(LEAN + ["--run", SRC / "ScaleTrace.lean"],
                       env=environment(directory), cwd=OUT, check=True)
    elif stage == "control":
        control(directory)
    elif stage == "export":
        tmp = path.with_suffix(".partial")
        with tmp.open("wb") as f:
            subprocess.run(["leanexport", ROOT, "--", *BUILTINS, TARGET, *AXIOMS, *PRIM],
                           stdout=f, env=environment(directory), cwd=OUT, check=True)
        tmp.replace(path)
        checksum.write_text(digest(path))
        print("SHA-256", checksum.read_text(), path, path.stat().st_size)
    elif stage == "rust":
        if digest(path) != checksum.read_text():
            raise ValueError("Export checksum mismatch")
        subprocess.run([sys.executable, SRC / "nanoda.py", path], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", nargs="+", choices=["build", "trace", "control", "export", "rust"])
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    check_pins()
    for stage in args.stages:
        print("Starting", stage, datetime.now(timezone.utc))
        check_stage(stage)
        print("Passed", stage, datetime.now(timezone.utc))

