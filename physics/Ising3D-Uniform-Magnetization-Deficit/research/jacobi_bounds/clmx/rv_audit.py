"""Check the regular-variation proof against the existing pinned CLMX build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from exports import AXIOMS, BUILTINS, PRIM, WORK, lean_env

SRC = Path(__file__).resolve().parent
OUT = WORK / "rv"
ROOT = "RegularVariation"
THEOREMS = ["Ising3D.critical_isotherm_regular_variation", "Ising3D.magnetic_regular_variation"]
CHECK = """
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import RVStatement
import RegularVariation

open Lean Elab Command

example : Ising3D.expected_regular_variation := Ising3D.critical_isotherm_regular_variation

run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? ``Ising3D.critical_isotherm_regular_variation
    | throwError "Missing field theorem"
  let some (.defnInfo ref) := env.find? ``Ising3D.expected_regular_variation
    | throwError "Missing independent definition"
  unless ← liftTermElabM (Meta.isDefEq th.type ref.value) do
    throwError "Field theorem statement differs from the independent reference"
  logInfo "Matched the independently compiled field proposition"
  for root in [th.name, ``Ising3D.magnetic_regular_variation] do
    let some (.thmInfo _) := env.find? root | throwError m!"Missing theorem {root}"
    let axs ← collectAxioms root
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom at {root}, got {axs}"
    logInfo m!"{root} checked with {axs}"
"""


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def sources():
    """Only local modules reachable from the two entry points, one import per line."""
    graph = {}
    todo = [ROOT, "RVStatement"]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        imports = re.findall(r"^(?:public )?import ([\w.]+)", (SRC / f"{name}.lean").read_text(), re.M)
        graph[name] = [m for m in imports if (SRC / f"{m}.lean").is_file()]
        todo.extend(graph[name])
    return graph


def hashes(graph):
    return {m: digest(SRC / f"{m}.lean") for m in sorted(graph)}


def environment(directory):
    env = lean_env()
    env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
    return env


def build():
    graph = sources()
    original = hashes(graph)
    directory = Path(tempfile.mkdtemp(dir=OUT, prefix="local-"))
    env = environment(directory)
    lean = ["lean", "-j2", "-s262144"]

    def compile_module(m):
        subprocess.run(lean + ["-o", directory / f"{m}.olean", f"{m}.lean"],
                       cwd=SRC, env=env, check=True)

    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=int(os.environ.get("RV_JOBS", "3"))) as pool:
        while order.is_active():
            ready = order.get_ready()
            for m in ready:
                print("Checking", m, original[m])
            list(pool.map(compile_module, ready))
            order.done(*ready)
    subprocess.run(lean + ["--stdin"], input=CHECK, text=True, env=env, cwd=OUT, check=True)
    if hashes(sources()) != original:
        raise ValueError("Local sources changed during build")
    (OUT / "build.json").write_text(json.dumps({"dir": directory.name, "sources": original}, indent=2))
    print("Checked", len(graph), "local modules including the reference in", directory)


def check_stage(stage):
    if stage == "build":
        return build()
    state = json.loads((OUT / "build.json").read_text())
    if state["sources"] != hashes(sources()):
        raise ValueError("Run build after changing local sources")
    directory = OUT / state["dir"]
    path = directory / "regular.jsonl"
    checksum = directory / "regular.sha256"
    if stage == "trace":
        subprocess.run(["lean", "-j2", "-s262144", "--run", SRC / "RVTrace.lean"],
                       env=environment(directory), cwd=OUT, check=True)
    elif stage == "control":
        # Change only the exponent in the ratio law, leaving the log law untouched.
        ref = (SRC / "RVStatement.lean").read_text()
        if ref.count("t ^ (δ⁻¹)") != 1:
            raise ValueError("Expected one field-dilation expression")
        wrong = ref.replace("t ^ (δ⁻¹)", "t ^ δ")
        trial = CHECK.replace("import RVStatement\n", "").replace(
            "open Lean Elab Command", wrong[wrong.index("open Filter"):] +
            "\nopen Lean Elab Command")
        run = subprocess.run(["lean", "-j2", "-s262144", "--stdin"], input=trial,
                             text=True, capture_output=True, env=environment(directory), cwd=OUT)
        log = run.stdout + run.stderr
        if (run.returncode == 0 or "Type mismatch" not in log or
                "Field theorem statement differs from the independent reference" not in log):
            raise RuntimeError("Expected the wrong exponent to fail both checks\n" + log)
        print("Kernel and statement comparison rejected the exponent δ in place of 1/δ")
    elif stage == "export":
        tmp = path.with_suffix(".partial")
        with tmp.open("wb") as f:
            subprocess.run(["leanexport", ROOT, "--", *BUILTINS, *THEOREMS, *AXIOMS, *PRIM],
                           stdout=f, env=environment(directory), cwd=OUT, check=True)
        tmp.replace(path)
        checksum.write_text(digest(path))
        print("SHA-256", checksum.read_text(), path, path.stat().st_size)
    elif stage == "rust":
        if digest(path) != checksum.read_text():
            raise ValueError("Export checksum mismatch")
        subprocess.run([sys.executable, SRC / "nanoda.py", path], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stages", nargs="+", choices=["build", "trace", "control", "export", "rust"])
    OUT.mkdir(exist_ok=True)
    for stage in p.parse_args().stages:
        print("Starting", stage, datetime.now(timezone.utc))
        check_stage(stage)
        print("Passed", stage, datetime.now(timezone.utc))
