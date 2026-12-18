"""Build PositiveGlobal*.lean, audit axioms and replay exported proof dependencies.

The default reuses the installed Comparison and local dependency cache when
the corresponding source copies match. --fresh rebuilds every local import,
including the gated Comparison. All generated files remain private.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

from replay_export import replay
from verify import HERE, MODULES, OFFICIAL, environment, source_parts
from verify_positive import PERMITTED, checked

AUDIT = OFFICIAL / "audit"
REQUIRED = {
    "PC3461.PositiveGlobal." + name for name in (
        "classification", "parameters", "dichotomy", "Static.warped",
        "Static.differential", "Model.topology", "Model.carried", "Model.lattice",
        "axes_regular", "tangent_bijective", "gaussian_pull", "local_parameters",
        "cylinder_smooth", "cylinder_bijective", "cylinder_pull", "local_iff",
        "transport_rods", "geometric_comparison", "period_test", "quotient_comparison",
    )
}


def sources():
    graph = {}

    def add(name):
        if name == "Comparison" or name in graph:
            return
        path = HERE / (name + ".lean")
        deps = set(re.findall(r"^import +(\w+)\s*$", path.read_text(), re.M))
        graph[name] = deps - {"Comparison"}
        for dep in deps:
            add(dep)

    for path in HERE.glob("PositiveGlobal*.lean"):
        add(path.stem)
    return graph


def check(directory, fresh, jobs):
    graph = sources()
    new = {m for m in graph if m.startswith("PositiveGlobal")}
    cached = set()
    digest = sha256()
    for m in sorted(graph):
        source = HERE / (m + ".lean")
        data = source.read_bytes()
        digest.update(m.encode() + sha256(data).digest())
        if fresh or m in new:
            continue
        old = AUDIT / source.name
        obj = old.with_suffix(".olean")
        if old.exists() and obj.exists() and old.read_bytes() == data:
            cached.add(m)
            shutil.copyfile(obj, directory / obj.name)
    shutil.copyfile(AUDIT / "Comparison.olean", directory / "Comparison.olean")
    os.environ["LEAN_PATH"] += os.pathsep + str(directory)
    print("Source graph SHA256", digest.hexdigest())
    print(f"{len(new)} PositiveGlobal modules, {len(cached)} cached older imports, "
          f"{len(graph) - len(new) - len(cached)} rebuilt older imports", flush=True)

    def build(m):
        source = directory / (m + ".lean")
        shutil.copyfile(HERE / source.name, source)
        out = checked(["lean", "-DwarningAsError=true", "-o", m + ".olean",
                       source.name], directory)
        if m not in new:
            return []
        print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
        print(out, end="", flush=True)
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
        count = len(re.findall(r"^#print axioms ", source.read_text(), re.M))
        if count == 0 or len(reports) != count:
            raise SystemExit("Missing axiom reports in " + m)
        for name, deps in reports:
            if set(re.split(r",\s*", deps.strip())) - PERMITTED:
                raise SystemExit("Unexpected axioms for " + name)
        return [name for name, _ in reports]

    done = set()
    targets = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(graph):
            ready = sorted(m for m in graph if m not in done and graph[m] <= done)
            if not ready:
                raise SystemExit("Unresolved source imports")
            for names in pool.map(build, [m for m in ready if m not in cached]):
                targets.extend(names)
            done.update(ready)
    missing = REQUIRED - set(targets)
    if missing:
        raise SystemExit(f"Missing declarations: {missing}")
    print(f"PASS  {len(targets)} axiom reports", flush=True)
    top = "PositiveGlobalAudit"
    (directory / (top + ".lean")).write_text("".join(f"import {m}\n" for m in sorted(new)))
    checked(["lean", "-DwarningAsError=true", "-o", top + ".olean", top + ".lean"], directory)
    for module in ("PositiveGlobalResult", "PositiveGlobalPeriods"):
        log = checked(["leanchecker", "--verbose", module], directory)
        if "replaying " + module not in log:
            raise SystemExit(f"Missing kernel replay of {module}")
        print("PASS  kernel replay of", module, flush=True)
    replay(directory, top, sorted(targets))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="rebuild the entire import graph")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.fresh:
        result = checked([sys.executable, "-B", "lean/verify.py"], HERE.parent)
        if "PASS  kernel replay of local proofs" not in result:
            raise SystemExit("Missing fresh Comparison verification")
        print("PASS  fresh build and kernel replay of Comparison")
    environment()
    _, definitions, prop = source_parts()
    src = AUDIT / "Comparison.lean"
    obj = AUDIT / "Comparison.olean"
    if not src.exists() or not obj.exists():
        raise SystemExit("Missing Comparison. Run this script with --fresh")
    contents = src.read_text()
    if (obj.stat().st_mtime_ns < src.stat().st_mtime_ns
            or not contents.startswith(definitions) or prop not in contents
            or any((HERE / (m + ".lean.inc")).read_text() not in contents for m in MODULES)):
        raise SystemExit("Changed Comparison. Run this script with --fresh")
    print("Comparison.lean SHA256", sha256(src.read_bytes()).hexdigest())
    with TemporaryDirectory(dir=AUDIT) as temp:
        check(Path(temp), args.fresh, args.jobs)


if __name__ == "__main__":
    main()
