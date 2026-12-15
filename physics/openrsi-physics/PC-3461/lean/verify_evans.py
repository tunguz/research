"""Offline Lean 4.35 build and kernel replay of the Kerr mode and field equations.

The dependency checks and compiler are shared with verify_projection. This
entry point uses neither the official challenge files nor any network services.
"""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from threading import Lock

from evans_witness import SOURCES, modules
from verify_projection import HERE, command, setup

# The final module must import every component of the calculation.
# Build the local imports first, keeping the temporary directory isolated.
PREFIX = "PC3461.Evans."
PRINT_LOCK = Lock()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROOT = "EvansKerrInstability"
SAMPLES = ("inner0", "inner1", "outer0", "outer1")


def inputs():
    paths = [HERE / "evans_witness.py", HERE / "verify_evans.py"]
    paths.extend(SOURCES / f"{s}.json.z" for s in SAMPLES)
    return {str(p.relative_to(HERE)): sha256(p.read_bytes()).hexdigest() for p in paths}


def targets(name, source):
    sub = ""
    for family in ("Horizon", "Transfer", "Junction", "Infinity", "Volterra", "Arb",
                   "Geometry", "Einstein", "Pack", "Symbol", "Symbol.Polar",
                   "Future", "Future.Radial", "Reflect"):
        if f"namespace {PREFIX}{family}\n" in source:
            sub = family + "."
    if name in ("EvansWord", "EvansScalar"):
        sub += name.removeprefix("Evans") + "."
    if name == "EvansFunction":
        sub += "Function2."
    if name == "EvansFactors":
        sub += "Den."
    if name == "EvansRational":
        sub += "Fraction."
    sample = re.fullmatch(r"(EvansSample[IO][01])(?:P\d+|All)?", name)
    if sample:
        sub = "Pack." + sample[1] + "."
    if name == "EvansBianchi":
        sub = "Bianchi."
    if name == "EvansIntervals":
        sub = "Enclosure."
    if name == "EvansPanel":
        sub = "Transfer.Panel."
    if name in ("EvansVolterraODE", "EvansInfinityDeriv"):
        sub = "Volterra.Input."
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    if not names and name not in ("EvansData", "EvansIndices", "EvansArbData", "EvansLiteral"):
        raise SystemExit("Missing axiom reports for " + name)
    if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", source):
        raise SystemExit("Unexpected proof bypass in " + name)
    return [PREFIX + sub + n for n in names]


def check(directory, name, code, expected):
    source = directory / (name + ".lean")
    source.write_text(code)
    digest = sha256(source.read_bytes()).hexdigest()
    report = command(
        ["lean", "-DwarningAsError=true", "-o", name + ".olean", source.name], directory
    )
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report)
    if sorted(t for t, _ in found) != sorted(expected):
        raise SystemExit(f"Unexpected axiom reports for {name}\n{report}")
    for theorem, deps in found:
        if set(deps.split(", ")) - STANDARD:
            raise SystemExit(f"Unexpected axioms in {theorem}: {deps}")
    replay = command(["leanchecker", "--verbose", name], directory)
    if f"replaying {name}" not in replay:
        raise SystemExit(f"No kernel replay for {name}")
    if digest != sha256(source.read_bytes()).hexdigest():
        raise SystemExit(f"Source changed during replay: {name}")
    with PRINT_LOCK:
        print(source.name, "SHA256", digest)
        if report:
            print(report)
        print("PASS kernel replay", name, flush=True)


def main():
    with TemporaryDirectory(prefix="pc3461-evans-") as tmp:
        directory = Path(tmp)
        setup(directory)

        hashes = inputs()
        for path, digest in hashes.items():
            print(path, "SHA256", digest, flush=True)
        local = {p.stem: p.read_text() for p in HERE.glob("Evans*.lean")}
        sources = dict(local)
        for sample in SAMPLES:
            for name, code in modules(sample):
                if name in sources:
                    raise SystemExit("Duplicate module " + name)
                sources[name] = code
        reports = {name: targets(name, code) for name, code in sources.items()}
        dependencies = {
            name: set(re.findall(r"^import (Evans\w+)$", code, re.M))
            for name, code in sources.items()
        }
        missing = set().union(*dependencies.values()) - sources.keys()
        if missing:
            raise SystemExit(f"Missing Evans imports: {sorted(missing)}")
        tips = sources.keys() - set().union(*dependencies.values())
        if tips != {ROOT}:
            raise SystemExit(f"Expected one root module {ROOT}, got {sorted(tips)}")
        order = TopologicalSorter(dependencies)
        order.prepare()
        count = 0
        running = {}
        with ThreadPoolExecutor(max_workers=int(os.environ.get("EVANS_JOBS", "4"))) as pool:
            while order.is_active():
                for name in sorted(order.get_ready()):
                    ts = reports[name]
                    count += len(ts)
                    running[pool.submit(check, directory, name, sources[name], ts)] = name
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    future.result()
                    order.done(running.pop(future))
        current = {p.stem: p.read_text() for p in HERE.glob("Evans*.lean")}
        if current != local or hashes != inputs():
            raise SystemExit("Evans sources changed during the build")
        print(
            f"PASS {count} axiom reports. All {len(sources)} proof modules kernel-replayed."
        )


if __name__ == "__main__":
    main()
