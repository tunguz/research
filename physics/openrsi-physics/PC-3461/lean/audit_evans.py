"""Check an Evans replay transcript against the current sources, without running Lean."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

from verify_evans import HERE, ROOT, SAMPLES, STANDARD, inputs, modules, targets
from verify_projection import REVISION


def audit(text):
    lines = iter(text.splitlines())

    def expect(line):
        actual = next(lines, None)
        if actual != line:
            raise ValueError(f"Expected {line!r}, got {actual!r}")

    version = next(lines, "")
    if version.startswith("Staged kernel replay "):
        version = next(lines, "")
    if "4.35.0," not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError(f"Unexpected Lean version {version!r}")
    expect(f"Mathlib {REVISION}")
    for path, digest in inputs().items():
        expect(f"{path} SHA256 {digest}")

    sources = {p.stem: p.read_text() for p in HERE.glob("Evans*.lean")}
    for sample in SAMPLES:
        for name, code in modules(sample):
            if name in sources:
                raise ValueError(f"Duplicate witness {name}")
            sources[name] = code

    # Each block must follow all its imports, even for parallel builds.
    seen = set()
    roots = set(sources)
    count = 0
    while len(seen) < len(sources):
        line = next(lines, "")
        header = re.fullmatch(r"(Evans\w+)\.lean SHA256 ([a-f0-9]{64})", line)
        if not header or header[1] not in sources or header[1] in seen:
            raise ValueError(f"Unexpected module header {line!r}")
        name = header[1]
        code = sources[name]
        if sha256(code.encode()).hexdigest() != header[2]:
            raise ValueError(f"Source mismatch in {name}")
        deps = set(re.findall(r"^import (Evans\w+)$", code, re.M))
        if deps - seen:
            raise ValueError(f"Missing dependencies for {name}: {sorted(deps - seen)}")
        roots -= deps
        reports = targets(name, code)
        found = []
        for _ in reports:
            row = next(lines, "")
            entry = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row)
            if not entry or set(entry[2].split(", ")) - STANDARD:
                raise ValueError(f"Invalid axiom report in {name}: {row!r}")
            found.append(entry[1])
        if sorted(found) != sorted(reports):
            raise ValueError(f"Theorem mismatch in {name}")
        expect(f"PASS kernel replay {name}")
        count += len(reports)
        seen.add(name)
    if roots != {ROOT}:
        raise ValueError(f"Unexpected import roots {sorted(roots)}")
    expect(f"PASS {count} axiom reports. All {len(seen)} proof modules kernel-replayed.")
    if next(lines, None) is not None:
        raise ValueError("Unexpected text after the final result")
    return len(seen), count


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=Path, default=HERE / "results/evans.txt")
    try:
        n, k = audit(parser.parse_args().log.read_text())
    except ValueError as error:
        raise SystemExit(str(error)) from error
    print(f"Transcript matches {n} modules and {k} axiom reports. No Lean build was run.")
