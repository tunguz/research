"""Regenerate and canonically group the minimal forbidden-pair sets."""
from collections import Counter
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def regenerate():
    spec = spec_from_file_location("round16_lift", ROOT / "round16/lift/verify.py")
    lift = module_from_spec(spec)
    spec.loader.exec_module(lift)
    mandatory, optional, cores = lift.all_cores(lift.field25.Geometry())
    lines = [f"{len(mandatory)} {len(optional)} {len(cores)}"]
    lines.extend(" ".join(map(str, z)) for z in mandatory + optional)
    lines.extend(map(str, cores))
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "canonical"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        HERE / "canonical.cpp", "-o", exe], check=True)
        rows = subprocess.check_output([exe], input="\n".join(lines)+"\n", text=True)
    return {"mandatory": list(map(list, mandatory)), "optional": list(map(list, optional)),
            "classes": [list(map(int, line.split())) for line in rows.splitlines()]}


def main():
    got = regenerate()
    with gzip.open(HERE / "classes.json.gz", "rt") as f:
        expected = json.load(f)
    if got != expected:
        raise ValueError("Regenerated classes or coordinates differ from the frozen census")
    counts = Counter(q for _, q in got["classes"])
    if counts != {1:3, 2:21, 4:5915}:
        raise ValueError("Unexpected class multiplicities")
    print(f"Verified {len(got['classes'])} relabelling classes. Multiplicities {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    main()
