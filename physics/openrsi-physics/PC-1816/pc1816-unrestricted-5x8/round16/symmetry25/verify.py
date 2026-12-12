"""Test all pure 5/6/7-basis unitary orbits over F25 at the identity pairing."""

import argparse
from collections import Counter
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("cabello25", HERE.parent / "control25/verify.py")
finite = importlib.util.module_from_spec(spec)
spec.loader.exec_module(finite)


def census():
    geometry = finite.Geometry()
    blocks = [geometry.conj, *geometry.add, *geometry.mul, *geometry.rays, *geometry.bases]
    input_text = "\n".join(" ".join(map(str, row)) for row in blocks)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "orbits"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(HERE / "orbits.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        output = subprocess.check_output([str(exe)], input=input_text, text=True)
    search = finite.CoverSearch(geometry)
    results = {}
    for line in output.splitlines():
        label, order, *numbers = line.split()
        m = int(order)
        if label == "count":
            elements, anchored = map(int, numbers)
            results[order] = {
                "projective_elements": elements,
                "anchored_sets": anchored,
                "classes": [],
            }
        else:
            finite.require(label == "rep", "unknown group record")
            orbit, *alice = map(int, numbers)
            finite.require(len(set(alice)) == len(alice) == m, "wrong orbit length")
            status, bob, nodes = search.candidate([geometry.bases[i] for i in alice], 44 // m)
            results[order]["classes"].append(
                {
                    "alice": alice,
                    "anchored_multiplicity": orbit,
                    "status": status,
                    "bob": list(bob),
                    "nodes": nodes,
                }
            )
    for order, result in results.items():
        m = int(order)
        count = result["anchored_sets"]
        finite.require(
            sum(c["anchored_multiplicity"] for c in result["classes"]) == count,
            "incomplete orbit partition",
        )
        full, rem = divmod(count * len(geometry.bases), m)
        finite.require(rem == 0, "orbit incidence count")
        result["all_labelled_sets"] = full
        summary = Counter(c["status"] for c in result["classes"])
        print(
            f"Order {order}: {full} basis sets, {len(result['classes'])} unitary classes, "
            f"Bob budget {44//m}: {dict(sorted(summary.items()))}",
            flush=True,
        )
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write a fresh census to this path")
    args = parser.parse_args()
    result = census()
    if args.write:
        args.write.write_text(json.dumps(result, indent=1) + "\n")
    else:
        finite.require(result == json.loads((HERE / "results.json").read_text()), "census differs")


if __name__ == "__main__":
    main()
