"""Identify census type 5, check the constants and replay its exact box proof."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    raw = CENSUS.read_bytes()
    require(sha256(raw).hexdigest() == "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095", "census hash")
    records = {r["ha_idx"]:r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    row = records[5]
    center, *other = map(set, row["tris"])
    require(sorted(len(center & basis) for basis in other) == [0,1,1,1]
            and all(sum(ray in basis for basis in other) == 1 for ray in center)
            and row["total"] == 219016, "three spokes and free basis")

    # Splitting shared pairs in these forests gives the sparse residual types.
    def edge_class(edges):
        return min(tuple(sorted(tuple(sorted(perm[i] for i in edge)) for edge in edges))
                   for perm in permutations(range(5)))

    sparse = {edge_class(records[i]["fam"]):i for i in (1,2,3)}
    for label,expected in ((5,{1,2}),(6,{1,2,3})):
        edges = records[label]["fam"]
        require(len(edges)==3 and all(len(e)==2 for e in edges), "shared-pair forest")
        reached = {sparse[edge_class(sub)] for size in (1,2) for sub in combinations(edges,size)}
        require(reached==expected, "split-type incidence")
    print("Preserving selected shared pairs reaches types 1 and 2 from 5, and 1, 2 and 3 from 6.", flush=True)

    eta, reserve = Q(3,4608), Q(1,1024)
    slack = 48*eta
    require(slack == Q(1,32) and eta < reserve, "perturbation margin")
    require((3+4*slack)/5 == Q(5,8), "free outcome cap")
    p_max = Q(5,6)+slack
    require(p_max/(1-p_max) < min(Q(21,8)**2,Q(8,3)**2), "tilt domain")
    require((3-3*slack,2+3*slack,3+3*slack) == (Q(93,32),Q(67,32),Q(99,32)), "tilt rejection")
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "verify_boxes"
        subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-O2",
                        str(HERE / "verify_boxes.cpp"), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print("Type 5 certified on the closed region ||G-I/3||op + 2 delta <= 1/4608.")


if __name__ == "__main__":
    main()
