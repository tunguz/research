"""Bound the centered coordinate cube and cross-polytope of viable marginals."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GRID = HERE.parents[1] / "round13/order5_h51/grid"
sys.path.insert(0, str(GRID))
from supports import rational, quantized, write_geometry
from pair_certificates import verify_dual, verify_primal

ROW = {
    "unitary": {"kind": "ckm", "sc": 1,
                "half_angle_fractions": ["9/25", "11/50", "8/25", "1/32"]},
    "diagonal_weights": [1, 1, 1],
}
CUBE = Fraction("0.0017561")
CROSS = Fraction("0.0071410")
CUBE_UPPER = Fraction("0.0017562")
CROSS_UPPER = Fraction("0.0071411")


def vertices(cube, cross):
    weights = (list(product((-1, 1), repeat=8)) +
               [tuple(s if j == i else 0 for j in range(8))
                for i in range(8) for s in (-1, 1)])
    for direction in weights:
        scale = cube if all(direction) else cross
        c = [scale*x for x in direction]
        state = [Fraction(1, 3) + d for d in (c[0], c[1], -c[0]-c[1])]
        yield quantized([rational(x) for x in state+c[2:]])


def check(cube, cross, discover=False):
    witnesses = HERE / "supplement.json.gz"
    if discover:
        from pair_certificates import Oracle
    else:
        data = json.loads(gzip.decompress(witnesses.read_bytes()))
        if (Fraction(data["cube"]), Fraction(data["cross"])) != (cube, cross):
            raise ValueError("wrong witness radii")
        stored = {(i, w): cert for i, w, cert in data["primal"]}

    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        exe = tmp / "positive"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        GRID / "positive.cpp", "-o", exe], check=True)
        base = tmp / "base"
        write_geometry(ROW, base)
        mesh_txt, _, col_txt = base.read_text().split("\n", 2)
        mesh = int(mesh_txt)
        cols = [list(map(int, line.split())) for line in col_txt.splitlines()]
        upper_data = json.loads((HERE / "outer.json").read_text())
        if (Fraction(upper_data["cube"]), Fraction(upper_data["cross"])) != (CUBE_UPPER, CROSS_UPPER):
            raise ValueError("incorrect outer radii")
        upper_vertices = list(vertices(CUBE_UPPER, CROSS_UPPER))
        rows = upper_data["separators"]
        if [(i, w) for i, w, h in rows] != [(17, 638), (265, 700)]:
            raise ValueError("incorrect outer witness vertices or words")
        for i, w, h in rows:
            verify_dual(cols, upper_vertices[i], mesh, w, w, h)

        # The full graph requests just the singleton cones. Full-state mode
        # disables cyclic propagation, including for off-diagonal vertices.
        proposal = tmp / "proposal"
        proposal.write_bytes(bytes([255]) * (729*92))

        def check_vertex(item):
            i, g = item
            geom, upper = tmp / f"geom{i}", tmp / f"upper{i}"
            geom.write_text(mesh_txt + "\n" + " ".join(map(str, g)) + "\n" + col_txt)
            result = json.loads(subprocess.check_output(
                [exe, geom, proposal, upper, "full"], text=True))
            missing = result["unverified_words"]
            if (result["lp_pair_orbits_tried"] != 729 or
                    result["certified_viable_words"] + len(set(missing)) != 729 or
                    any(type(w) is not int or w not in range(729) for w in missing)):
                raise ValueError(f"incomplete singleton test at vertex {i}")
            extra = []
            if discover and missing:
                oracle = Oracle(cols, g, mesh)
            for w in missing:
                cert = oracle.solve(w, w, "positive") if discover else stored.get((i, w))
                if cert is None:
                    raise ValueError(f"missing conic certificate for vertex {i}, word {w}")
                verify_primal(cols, g, mesh, w, w, cert)
                extra.append([i, w, cert])
            return extra

        with ThreadPoolExecutor(max_workers=4) as pool:
            extra = [e for run in pool.map(check_vertex, enumerate(vertices(cube, cross)))
                     for e in run]
    if discover:
        data = {"cube": str(cube), "cross": str(cross), "primal": extra}
        witnesses.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(),
                                            mtime=0))
    print(f"All 729 words are viable at the 256 cube vertices (half-width {cube}) "
          f"and 16 coordinate endpoints (radius {cross}). Supplemental checks: {len(extra)}.")
    print(f"The cube at half-width {CUBE_UPPER} fails word 638 and the cross-polytope "
          f"at radius {CROSS_UPPER} fails word 700.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--discover"]):
        raise SystemExit("usage: verify.py [--discover]")
    check(CUBE, CROSS, sys.argv[1:] == ["--discover"])
