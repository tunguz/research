#!/usr/bin/env python3
"""Certify a viable box with an all-state exclusion and a second viable residual point."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, product
import gzip
import json
import os
from pathlib import Path
from math import isqrt
import subprocess
import sys
from tempfile import TemporaryDirectory

from geometry import CENTER, GRID, HERE, ROW, SIGN, table
from pair_certificates import D, eligible, orbit, required, residual_ok, verify_dual
from supports import quantized, state, write_geometry

ROUND = HERE.parent
OLD = GRID.parent
WIDTH = (F(5, 12), F(1, 3), F(5, 12), F(1))
R = F(1, 50000)
G = quantized(state(ROW))
SECOND = (F(9, 25), F(11, 50), F(8, 25), F(1, 32))
SINGLE = {orbit(w, w, True)[0][0] for w in range(729)}


def gzip_json(path):
    with gzip.open(path, "rt") as f:
        return json.load(f)


def check_words(records, m, columns):
    seen = set()
    for word, reserve, slack, weights, inverse in records:
        required(
            type(word) is int and word in SINGLE and word not in seen,
            "unexpected single-word representative",
        )
        seen.add(word)
        lines, planes = eligible(word, word)
        atoms = set(lines) | {153 + p * m + k for p in planes for k in range(m)}
        required(
            len(set(reserve)) == len(reserve) == 9
            and all(type(j) is int and j in atoms for j in reserve),
            "ineligible or repeated reserve",
        )
        required(
            type(slack) is int
            and slack > 0
            and all(
                type(j) is int and j in atoms and type(v) is int and v >= 0
                for j, v in weights
            ),
            "invalid projector coefficient",
        )
        required(
            len(inverse) == 9
            and all(len(rr) == 9 and all(type(v) is int for v in rr) for rr in inverse),
            "invalid inverse certificate",
        )
        required(
            residual_ok(
                columns,
                G,
                reserve,
                [(j, slack) for j in reserve] + weights,
                slack,
                inverse,
            ),
            "the proposed coefficients cannot absorb the interval residual",
        )
    return seen


def compare_prior_boxes(point, halfwidth):
    # Check in the published labelled chart. t4 of this box is interior.
    inputs = {
        r["label"]: r["unitary"]
        for r in json.loads((OLD / "points/inputs.json").read_text())
    }

    def apart(centre, rho):
        return any(abs(x - y) > halfwidth + rho for x, y in zip(point, centre))

    def excluded_from(case, radius):
        kind = case["kind"]
        if kind == "ckm":
            return SIGN != case["sc"] or apart(
                tuple(map(F, case["half_angle_fractions"])), radius
            )
        if kind == "fourier_moduli":
            # t1=sqrt(2)-1 > 2/5 for every phase.
            return F(7, 5) ** 2 < 2 and F(2, 5) - point[0] > radius + halfwidth
        required(
            kind == "algebraic"
            and case["label"]
            in {
                "F3",
                "H0",
                "U_ico_p0",
                "U_ico_p1",
                "U_ico_p2",
                "U_peres_p0",
                "U_peres_p1",
                "U_peres_p2",
            },
            "unexpected named seed",
        )
        # These eight seeds use the following exact amplitude alphabet.
        # Bound its algebraic elements with independent rational intervals.
        scale = 10**10

        def root_bracket(n):
            v = isqrt(n * scale * scale)
            return F(v, scale), F(v + 1, scale)

        l2, h2 = root_bracket(2)
        l3, h3 = root_bracket(3)
        l5, h5 = root_bracket(5)
        alphabet = [(v, v) for v in (F(0), F(1, 3), F(1, 2), F(2, 3))]
        alphabet.extend(
            (
                (1 / h2, 1 / l2),
                (1 / h3, 1 / l3),
                ((l5 - 1) / 4, (h5 - 1) / 4),
                ((1 + l5) / 4, (1 + h5) / 4),
            )
        )
        t = point[1]
        amplitude = 2 * t / (1 + t * t)
        margin = radius + 2 * halfwidth
        return all(
            amplitude + margin < lo or amplitude - margin > hi for lo, hi in alphabet
        )

    cases = []
    for name in ("allstate_tubes", "capacity_tubes", "grid_tubes"):
        docs = gzip_json(OLD / "boxes" / f"{name}.json.gz")
        required(
            all(
                excluded_from(
                    inputs[r["label"]], F(r.get("radius", r.get("parameter_radius")))
                )
                for r in docs
            ),
            "overlap with a round-thirteen neighbourhood",
        )
        cases.append(len(docs))
    required(
        cases == [83, 28, 52]
        and abs(point[0] - F(4142136, 10**7)) > halfwidth + F(1, 1100),
        "round-thirteen box inventory",
    )
    return sum(cases) + 1


def compare_partition(point, halfwidth, contained_in_anchor):
    # Independent check of the complete witness box against the archived residual.
    doc = gzip_json(ROUND / "residual.json.gz")
    d = doc["depth"]
    required(
        doc["chart_widths"] == list(map(str, WIDTH))
        and doc["axis_cycle"] == [0, 1, 2, 3],
        "residual chart",
    )
    pieces = next(s["gap_length_pairs"] for s in doc["sheets"] if s["sign"] == SIGN)
    starts = []
    ends = []
    last = 0
    for k in range(0, len(pieces), 2):
        start = last + pieces[k]
        last = start + pieces[k + 1]
        starts.append(start)
        ends.append(last)
    ranges = []
    for i, (x, w) in enumerate(zip(point, WIDTH)):
        n = 1 << ((d + 3 - i) // 4)
        lo, hi = (x - halfwidth) * n / w, (x + halfwidth) * n / w
        ranges.append(
            range(
                max(0, -((-lo.numerator) // lo.denominator) - 1),
                min(n - 1, hi.numerator // hi.denominator) + 1,
            )
        )
    count = 0
    for pos in product(*ranges):
        path = 0
        for k in range(d):
            i = k % 4
            shift = (d + 3 - i) // 4 - 1 - k // 4
            path = 2 * path + ((pos[i] >> shift) & 1)
        j = bisect_right(starts, path) - 1
        required(
            j >= 0 and path < ends[j], "the witness touches an excluded global cell"
        )
        count += 1
    required(count > 0, "missing incident cells")
    required(
        set(doc["subtract_closed_boxes"])
        == {
            "obstructions/regions.json",
            "structure/regions.json",
            "mixed_example/regions.json",
            "anchor_clique/regions.json",
        },
        "local box inventory",
    )
    local = 0
    for name in doc["subtract_closed_boxes"]:
        for region in json.loads((ROUND / name).read_text()):
            if name == "anchor_clique/regions.json" and contained_in_anchor:
                required(
                    region["sign"] == SIGN
                    and all(
                        F(a) <= x - halfwidth and x + halfwidth <= F(b)
                        for x, (a, b) in zip(point, region["bounds"])
                    ),
                    "first witness box escapes the new anchor clique",
                )
            else:
                required(
                    region["sign"] != SIGN
                    or any(
                        x + halfwidth < F(a) or x - halfwidth > F(b)
                        for x, (a, b) in zip(point, region["bounds"])
                    ),
                    "unexpected local obstruction at a witness",
                )
            local += 1
    return count, local


def check_centre():
    # Request single-word proofs only. The code always treats the self-pairs
    # separately; all other proposed edges can remain undetermined.
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        geometry = folder / "geometry"
        proposal = folder / "proposal"
        upper = folder / "upper"
        exe = folder / "positive"
        proposal.write_bytes(bytes([255]) * (729 * 92))
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(GRID / "positive.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        second = {
            "unitary": {
                "kind": "ckm",
                "half_angle_fractions": list(map(str, SECOND)),
                "sc": SIGN,
            },
            "diagonal_weights": [1, 1, 1],
        }
        for row in (ROW, second):
            write_geometry(row, geometry)
            result = json.loads(
                subprocess.check_output(
                    [str(exe), str(geometry), str(proposal), str(upper), "diagonal"],
                    text=True,
                )
            )
            required(
                result["certified_viable_words"] == 729
                and result["unverified_words"] == []
                and result["lp_pair_orbits_tried"] == len(SINGLE) == 153,
                "direct centre proof",
            )


def main():
    check_centre()
    doc = gzip_json(HERE / "positive_simplices.json.gz")
    required(F(doc["radius"]) == R, "parameter radius")
    m, T, _ = table(R)
    base = check_words(doc["root"], m, T)
    sides = set()
    for sign, records in doc["children"]:
        side = tuple(sign)
        required(
            side in set(product((-1, 1), repeat=4)) and side not in sides,
            "repeated child",
        )
        sides.add(side)
        centre = tuple(x + s * R / 2 for x, s in zip(CENTER, side))
        cm, ct, _ = table(R / 2, centre)
        required(
            check_words(records, cm, ct) == SINGLE - base, "incomplete child word cover"
        )
    required(
        len(sides) == 16 and len(base) == 152 and SINGLE - base == {268},
        "incomplete word-box partition",
    )
    eight = json.loads((HERE / "clique.json").read_text())
    clique = eight["clique"]
    required(
        len(clique) == len(set(clique)) == 8
        and all(type(i) is int and 0 <= i < 729 for i in clique),
        "wrong clique",
    )
    edges = {tuple(sorted(p)) for p in combinations(clique, 2)}
    for a, b, h in eight["pairs"]:
        required((a, b) in edges, "unexpected pair")
        edges.remove((a, b))
        verify_dual(T, G, m, a, b, h)
    required(not edges, "missing pair separator")
    old = compare_prior_boxes(CENTER, R)
    required(
        compare_prior_boxes(SECOND, F(0)) == old, "previous neighbourhood inventory"
    )
    first_n, local = compare_partition(CENTER, R, True)
    second_n, second_local = compare_partition(SECOND, F(0), False)
    required(local == second_local, "latest local inventory")
    print(
        f"All 729 singleton cones contain I/3 throughout the 1/50000 parameter box and all 28 pair duals "
        f"exclude seven settings there at I/3. The entire viability box is covered by the new all-state anchor clique."
    )
    print(
        f"The second centre has 729 viable words at I/3 and remains in the all-state residual. "
        f"Checked {first_n} and {second_n} incident global cells, {local} round-fourteen rectangles "
        f"and {old} earlier neighbourhoods per witness."
    )


if __name__ == "__main__":
    main()
