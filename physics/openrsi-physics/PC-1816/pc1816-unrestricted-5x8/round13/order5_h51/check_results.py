#!/usr/bin/env python3
"""Reconcile POINT_RESULTS.md with the scan, fixed-state certificates and archived graphs."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import gzip
from itertools import combinations, product
import json
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "points"))
sys.path.insert(0, str(HERE / "geometry"))
from verify_graphs import W, graph_rows, load_graph
from verify_f3 import FRESH_TARGET

STRATA = {
    "algebraic": "Algebraic seeds",
    "fourier_slice": "Fourier phase slice",
    "f3_nbhd": "Fourier neighbourhood",
    "grid_4d": "Complex grid",
    "rand_4d": "Random complex points",
    "real_3d_grid": "Real grid",
    "real_3d_rand": "Random real points",
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def scan_labels():
    """Reproduce the label ordering in round eleven without sampling any floats."""
    yield from (("algebraic", name) for name in
                ("F3", "H0", "U_ico_p0", "U_peres_p0", "U_ico_p1", "U_peres_p1", "U_ico_p2", "U_peres_p2"))
    yield from (("fourier_slice", f"F3_d{d}") for d in range(0, 181, 10))
    yield from (("f3_nbhd", f"eps{e}_{k}") for e in ("0.01", "0.04", "0.1", "0.2") for k in range(10))
    for t in product(("0.12", "0.26", "0.39"), ("0.09", "0.2", "0.3"), ("0.12", "0.26", "0.39"),
                     ("0.25", "0.65", "0.95"), ("1", "-1")):
        yield "grid_4d", "g_" + "_".join(t)
    yield from (("rand_4d", f"r4d_{k}") for k in range(240))
    for t in product(("0.08", "0.18", "0.28", "0.36", "0.41"), ("0.06", "0.14", "0.22", "0.29", "0.325"),
                     ("0.08", "0.2", "0.32", "0.4"), ("1", "-1")):
        yield "real_3d_grid", "r3g_" + "_".join(t)
    yield from (("real_3d_rand", f"r3r_{k}") for k in range(100))
    yield from (("boundary", f"bnd_{k % 3}_{k}") for k in range(60))


def inputs_and_keys():
    payload = json.loads((HERE / "points/inputs.json").read_text())
    inputs = {r["index"]: r for r in payload}
    labels = list(scan_labels())
    source = HERE.parents[1] / "round11/order5_m6/results/phaseA_order5_scan_r11.json"
    summary = json.loads(source.read_text())["summary_by_fam"]["H_5_1"]
    require(len(inputs) == len(payload) == summary["n_viable"] == 111, "scan point count")
    require(len(labels) == summary["counts"]["total"] == 829, "round-eleven grid size")
    counts = Counter((r["category"], r["status"]) for r in payload)
    for cat, group in summary["by_cat"].items():
        for status in ("live_I", "live_W_only"):
            require(counts[cat, status] == group[status], f"round-eleven count at {cat}, {status}")
    expected = set()
    for i, row in inputs.items():
        require(0 <= i < len(labels) and labels[i] == (row["category"], row["label"]), f"round-eleven ID {i}")
        if row["status"] == "live_I":
            require(row["diagonal_weights"] == [1, 1, 1] and row["recomputed_marginal_hex"] is None, f"state {i}")
            expected.add((i, "I/3"))
        else:
            require(row["status"] == "live_W_only" and row["recomputed_marginal_hex"] is not None and
                    sum(row["diagonal_weights"]) == 10**8, f"reconstructed state {i}")
            expected.update(((i, "fresh"), (i, "diagonal")))
    require(len(expected) == 164, "state count")
    return inputs, expected


def check_graphs(inputs, expected):
    result = {}
    for record, data in graph_rows():  # checks the SHA-256 of every archived graph
        i, marginal = key = record["index"], record["marginal"]
        require(key in expected and key not in result and record["label"] == inputs[i]["label"], f"graph ID {key}")
        c = record["clique"]
        require(len(set(c)) == len(c) == record["omega"] and all(0 <= v < 729 for v in c), f"clique size {key}")
        adj = {v: int.from_bytes(data[v*W:(v+1)*W], "little") for v in c}
        require(all(adj[a] >> b & 1 for a, b in combinations(c, 2)), f"graph clique {key}")
        result[key] = len(c)
    require(result.keys() == expected, "graph coverage")
    return result


def check_chart_certs(inputs, maxima):
    root = HERE / "grid/certs"
    visited = set()
    for (i, mode), omega in maxima.items():
        if i <= 7 or i == 17:
            continue
        marginal = "regenerated_full" if mode == "fresh" else "diagonal"
        path = root / ("full" if mode == "fresh" else "diagonal") / f"{i}.json.gz"
        cert = json.loads(gzip.decompress(path.read_bytes()))
        require(cert["point"] == i and cert["label"] == inputs[i]["label"] and cert["marginal"] == marginal,
                f"chart certificate identity {(i, mode)}")
        require(cert["lower"] == cert["upper"] == len(set(cert["clique"])) == len(cert["clique"]) == omega and
                cert["viable_words"] == 729 and not cert["unverified_words"], f"chart bounds {(i, mode)}")
        visited.add(path)
    require(len(visited) == 154 and visited == set(root.rglob("*.json.gz")), "chart coverage")


def replay(*args):
    return subprocess.check_output([sys.executable, "-B", str(HERE / args[0]), *args[1:]], text=True)


def check_transferred_graph(source, destination, permutation, reverse=False):
    """Compare every archived pair under the same word relabelling as the geometric proof."""
    words = list(product(range(3), repeat=6))
    lookup = {w: i for i, w in enumerate(words)}
    mapping = []
    for w in words:
        slots = tuple(w[1 + (-k) % 5] for k in range(5)) if reverse else w[1:]
        head = 2 - w[0] if reverse else w[0]
        mapping.append(lookup[(head,) + tuple(permutation[j] for j in slots)])
    source_graph = load_graph(source, "I/3")[1]
    target_graph = load_graph(destination, "I/3")[1]
    require(len(set(mapping)) == 729 and all(
        (source_graph[i] >> j & 1) == (target_graph[mapping[i]] >> mapping[j] & 1)
        for i, j in combinations(range(729), 2)), f"graph transfer {source} to {destination}")


def check_anchors(inputs, maxima):
    # The seed replay includes the exact cyclic column shifts at ICO and the
    # row reversal, signed columns and D -> scalar * D^{-1} at Peres p2.
    with ThreadPoolExecutor(4) as pool:
        algebraic = pool.submit(replay, "points/algebraic/verify.py")
        f3 = pool.submit(replay, "geometry/verify_f3.py", "--point", "F3", "--self-test")
        h0 = pool.submit(replay, "geometry/verify_f3.py", "--point", "H0")
        h0_full = pool.submit(replay, "geometry/verify_h0_fresh.py")
        seeds = [json.loads(s) for s in algebraic.result().splitlines() if s.startswith("{")]
        fourier, hdiag, hfull = [json.loads(x.result()) for x in (f3, h0, h0_full)]

    require({r["seed"] for r in seeds} == {2, 3, 5} and len(seeds) == 3, "seed proof coverage")
    for row in seeds:
        for i in {2: [2, 4, 6], 3: [3, 7], 5: [5]}[row["seed"]]:
            require(row["lower"] == row["upper"] == maxima[i, "I/3"], f"seed maximum {i}")
    for i in range(8):
        require(inputs[i]["unitary"] == {"kind": "algebraic", "label": inputs[i]["label"]}, f"seed specification {i}")
    require(hdiag["weights"] == inputs[1]["diagonal_weights"] and hdiag["viable_words"] == 729 and
            hdiag["maximum_clique"] == maxima[1, "diagonal"], "H0 diagonal")
    raw = inputs[1]["recomputed_marginal_hex"]
    coords = [raw[i][i][0] for i in range(3)] + [t for i, j in combinations(range(3), 2) for t in raw[i][j]]
    coords = [Fraction(float.fromhex(t)) for t in coords]
    require(all(x * FRESH_TARGET[0] == y * coords[0] for x, y in zip(coords, FRESH_TARGET)) and
            hfull["words"] == 729 and hfull["maximum_clique"] == maxima[1, "fresh"], "H0 full witness")

    # At 90 degrees the CKM sines are (1/sqrt(2),1/sqrt(3),1/sqrt(2)) with
    # phase i. The entries after scaling by sqrt(3) are powers of exp(2*pi*i/3).
    # Multiply the three columns by w, w^2, 1 and relabel them (2,0,1).
    powers = ((2, 1, 0), (0, 0, 0), (1, 2, 0))
    factors = (1, 2, 0)
    converted = [[(row[j] + factors[j]) % 3 for j in (2, 0, 1)] for row in powers]
    require(inputs[17]["unitary"] == {"kind": "fourier_moduli", "degrees": 90} and
            converted == [[i*j % 3 for j in range(3)] for i in range(3)], "Fourier transfer")
    require(fourier["weights"] == [1, 1, 1] and fourier["viable_words"] == 729 and
            fourier["negative_controls"] == 4 and
            fourier["maximum_clique"] == maxima[0, "I/3"] == maxima[17, "I/3"], "Fourier maxima")
    check_transferred_graph(0, 17, (2, 0, 1))
    check_transferred_graph(2, 4, (1, 2, 0))
    check_transferred_graph(2, 6, (2, 0, 1))
    check_transferred_graph(3, 7, (0, 2, 1), reverse=True)


def check_table(inputs, maxima):
    document = (HERE / "POINT_RESULTS.md").read_text()
    heading = None
    sections = {v: k for k, v in STRATA.items()}
    tabulated = {}
    for line in document.splitlines():
        if line.startswith("## "):
            heading = sections.get(line[3:])
        if not re.match(r"\|\s*\d", line):
            continue
        fields = [x.strip() for x in line.strip("|").split("|")]
        i = int(fields[0])
        require(i in inputs and i not in tabulated, f"table scan ID {i}")
        row = inputs[i]
        live_I = row["status"] == "live_I"
        mode = "I/3" if live_I else "fresh"
        expected = [str(i), f"`{row['label']}`", "$I/3$" if live_I else "Reconstructed",
                    str(maxima[i, mode]), "—" if live_I else str(maxima[i, "diagonal"])]
        require(heading == row["category"] and fields == expected, f"table entry {i}")
        tabulated[i] = maxima[i, mode]
    require(tabulated.keys() == inputs.keys(), "table coverage")
    values = list(tabulated.values())
    quantiles = min(values), median(values), max(values)
    require(quantiles == (15, 41, 63) and
            "minimum **15**, median **41** and maximum **63**" in document, "reported primary range")
    require([i for i in sorted(tabulated) if tabulated[i] == 15] == [0, 17] and
            [i for i in sorted(tabulated) if tabulated[i] == 63] == [543], "extremal IDs")


def main():
    inputs, expected = inputs_and_keys()
    maxima = check_graphs(inputs, expected)
    check_chart_certs(inputs, maxima)
    check_table(inputs, maxima)
    check_anchors(inputs, maxima)
    print("Verified 111 primary maxima, 53 diagonal comparisons and all round-eleven IDs. "
          "Primary minimum 15, median 41, maximum 63.")


if __name__ == "__main__":
    main()
