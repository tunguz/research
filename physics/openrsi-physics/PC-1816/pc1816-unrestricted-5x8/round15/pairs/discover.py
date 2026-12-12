"""Generate pair separators by Frobenius projection onto each pair's dual cone."""

import gzip
from itertools import combinations
import json

import clarabel
import numpy as np
from scipy import sparse

from verify import HERE, POINT, ROOT, geometry_data, packed, verify_dual
from pair_certificates import D, eligible, rotate


def build_solver(table, mesh, center):
    cols = np.array([row[:9] for row in table], dtype=float) / D
    plane_samples = cols[153:].reshape(18, mesh, 9)[:, :4]
    u, v, r, t = plane_samples.transpose(1, 0, 2)
    mid = (u + v) / 2
    compressions = np.stack([mid, (u - v) / 2, r - mid, t - mid], axis=1)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 1e-10

    # In the covector coordinates of the round-13 checker the off-diagonal
    # coefficients are twice the corresponding matrix entries.
    metric = sparse.diags([1] * 3 + [.5] * 6, format="csc")
    target = np.array([1/3] * 3 + [0] * 6)

    def solve(a, b):
        lines, planes = eligible(a, b)
        mat = np.vstack([cols[lines], compressions[planes].reshape(-1, 9)])
        cones = [clarabel.NonnegativeConeT(len(lines))]
        cones += [clarabel.SecondOrderConeT(4) for _ in planes]
        problem = clarabel.DefaultSolver(
            metric, target, sparse.csc_matrix(-mat), np.zeros(len(mat)), cones, settings
        )
        h = np.array(problem.solve().x)
        size = np.max(np.abs(h))
        if size < 1e-7:
            return None
        h /= size
        values = mat @ h
        lower = min(values[:len(lines)])
        if planes:
            c = values[len(lines):].reshape(-1, 4)
            lower = min(lower, (c[:, 0] - np.linalg.norm(c[:, 1:], axis=1)).min())

        # Every generator has trace one. A scalar shift therefore adds the
        # same amount to every line value and every plane eigenvalue.
        h[:3] += 1e-7 - lower
        if sum(h[:3]) >= -1e-7:
            return None
        raw = np.rint(h * 1e8).astype(int).tolist()
        H = [2*i for i in raw[:3]] + raw[3:]
        try:
            verify_dual(table, center, mesh, a, b, packed(H))
        except ValueError:
            return None
        return H

    return solve


def greedy_clique(vertices, edges):
    vertices = set(vertices)
    neighbors = {v: set() for v in vertices}
    for a, b in combinations(vertices, 2):
        if tuple(sorted((a, b))) in edges:
            neighbors[a].add(b)
            neighbors[b].add(a)
    clique = []
    while vertices:
        v = max(vertices, key=lambda u: (len(vertices & neighbors[u]), u))
        clique.append(v)
        vertices &= neighbors[v]
    return sorted(clique)


def main():
    mesh, table, center = geometry_data()
    solve = build_solver(table, mesh, center)
    source = ROOT / "round13/order5_h51/points/graph_maxima.json"
    maxima = json.loads(source.read_text())
    seeds = [next(x["clique"] for x in maxima if x["index"] == i)
             for i in (609, 611, 601)]
    results = {}
    seen = set()
    cliques = []
    for vertices in seeds:
        for _ in range(5):
            for a, b in combinations(sorted(vertices), 2):
                if (a, b) in seen:
                    continue
                seen.add((a, b))
                H = solve(a, b)
                if H:
                    results[a, b] = H
            clique = greedy_clique(vertices, results)
            if len(clique) >= 8:
                cliques.append(clique)
            vertices = [rotate(v) for v in vertices]

    bank = dict(half_angles=list(map(str, POINT)), sign=1, cliques=cliques,
                pairs=[[a, b, H] for (a, b), H in sorted(results.items())])
    raw = json.dumps(bank, separators=(",", ":")).encode()
    (HERE / "bank.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    print(f"{len(results)} separators. Largest stored clique has {max(map(len, cliques))} words.")


if __name__ == "__main__":
    main()
