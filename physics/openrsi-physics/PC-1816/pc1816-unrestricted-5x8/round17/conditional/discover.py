"""Generate integer duals of the single-party conditional Gram relaxation."""

from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from functools import lru_cache, partial
from fractions import Fraction
from pathlib import Path
import argparse, gzip, json
import numpy as np
import cvxpy as cp
import scipy.sparse as sp
from verify import read_games, blocks, check


@lru_cache(None)
def model(n, m):
    size = 2 * n + 1
    eye = np.eye(size)
    coeff = np.array(
        [
            [eye[2 * i + 1], eye[2 * i + 2], eye[0] - eye[2 * i + 1] - eye[2 * i + 2]]
            for i in range(n)
        ]
    )
    triangle = [(i, k) for i in range(size) for k in range(i, size)]
    dual_rows = sp.csr_matrix(
        [
            ((np.outer(coeff[i, a], coeff[i, b]) + np.outer(coeff[i, b], coeff[i, a])) / 2).reshape(
                -1
            )
            for i in range(n)
            for a in range(3)
            for b in range(a)
        ]
    )
    variables = [[cp.Variable((size, size), symmetric=True) for _ in range(3)] for _ in range(m)]
    points = []
    orth = []
    common = []
    cons = []
    for j in range(m):
        for matrix in variables[j]:
            eq = dual_rows @ cp.reshape(matrix, (size * size,), order="C") == 0
            cons.extend([matrix >> 0, eq])
            orth.append(eq)
            points.append(coeff.reshape(-1, size) @ matrix[:, 0])
        if j:
            eq = sum(variables[j]) == sum(variables[0])
            cons.append(eq)
            common.append(eq)
    norm = sum(matrix[0, 0] for matrix in variables[0]) == 1
    cons.append(norm)
    target = cp.Parameter((3 * m, 3 * n))
    program = cp.Problem(cp.Minimize(cp.sum(cp.multiply(target, cp.vstack(points)))), cons)
    return program, target, orth, common, norm, triangle


def solve(item, requested_floor=Fraction()):
    key, _, zeros = item
    best_cert = None
    best_lower = Fraction()
    # Try the smaller conditional matrices first.
    for party in ("A", "B"):
        n, m = (5, 6) if party == "A" else (6, 5)
        swapped = zeros if party == "A" else [(j, b, i, a) for i, a, j, b in zeros]
        prob, target, orth, common, norm, tri = model(n, m)
        obj = np.zeros((3 * m, 3 * n))
        for i, a, j, b in swapped:
            obj[3 * j + b, 3 * i + a] = 1
        target.value = obj
        try:
            prob.solve(
                solver="CLARABEL", max_threads=1, tol_gap_abs=2e-6, tol_feas=2e-6, tol_gap_rel=2e-6
            )
        except cp.error.SolverError:
            continue
        if prob.value is None or prob.value < 1e-7:
            continue
        for den in (2**16, 2**20, 2**25):
            # The dual of a matrix equality need not itself be symmetric.
            # Only its symmetric part pairs with the symmetric Gram matrices.
            common_y = [
                [
                    round(float((eq.dual_value[a, b] + eq.dual_value[b, a]) / 2) * den)
                    for a, b in tri
                ]
                for eq in common
            ]
            norm_y = round(float(norm.dual_value) * den)
            orth_y = [np.rint(eq.dual_value * den).astype(np.int64).tolist() for eq in orth]
            cert = [party, den, 0, norm_y, common_y, orth_y]
            matrices = np.array(list(blocks(zeros, *cert)), dtype=float)
            estimate = np.min(np.linalg.eigvalsh(matrices))
            cert[2] = max(0, 1 + int(np.ceil(-estimate / 2)))
            try:
                lower = check(zeros, cert)
            except ValueError:
                continue
            if lower >= requested_floor:
                return key, cert, str(lower)
            if lower > best_lower:
                best_lower, best_cert = lower, cert
    return key, best_cert, str(best_lower) if best_cert is not None else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--limit", type=int)
    parser.add_argument(
        "--floor",
        type=Fraction,
        default=Fraction(),
        help="try both sides until reaching this total loss lower bound",
    )
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    cases = list(read_games())[: args.limit]
    counts = Counter()
    archive = args.output / "working_records.jsonl"
    existing = {}
    if archive.exists():
        for line in archive.read_text().splitlines():
            k, c, h = json.loads(line)
            existing[k] = (c, h)
    todo = [t for t in cases if t[0] not in existing]
    with ProcessPoolExecutor(max_workers=args.workers) as pool, archive.open("a") as file:
        for i, (k, c, h) in enumerate(
            pool.map(partial(solve, requested_floor=args.floor), todo, chunksize=8)
        ):
            print(json.dumps([k, c, h], separators=(",", ":")), file=file)
            existing[k] = (c, h)
            if i % 200 == 0:
                file.flush()
                print(i, len(todo), sum(c is None for c, _ in existing.values()), flush=True)
    worst = None
    doc = {}
    for key, mult, _ in cases:
        c, h = existing[key]
        doc[str(key)] = c
        if c is None:
            counts["unresolved_classes"] += 1
            counts["unresolved_cores"] += mult
        else:
            counts["certified_classes"] += 1
            counts["certified_cores"] += mult
            counts[f"{c[0]}_certificates"] += 1
            counts["positive_definite_blocks"] += {"A": 18, "B": 15}[c[0]]
            v = Fraction(h)
            worst = min(worst, v) if worst is not None else v
    counts["uniform_total_loss_bound"] = str(worst)
    (args.output / "certificates.json.gz").write_bytes(
        gzip.compress(json.dumps(doc, separators=(",", ":")).encode(), compresslevel=6, mtime=0)
    )
    (args.output / "results.json").write_text(json.dumps(counts, indent=2) + "\n")
    print(counts)


if __name__ == "__main__":
    main()
