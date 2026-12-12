"""Propose rational Gram duals for the frozen finite-model predicates."""

from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
import json
from pathlib import Path
import argparse
import cvxpy as cp
import numpy as np
from scipy.sparse import csr_matrix
from verify_bell import SCALE, instances, model, bound, replay


@lru_cache(None)
def problem(m, n):
    eq, rhs, cross = model(m, n)
    d = 1 + 2 * (m + n)

    def matrix(rows):
        ar = np.zeros((len(rows), d * d))
        for k, row in enumerate(rows):
            for i, j, a in row:
                ar[k, d * i + j] = a / 2
        return csr_matrix(ar)

    g = cp.Variable((d, d), symmetric=True)
    x = cp.reshape(g, (d * d,), order="C")
    p = matrix(cross) @ x
    obj = cp.Parameter(len(cross))
    equality = matrix(eq) @ x == np.array(rhs, dtype=float)
    inequality = p >= 0
    prob = cp.Problem(cp.Minimize(obj @ p), [equality, inequality, g >> 0])
    return prob, obj, equality, inequality


def solve(case):
    key, m, n, zeros, _ = case
    prob, obj, eq, ineq = problem(m, n)
    c = np.zeros(obj.shape)
    c[zeros] = 1
    obj.value = c
    prob.solve(solver="CLARABEL", max_threads=1)
    if prob.value is None or prob.value < 1e-7:
        raise ValueError(f"No candidate loss inequality for {key}")
    y = np.rint(eq.dual_value * SCALE).astype(np.int64)
    lam = np.rint(ineq.dual_value * SCALE).astype(np.int64)
    terms = [[k, int(v)] for k, v in enumerate(lam) if v > 0]
    for shift in (500, 2000, 10000, 50000):
        record = dict(equalities=y.tolist(), inequalities=terms, shift=shift)
        try:
            value = bound(m, n, zeros, record)
        except ValueError:
            continue
        return key, record, value
    raise ValueError(f"No rational certificate for {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    cases = list(instances())
    records = {}
    with ProcessPoolExecutor(max_workers=4) as pool:
        for i, (key, record, value) in enumerate(pool.map(solve, cases)):
            records[key] = record
            if i % 25 == 0:
                print(i, key, float(value), flush=True)
    receipt = replay(records.copy())
    dest = args.directory
    dest.mkdir(exist_ok=True)
    (dest / "duals.json.gz").write_bytes(
        gzip.compress(json.dumps(records, separators=(",", ":")).encode(), mtime=0)
    )
    (dest / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt, flush=True)


if __name__ == "__main__":
    main()
