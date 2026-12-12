#!/usr/bin/env python3
"""Search for additional single-word normal directions in cells left by the main bank."""
import argparse
import concurrent.futures
import gzip
from itertools import combinations, product
import json
import multiprocessing
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "words"))
from discover import setup, pack, dual

sys.path.insert(0, str(HERE.parent))
from coverage import coords_path

WIDTHS = np.array([5 / 12, 1 / 3, 5 / 12, 1])
PAIRS = list(combinations(range(3), 2))
WORDS = np.array(
    [
        (i, *(3 + 3 * k + out for k, out in enumerate(t)))
        for i in range(3)
        for t in product(range(3), repeat=5)
        if t == min(t[k:] + t[:k] for k in range(5))
    ]
)
BANK = {}
RAW = MAT = ADJ = TRACE = None


def load_bank():
    global RAW, MAT, ADJ, TRACE
    with gzip.open(HERE.parent / "words/directions.txt.gz", "rt") as f:
        _, n, _ = f.readline().split()
        RAW = np.array(
            [list(map(int, f.readline().split())) for _ in range(int(n))], dtype=np.int32
        )
        for line in f:
            sign, d, a, b, c, e, k, *ids = map(int, line.split())
            if k:
                BANK[sign, d, (a, b, c, e)] = ids
    h = RAW.astype(float)
    # The determinant of the restriction to a unit ray's perpendicular plane is r*adj(H)r.
    matrices = np.zeros((len(h), 3, 3), dtype=np.complex128)
    for i in range(3):
        matrices[:, i, i] = h[:, i]
    for k, (i, j) in enumerate(PAIRS):
        matrices[:, i, j] = h[:, 3 + 2 * k] + 1j * h[:, 4 + 2 * k]
        matrices[:, j, i] = matrices[:, i, j].conj()
    adj = np.empty_like(matrices)
    for i, j in product(range(3), repeat=2):
        a, b = [k for k in range(3) if k != j]
        c, d = [k for k in range(3) if k != i]
        adj[:, i, j] = (-1) ** (i + j) * (
            matrices[:, a, c] * matrices[:, b, d] - matrices[:, a, d] * matrices[:, b, c]
        )
    MAT = h
    ADJ = np.stack(
        [
            *(adj[:, i, i].real for i in range(3)),
            *(component for i, j in PAIRS for component in (adj[:, i, j].real, adj[:, i, j].imag)),
        ],
        axis=1,
    )
    TRACE = h[:, :3].sum(axis=1)


def candidate_ids(sign, pos):
    ids = set()
    for offsets in product((-1, 0, 1), repeat=4):
        v = tuple(x + y for x, y in zip(pos, offsets))
        if min(v) < 0 or max(v) > 15:
            continue
        ids.update(BANK.get((sign, 16, v), BANK.get((sign, 12, tuple(k // 2 for k in v)), ())))
    return np.array(sorted(ids), dtype=int)


def center_and_active(rows, selected):
    A = rows[selected]
    r = linprog(
        [0, 0, 0, -1],
        A_ub=np.c_[-A, np.ones(len(A))],
        b_ub=np.zeros(len(A)),
        A_eq=[[1, 1, 1, 0]],
        b_eq=[1],
        bounds=[(0, 1)] * 3 + [(None, None)],
        method="highs",
    )
    return r.x[:3], r.x[3], np.array(selected)[r.ineqlin.marginals < -1e-7]


def choose(rows):
    p = np.ones(3) / 3
    chosen = []
    active = []
    slack = 0
    for _ in range(20):
        value = rows @ p
        j = int(np.argmin(value))
        if j in chosen or (chosen and value[j] >= slack - 1e-6):
            break
        chosen.append(j)
        p, slack, active = center_and_active(rows, chosen)
    return p, slack, list(active), chosen


def run(task):
    sign, pos = task
    ids = candidate_ids(sign, pos)
    if not len(ids):
        return None
    candidate = []
    # Re-use neighbouring normals on three interior points; exact replay selects words per cell.
    for shift in ([0.5] * 4, [0.22, 0.72, 0.38, 0.78], [0.78, 0.28, 0.62, 0.22]):
        B, X, cols = setup((np.array(pos) + shift) * WIDTHS / 16, sign)
        rays = B.reshape(18, 3)
        P = pack(rays)
        tr = TRACE[ids, None] - MAT[ids] @ P.T
        det = ADJ[ids] @ P.T
        ev = (tr - np.sqrt(np.maximum(0, tr * tr - 4 * det))) / 2
        lower = ev.reshape(-1, 6, 3).max(axis=2).min(axis=1)
        rows = MAT[ids, :3] - lower[:, None]
        rows /= np.maximum(1, np.linalg.norm(MAT[ids], axis=1))[:, None]
        p, slack, active, chosen = choose(rows)
        candidate.extend(RAW[ids[k]].tolist() for k in active + chosen)
        if shift == [0.5] * 4 and slack > -0.02:
            # Rank all 153 cyclic word representatives by concentration after steering.
            # A full Hermitian cut for each selected representative is fitted with an LP.
            h_extra = []
            for it in range(3):
                v = rays * np.sqrt(np.maximum(1e-8, p))
                v /= np.linalg.norm(v, axis=1)[:, None]
                rm = v[:, :, None] * v[:, None, :].conj()
                vals = np.linalg.eigvalsh(np.sum(rm[WORDS], axis=1))[:, -1]
                ranked = np.argsort(-vals)[:16]
                for w in WORDS[ranked]:
                    h = dual(X, cols, w, p)
                    if h is not None:
                        h_extra.append(h)
                if not h_extra:
                    break
                extra = np.array(h_extra, dtype=float)
                # The discovery shift is conservative and sufficient for ranking.
                extra_rows = extra[:, :3] / np.maximum(1, np.linalg.norm(extra, axis=1))[:, None]
                p, slack, active, chosen = choose(np.r_[rows, extra_rows])
                for k in active + chosen:
                    if k >= len(rows):
                        candidate.append(h_extra[k - len(rows)].tolist())
                if slack < -0.003:
                    break
            candidate.extend(h.tolist() for h in h_extra[:8])
    unique = list(dict.fromkeys(map(tuple, candidate)))[:56]
    return sign, list(pos), unique


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "base_cells", type=Path, help="leaf list emitted by ../words/verify.py --emit"
    )
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    load_bank()
    # Compute the residual fractions in each depth-16 tile from the 26-level base pass.
    counts = np.zeros(2 << 16, dtype=np.int32)
    with args.base_cells.open() as f:
        for line in f:
            s, d, *coords = map(int, line.split())
            path = coords_path(d, coords)
            offset = (s < 0) << 16
            if d >= 16:
                counts[offset + (path >> (d - 16))] += 1 << (26 - d)
            else:
                start = offset + (path << (16 - d))
                counts[start : start + (1 << (16 - d))] = 1 << 10
    left = 1 - counts / (1 << 10)
    tasks = [
        (s, v)
        for s in (1, -1)
        for v in product(range(16), repeat=4)
        if left[(int(s < 0) << 16) + coords_path(16, v)] > 0.015
    ]
    rng = np.random.default_rng(1426)
    rng.shuffle(tasks)
    print(f"Scanning {len(tasks)} residual tiles", flush=True)
    with concurrent.futures.ProcessPoolExecutor(
        args.jobs, mp_context=multiprocessing.get_context("fork")
    ) as pool, args.output.open("w") as f:
        for j, item in enumerate(pool.map(run, tasks, chunksize=8), 1):
            if item:
                print(json.dumps(item, separators=(",", ":")), file=f)
            if j % 1000 == 0:
                f.flush()
                print(j, flush=True)


if __name__ == "__main__":
    main()
