#!/usr/bin/env python3
"""Find candidate single-word Hermitian normals using plane-sampled LP and eigenvalue refinement."""
from pathlib import Path
import argparse
import gzip
import json
from random import Random
import numpy as np
from scipy.optimize import linprog
from itertools import combinations, product
from concurrent.futures import ProcessPoolExecutor

HERE = Path(__file__).resolve().parent
C = tuple(combinations(range(3), 2))


def unitary(t, sc):
    (a, A), (b, B), (c, C), (d, E) = [
        ((1 - x * x) / (1 + x * x), 2 * x / (1 + x * x)) for x in t
    ]
    e = sc * d + 1j * E
    return np.array(
        [
            [-c * A * e - C * B * a, c * a * e - C * B * A, C * b],
            [b * a, b * A, B],
            [C * A * e - c * B * a, -C * a * e - c * B * A, c * b],
        ]
    )


def pack(v):
    m = v[..., :, None] * v[..., None, :].conj()
    return np.stack(
        [
            *(m[..., i, i].real for i in range(3)),
            *(2 * x for i, j in C for x in (m[..., i, j].real, m[..., i, j].imag)),
        ],
        -1,
    )


def herm(h):
    d = np.diag(h[:3]).astype(complex)
    for k, (i, j) in enumerate(C):
        d[i, j] = h[3 + 2 * k] + 1j * h[4 + 2 * k]
        d[j, i] = d[i, j].conj()
    return d


def setup(t, sc):
    u = unitary(t, sc)
    z = np.exp(2j * np.pi / 5)
    B = np.array(
        [np.eye(3)] + [(z ** (k * np.arange(3))[:, None] * u).T for k in range(5)]
    )
    # plane sample vectors and independent compression basis for each ray.
    rays = B.reshape(18, 3)
    X = np.array(
        [[basis[(j + 1) % 3], basis[(j + 2) % 3]] for basis in B for j in range(3)]
    )
    sample = np.array(
        [[1, 0], [0, 1]]
        + [[1, s * np.exp(2j * np.pi * k / 8)] for s in [0.6, 1.5] for k in range(8)]
    )
    sample = sample / (np.linalg.norm(sample, axis=1)[:, None])
    cols = pack(np.einsum("sk,mkn->msn", sample, X))
    return B, X, cols


def best_words(X, G, trials, rng, n):
    # Hermitian normal plus the optimal scalar shift onto the boundary.
    eig = lambda M: np.linalg.eigvalsh(M)[..., 0]
    nrm = rng.normal(size=(trials, 9))
    nrm /= np.linalg.norm(nrm, axis=1)[:, None]
    mats = np.array([herm(h) for h in nrm])
    ev = eig(X.conj()[None] @ mats[:, None] @ np.swapaxes(X, 1, 2)[None])
    s = ev.reshape(-1, 6, 3)
    labels = s.argmax(-1)
    score = s.max(-1).min(-1) - nrm[:, :3] @ G
    best = []
    for k in np.argsort(-score):
        w = labels[k].tolist()
        tail = w[1:]
        tta = min(tail[s:] + tail[:s] for s in range(5))
        w = (w[0], *(3 + 3 * k + a for k, a in enumerate(tta)))
        if w not in best:
            best.append(w)
            if len(best) == n:
                break
    return best


def dual(X, cols, word, G):
    c = np.r_[G, [0] * 6]
    w = np.array(word)
    A = cols[w].reshape(-1, 9)
    for it in range(5):
        r = linprog(c, A_ub=-A, b_ub=np.zeros(len(A)), bounds=(-1, 1), method="highs")
        if not r.success or r.fun > -0.002:
            return None
        h = r.x
        H = herm(h)
        T = X[w].conj() @ H @ X[w].transpose(0, 2, 1)
        ev, vec = np.linalg.eigh(T)
        margin = min(ev[:, 0])
        if -margin < max(0.0008, -r.fun * 0.12) or it == 4:
            # Maximize the word and retain the exact integer normal, leaving
            # 40 percent of the negative objective as positive robustness.
            all_ev = np.linalg.eigvalsh(X.conj() @ H @ X.transpose(0, 2, 1))[:, 0]
            margins = all_ev.reshape(6, 3).max(-1)
            margin = min(margins)
            if -r.fun + margin < 0.002:
                return None
            h[:3] += -margin + 0.12 * (-r.fun + margin) + 0.00012
            return np.rint(h * 10000).astype(int)
        v = np.einsum("bk,bkj->bj", vec[:, :, 0], X[w])
        A = np.concatenate([A, pack(v)])


def g_center(hs):
    # Maximize common signed slack then enforce interior of feasible state triangle.
    A = np.array([v[:3] / max(abs(v[:3])) for v in hs] + list(np.eye(3)))
    rr = linprog(
        [0, 0, 0, -1],
        A_ub=np.c_[-A, np.ones(len(A))],
        b_ub=np.zeros(len(A)),
        A_eq=[[1, 1, 1, 0]],
        b_eq=[1],
        bounds=[(0, None)] * 3 + [(None, None)],
        method="highs",
    )
    return rr.x[:3], rr.x[3], -rr.ineqlin.marginals


def owner(task):
    sign, idx, n = task
    widths = np.array([5 / 12, 1 / 3, 5 / 12, 1])
    t = (np.array(idx) + 0.5) / n * widths
    B, X, cols = setup(t, sign)
    seed = int(np.ravel_multi_index(idx, (n,) * 4)) * 2 + (sign > 0)
    rng = np.random.default_rng(seed)
    G = np.ones(3) / 3
    hs = []
    for it in range(8):
        proposals = best_words(X, G, 320, rng, 12)
        # Include the three constant-column words, and the strongest axial
        # selections under a pool of independent Hermitian normals.
        proposals.extend(
            [
                (i, *(3 + 3 * k + a for k in range(5)))
                for i in range(3)
                for a in range(3)
            ]
        )
        added = 0
        for w in dict.fromkeys(proposals):
            h = dual(X, cols, w, G)
            if h is not None:
                hs.append(h)
                added += 1
        if added == 0:
            if it < 2:
                continue
            break
        G, sl, weights = g_center(hs)
        if sl < -0.0003:
            # Return the active conflicting cuts plus other usable separators.
            active = [j for j, p in enumerate(weights[: len(hs)]) if p > 1e-8]
            rest = [j for j in range(len(hs)) if j not in active]
            return [
                sign,
                list(idx),
                [hs[j].tolist() for j in active],
                [hs[j].tolist() for j in rest],
            ]
    return [sign, list(idx), [], [h.tolist() for h in hs]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mesh", type=int, choices=(4, 8, 16))
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    size = args.mesh
    picks = (
        gzip.decompress((HERE / "fine_targets.bits.gz").read_bytes())
        if size == 16
        else None
    )
    tasks = []
    for k, (s, idx) in enumerate(product((1, -1), product(range(size), repeat=4))):
        if picks is None or (picks[k // 8] >> (k % 8)) & 1:
            tasks.append((s, idx, size))
    Random(1816 if size == 16 else 2402).shuffle(tasks)
    with args.output.open("w") as out, ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(owner, tasks, chunksize=8):
            print(json.dumps(result, separators=(",", ":")), file=out)
    print(f"Discovered directions at {len(tasks)} tile centres.")


if __name__ == "__main__":
    main()
