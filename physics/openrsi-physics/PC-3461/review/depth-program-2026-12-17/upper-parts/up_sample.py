"""Certified sampling of the upper parts (orders 4-12) along the floating-point fibers of
Experiment 2, and measurement of the largest certifiable chart tile.

For every order n, every level tau of ../../depth-experiments-2026-12-17 Experiment 2 and NPTS points
spread evenly along each traced fiber, this script

 1. takes the numerical solution X (8 unknowns, exp2 convention) from the Experiment 2 data;
 2. picks a two-coordinate chart (jf) among CHARTS with the smallest floating-point condition number;
 3. runs the parametric Krawczyk test of up_core.certify_chart on the tile
        X[jf[i]] in [x - h|x|, x + h|x|]   (i = 1, 2),
    for h = 1e-6 (the certified sample) and then doubles h until the test fails (largest tile hmax);
 4. on the certified h = 1e-6 tile, counts the zeros of Y = G''/e on both halves over the whole
    enclosure (up_shoot.cpp ycount), so that the order n = (number of zeros of Y) - 1 is certified,
    and encloses K and the sign of eL.

What a passed sample proves (CERTIFIED, outward-rounded interval arithmetic with validated Taylor
remainders): for every value of the two chart coordinates in the tile there is exactly one solution
of the gluing equations in the enclosure box; it is a regular two-axis profile (Q, G > 0 on every
step, g, a, P0, K > 0) of order n; K lies in the printed interval.

Usage:  UP_SCRATCH=SCRATCH EXP2_DATA=DIR python3 -B up_sample.py [--orders 4 5 ...] [--npts 24] [--jobs 4]
EXP2_DATA is the folder with exp2_fibers_nXX.npz (Experiment 2 bulk data).  Output: SCRATCH/sample_nXX.csv
and a summary on stdout.
"""
import argparse
import csv
import math
import os
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
CHARTS = [(3, 7), (3, 2), (3, 6), (2, 7), (6, 7), (0, 7), (1, 7), (3, 1), (3, 5)]


def kstar_tau(n, K):
    l = n + 3
    b = 10 / (3 * l * (l + 1) - 8)
    return math.log(32 / 729 / K) / b ** 2


def work(args):
    n, tau, i, x = args
    import up_core as U
    x = np.asarray(x, float)
    sl, sr = U.plan_pair(x)
    if sl is None or sr is None:
        return dict(n=n, tau=tau, i=i, ok=0, why="plan")
    Vc = U.ms_centre(x, sl, sr)
    if Vc is None:
        return dict(n=n, tau=tau, i=i, ok=0, why="nodes")
    M = len(Vc)
    st, F0lo, F0hi, D0lo, D0hi, _ = U.ms_eval(Vc, Vc, 0.0, 0.0, sl, sr, 4)
    Dm = 0.5 * (D0lo[: M - 2] + D0hi[: M - 2])
    best = None
    for jf in CHARTS:
        idx = [k for k in range(M) if k not in jf]
        if any(abs(x[j]) < 1e-12 for j in jf):
            continue
        try:
            cnd = np.linalg.cond(Dm[:, idx])
        except Exception:
            continue
        if best is None or cnd < best[0]:
            best = (cnd, jf)
    if best is None:
        return dict(n=n, tau=tau, i=i, ok=0, why="chart")
    jf = best[1]

    def box(h):
        return tuple((x[j] - h * abs(x[j]), x[j] + h * abs(x[j])) for j in jf)

    t0 = time.time()
    r = U.certify_chart(jf, x, box(1e-6), sl, sr)
    out = dict(n=n, tau=tau, i=i, jf=f"{jf[0]}{jf[1]}", cond=best[0], M=M, eL=x[3], ok=int(r["ok"]), why=r["why"])
    if not r["ok"]:
        return out
    # certified zero count of Y over the whole enclosure (flags: positivity + zeros)
    Elo, Ehi = r["Elo"], r["Ehi"]
    # zeros of Y counted over the whole Krawczyk box (it contains the unique solution)
    st2, _, _, _, _, z = U.ms_eval(r["Vlo"], r["Vhi"], 0.0, 0.0, sl, sr, 3 | 4)
    out.update(Klo=r["Klo"], Khi=r["Khi"], eLlo=Elo[3], eLhi=Ehi[3], zl=z[0], zr=z[1],
               order=(z[0] + z[1] - 1) if st2 == 0 else -1, zst=st2)
    # largest tile
    h, hmax = 2e-6, 1e-6
    while h < 0.05:
        rr = U.certify_chart(jf, x, box(h), sl, sr)
        if not rr["ok"]:
            break
        hmax = h
        h *= 2
    out.update(hmax=hmax, secs=time.time() - t0)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--orders", type=int, nargs="*", default=[4, 5, 6, 7, 8, 9, 10, 11, 12])
    ap.add_argument("--npts", type=int, default=24)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    data = pathlib.Path(os.environ["EXP2_DATA"])
    scratch = pathlib.Path(os.environ["UP_SCRATCH"])
    import up_core as U
    U.lib()
    for n in a.orders:
        d = np.load(data / f"exp2_fibers_n{n:02d}.npz")
        tasks = []
        for key in [k for k in d.files if k.startswith("X_")]:
            tau = float(key[2:])
            X = d[key]
            for i in np.linspace(0, len(X) - 1, a.npts, endpoint=False).astype(int):
                tasks.append((n, float(tau), int(i), X[i].tolist()))
        t0 = time.time()
        with ProcessPoolExecutor(a.jobs) as ex:
            res = list(ex.map(work, tasks, chunksize=4))
        keys = ["n", "tau", "i", "jf", "cond", "M", "eL", "ok", "why", "Klo", "Khi", "eLlo", "eLhi", "zl", "zr",
                "order", "zst", "hmax", "secs"]
        with open(scratch / f"sample_n{n:02d}.csv", "w", newline="") as f:
            w = csv.DictWriter(f, keys)
            w.writeheader()
            for r in res:
                w.writerow({k: r.get(k, "") for k in keys})
        ok = [r for r in res if r["ok"]]
        orders = sorted(set(r.get("order") for r in ok))
        hm = [r["hmax"] for r in ok if "hmax" in r]
        print(f"n={n}: {len(ok)}/{len(res)} certified, orders {orders}, hmax median {np.median(hm):.2g} "
              f"min {np.min(hm):.2g}, {time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
