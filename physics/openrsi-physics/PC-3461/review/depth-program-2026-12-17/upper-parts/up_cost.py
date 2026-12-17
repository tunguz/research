"""Cost estimate (FLOATING POINT bookkeeping) for covering a whole upper part with certified tiles.

Input: the Experiment 2 fibers and the certified sample of up_sample.py (largest certified relative tile
half-width hmax and seconds per tile).  A tile of the two-coordinate chart (eL, c) has half-widths
h * max(|x|, floor) in each coordinate (floor = 1% of the median |x| on the fiber, to pass eL = 0).
For consecutive tabulated levels tau_i < tau_{i+1} the strip between the two fibers needs about
    L_i * W_i  tiles,
where L_i is the length of fiber i in tile units (sum over consecutive points of the larger coordinate
increment divided by the local tile width) and W_i the median distance, in tile units, between points of
fibers i and i+1 with the same angle in the scaled chart (rho/b / A_rho, h / A_h).  The top strip
(K above the four_capture strip for n = 4, or the tabulated top level) is added the same way from the
peak.  Output: tiles and core-hours per order, for the median hmax measured, and for hypothetical
tiles 10, 100 and 1000 times wider (what a higher-order method would need to reach).

Usage:  UP_SCRATCH=SCRATCH EXP2_DATA=DIR python3 -B up_cost.py > up_cost.txt
"""
import csv
import math
import os
import pathlib

import numpy as np


def angle(o, b):
    rho, h = o[:, 4] / b, o[:, 9]
    return np.arctan2(h / (np.abs(h).max() + 1e-300), rho / (np.abs(rho).max() + 1e-300))


def tiles(Xa, Xb, oa, ob, b, h):
    cols = [3, 7]
    fl = [0.01 * np.median(np.abs(Xa[:, j])) for j in cols]
    w = lambda x, j, f: 2 * h * np.maximum(np.abs(x), f)
    # length of fiber a in tile units
    L = 0.0
    for t, j in enumerate(cols):
        pass
    d = np.zeros(len(Xa) - 1)
    for t, j in enumerate(cols):
        x = Xa[:, j]
        d = np.maximum(d, np.abs(np.diff(x)) / w(0.5 * (x[1:] + x[:-1]), j, fl[t]))
    L = d.sum()
    # transverse distance by matching angles
    ta, tb = angle(oa, b), angle(ob, b)
    order = np.argsort(tb)
    tbs = tb[order]
    W = []
    for i in range(0, len(Xa), max(1, len(Xa) // 64)):
        k = order[min(np.searchsorted(tbs, ta[i]), len(tbs) - 1)]
        m = 0.0
        for t, j in enumerate(cols):
            m = max(m, abs(Xb[k, j] - Xa[i, j]) / w(Xa[i, j], j, fl[t]))
        W.append(m)
    return L, float(np.median(W))


def main():
    data = pathlib.Path(os.environ["EXP2_DATA"])
    scr = pathlib.Path(os.environ["UP_SCRATCH"])
    print("Cost of a full tile cover of each upper part (eL, c chart), FLOATING POINT bookkeeping")
    print("n   certified/sampled  hmax_median  sec/tile  tiles(hmax)   core-h(hmax)  tiles(10x)  tiles(100x)  tiles(1000x)")
    for n in range(4, 13):
        f = scr / f"sample_n{n:02d}.csv"
        if not f.exists():
            continue
        rows = list(csv.DictReader(open(f)))
        ok = [r for r in rows if r["ok"] == "1" and r.get("hmax")]
        hm = float(np.median([float(r["hmax"]) for r in ok]))
        # seconds per certify_chart call: the sample's time covers ~log2(hmax/1e-6)+2 calls
        spt = float(np.median([float(r["secs"]) / (math.log2(float(r["hmax"]) / 1e-6) + 2) for r in ok]))
        d = np.load(data / f"exp2_fibers_n{n:02d}.npz")
        l = n + 3
        b = 10 / (3 * l * (l + 1) - 8)
        keys = sorted([k for k in d.files if k.startswith("X_")], key=lambda k: float(k[2:]))
        tot = {1: 0.0, 10: 0.0, 100: 0.0, 1000: 0.0}
        for a, c in zip(keys[:-1], keys[1:]):
            for s in tot:
                L, W = tiles(d[a], d[c], d["obs_" + a[2:]], d["obs_" + c[2:]], b, hm * s)
                tot[s] += max(L, 1) * max(W, 1)
        # cap between the peak and the first tabulated level: about L^2 / (2 pi) tiles of the first fiber
        for s in tot:
            L, _ = tiles(d[keys[0]], d[keys[1]], d["obs_" + keys[0][2:]], d["obs_" + keys[1][2:]], b, hm * s)
            tot[s] += L * L / (2 * math.pi)
        print(f"{n:<3} {len(ok):>4}/{len(rows):<4}         {hm:.2e}     {spt:.3f}    {tot[1]:.2e}     "
              f"{tot[1] * spt / 3600:.2e}      {tot[10]:.2e}    {tot[100]:.2e}     {tot[1000]:.2e}")


if __name__ == "__main__":
    main()
