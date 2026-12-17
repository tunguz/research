"""How many boxes of the order-four candidate cover (research/detached/general/four_candidates.txt.gz,
four_exhaust.md) can meet the upper part K >= KLO, and how far they are from the attached fiber surface.

Box format (four_exhaust.md, "Cover and elimination"): square 128 i + j with lower corner (i, j)/128 in
(g, q); tilts alpha, beta times 2^11; centre-radius pairs of g, q, z times 2^38; w = z + alpha (g - g_c)
+ beta (q - q_c) with (g_c, q_c) the square centre; K = 2 g q (1 - q) w^2, p = (1 - q) w, D = q w.
The K range of each box is bounded here by naive interval evaluation in double precision with a 1e-12
relative safety margin (bookkeeping only, not a certificate).

The second part compares the boxes with the order-four fibers of Experiment 2: each solution there has
two ends; at each end (unit-slope gauge) g = G(0), p = P(0) and D = K / (2 g p).  It reports the number of
upper-part boxes that contain at least one end of a traced fiber point (FLOATING POINT), i.e. the boxes
that a certified exclusion would have to resolve by placing their solutions on the certified family.

Usage: EXP2_DATA=DIR python3 -B up_apriori.py
"""
import gzip
import os
import pathlib

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
COVER = HERE.parents[2] / "research" / "detached" / "general" / "four_candidates.txt.gz"
KLO = 0.0346


def boxes():
    rows = []
    with gzip.open(COVER, "rt") as f:
        next(f)
        for line in f:
            rows.append([int(t) for t in line.split()])
    return np.array(rows, dtype=float)


def main():
    B = boxes()
    sq = B[:, 0].astype(int)
    gi, qj = sq // 128, sq % 128
    gcs, qcs = (gi + 0.5) / 128, (qj + 0.5) / 128
    al, be = B[:, 1] / 2**11, B[:, 2] / 2**11
    g, rg, q, rq, z, rz = [B[:, 3 + k] / 2**38 for k in range(6)]
    wlo = z - rz - np.abs(al) * (np.abs(g - gcs) + rg) - np.abs(be) * (np.abs(q - qcs) + rq)
    whi = z + rz + np.abs(al) * (np.abs(g - gcs) + rg) + np.abs(be) * (np.abs(q - qcs) + rq)
    qq = np.maximum(q * (1 - q) + np.abs(1 - 2 * q) * rq + rq**2, 0)
    Kup = 2 * (g + rg) * qq * np.maximum(wlo**2, whi**2) * (1 + 1e-12)
    up = Kup >= KLO
    print(f"cover boxes: {len(B)}; boxes whose K can reach {KLO}: {up.sum()}")
    print(f"  their g range [{(g - rg)[up].min():.4f}, {(g + rg)[up].max():.4f}], q range "
          f"[{(q - rq)[up].min():.4f}, {(q + rq)[up].max():.4f}]")
    data = os.environ.get("EXP2_DATA")
    if not data:
        return
    d = np.load(pathlib.Path(data) / "exp2_fibers_n04.npz")
    # ends of the traced fibers in (g, q, w): unit slope gauge.  From the fixed-interval germ
    # (g, u, a, e): P0 = a u + 2 g (1 - g) is gauge invariant (ODD_PEAKS.md section 1), K as computed.
    pts = []
    for key in [k for k in d.files if k.startswith("X_")]:
        X = d[key]
        for x in X:
            for z4 in (x[0:4], np.array([x[4], x[5], x[6], x[7] * x[3]])):
                gg, uu, aa, ee = z4
                P0 = aa * uu + 2 * gg * (1 - gg)
                K = 2 * gg * P0 * (-0.3 * aa**3 * ee + 2 * (1 - gg) * (P0 - gg))
                D = K / (2 * gg * P0)
                w = P0 + D
                pts.append((gg, D / w, w))
    pts = np.array(pts)
    idx = np.where(up)[0]
    hit = np.zeros(len(B), bool)
    for k in idx:
        m = ((np.abs(pts[:, 0] - g[k]) <= rg[k]) & (np.abs(pts[:, 1] - q[k]) <= rq[k]))
        if not m.any():
            continue
        P = pts[m]
        wc = z[k] + al[k] * (P[:, 0] - gcs[k]) + be[k] * (P[:, 1] - qcs[k])
        if (np.abs(P[:, 2] - wc) <= rz[k]).any():
            hit[k] = True
    print(f"upper-part boxes containing an end of a traced order-4 fiber point (FP): {hit[up].sum()} of {up.sum()}")


if __name__ == "__main__":
    main()
