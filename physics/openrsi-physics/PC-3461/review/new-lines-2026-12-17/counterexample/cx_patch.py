"""Recompute the failed return samples of existing census files with the current shooter and write them back.
Floating point.

The census was run with a shooter that stopped return shots once G passed 5/4 after the return witness.
Such shots are never solutions, but they sit next to near-matches (It just below an integer), so the gaps
they leave can hide a crossing. The current cx_shoot.cpp allows G < 3 after the witness, where these shots
reach the cap normally. Every sample that already had a phase is unchanged by this (the cap only acts on
shots that would otherwise have been stopped), so patching the failed ones makes each file consistent with
the current shooter.

Run:  python cx_patch.py SCRATCH subdir [procs=3]     (needs CX_LIB)
"""
import glob
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402


def job(args):
    K, pts = args
    return [C.shot(a, b, K, want=2, lo=(la, lb)) for a, b, la, lb in pts]


def main():
    scratch, sub = pathlib.Path(sys.argv[1]), sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    for f in sorted(glob.glob(str(scratch/sub/'K*.npz'))):
        z = dict(np.load(f))
        out, dist, rho_s, th, c, K = z['out'], z['dist'], z['rho_s'], z['theta'], z['c'], float(z['K'])
        # only samples farther than 1e-6 rho_s from the stable curve (those are evaluated in plain double in
        # cx_census.py too); deeper failures are at the precision floor and are ignored by the analysis anyway
        idx = np.argwhere(~np.isnan(dist) & (out[:, :, 1] != 2) & (out[:, :, 0] == -1)
                          & (dist > 1e-6*rho_s[:, None]))
        if len(idx) == 0:
            continue
        pts = []
        for i, k in idx:
            e = np.array([math.cos(th[i]), math.sin(th[i])])
            A = c + (rho_s[i] - dist[i, k])*e
            pts.append((A[0], A[1], 0.0, 0.0))
        chunks = [(K, pts[j::procs*4]) for j in range(procs*4)]
        with Pool(procs) as pool:
            parts = pool.map(job, chunks)
        res = [None]*len(pts)
        for j in range(procs*4):
            for q, o in zip(range(j, len(pts), procs*4), parts[j]):
                res[q] = o
        fixed = 0
        for (i, k), o in zip(idx, res):
            out[i, k] = o
            fixed += int(o[1] == 2)
        z['out'] = out
        np.savez_compressed(f, **z)
        print('%s: %d failed return samples recomputed, %d now with a phase' % (pathlib.Path(f).name, len(idx), fixed),
              flush=True)


if __name__ == '__main__':
    main()
