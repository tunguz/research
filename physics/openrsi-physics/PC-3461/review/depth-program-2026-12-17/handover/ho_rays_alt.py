"""Robustness of the radial chart to its centre (floating point).

Re-samples the phase along rays from an ALTERNATIVE centre (the area centroid of the closed stable curve in
the scaled plane, instead of the lower homogeneous data c(K)) to every traced curve point, with the sampling
of ho_trace.py, and counts the crossings of every integer level. Uses the traces of ho_trace.py.
Output: one summary line per level on stdout and in OUT/ho_rays_alt.txt (appended).

Run:  python3 ho_rays_alt.py SCRATCH K OUT [processes]
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

import ho_analysis as H
import ho_trace as T


def ray_job(args):
    K, hi, lo, X, Xc = args
    fr = T.Frame(K)
    L = float(np.linalg.norm(Xc - X))
    u = (Xc - X)/L
    dA = fr.dirA(u)
    dl = np.concatenate([10.0**np.arange(-11, math.log10(0.05*L), 0.125), np.linspace(0.05*L, 0.985*L, 130)])
    I = np.full(len(dl), np.nan)
    for k, d in enumerate(dl):
        o = T.shot(hi, (lo[0] + d*dA[0], lo[1] + d*dA[1]), K, mode=1)
        if o[0] == -1 and o[1] == 1:
            I[k] = o[14]
        elif o[0] == 1:
            I[k] = -1.0
    return dl, I


def main():
    K = float(sys.argv[2])
    out = pathlib.Path(sys.argv[3])
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    Bs = [H.load_branch(K, b) for b in (1, -1)]
    closed = np.concatenate([Bs[0]['X'], Bs[1]['X'][::-1][:-1]])
    x, y = closed[:, 0], closed[:, 1]
    cr = x*np.roll(y, -1) - np.roll(x, -1)*y
    A = cr.sum()/2
    cen = np.array([((x + np.roll(x, -1))*cr).sum()/(6*A), ((y + np.roll(y, -1))*cr).sum()/(6*A)])
    ang = np.unwrap(np.arctan2(y - cen[1], x - cen[0]))
    star = bool(np.all(np.diff(ang) > 0) or np.all(np.diff(ang) < 0))
    jobs = []
    for B in Bs:
        for i in range(len(B['X'])):
            jobs.append((K, tuple(B['Ahi'][i]), tuple(B['Alo'][i]), B['X'][i], cen))
    with Pool(procs) as pool:
        res = pool.map(ray_job, jobs, chunksize=4)
    g, o = H.gam_om(K)
    nmax = int(math.floor(-math.log(1e-9)*o/(math.pi*g))) - 1
    N = next(n for n in range(0, 10**4) if K <= H.Kn(n))
    bad = {}
    for dl, I in res:
        for n in range(N, nmax + 1):
            if H.crossings(I, dl, n + 1)[0] != 1:
                bad[n] = bad.get(n, 0) + 1
    line = ('K=%.7g centre(centroid)=(%.3f, %.3f) vs c(K)=(%.3f, %.3f) star=%s rays=%d N(K)=%d nmax=%d '
            'rays with != 1 crossing by order: %s' % (K, cen[0], cen[1], Bs[0]['Xc'][0], Bs[0]['Xc'][1], star,
                                                       len(jobs), N, nmax, bad or 'none'))
    print(line)
    with open(out / 'ho_rays_alt.txt', 'a') as fh:
        fh.write(line + '\n')


if __name__ == '__main__':
    main()
