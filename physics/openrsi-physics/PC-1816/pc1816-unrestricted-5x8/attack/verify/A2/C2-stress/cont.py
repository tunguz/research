#!/usr/bin/env python3
"""Continuation in s3 (adversarial check of 'positive minimum at the 2m edge').

For a core, find a near-realization at small s3 (s1 = 1, s2 free in [1 - s3, 1], i.e. on the closed
triangle side of the admissible strip; at s3 = h this is exactly the closed 2m edge) from random starts,
then raise s3 in small steps up to S3END (>= h = 1/2m), warm-starting each step from the previous
minimiser (unitaries and s2).  Records f(s3) = least residual along the continuation path, to compare
with the track's minimum at the 2m edge and to see whether the residual stays positive at s3 = h.
Usage: python cont.py TAG core[,core] starts out.json   (one process per core via Pool(2))
"""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import least_squares
import edgefam as EF
import region_real as RR

S3_SCHED = [0.004, 0.006, 0.008, 0.01, 0.0125, 0.015, 0.0175, 0.02, 0.0225, 0.025, 0.0275, 0.03, 0.0315,
            1 / 30, 0.035, 0.0365, 1 / 26, 0.04, 0.045, 0.05]


class Cont:
    mode = 'closed'

    def __init__(self, s3):
        self.s3 = s3

    def amps(self, t):
        s3 = self.s3
        s2 = (1 - s3) + s3 * np.sin(t[0]) ** 2
        return s2, s3, s3 * np.sin(2 * t[0]), 0.0

    def state(self, t):
        s2, s3, d2, _ = self.amps(t)
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.zeros((2, 3))
        dg[0, 1] = 2 * s2 * d2
        return g, dg


def solve(pb, y0, t1, nfev):
    nv = pb.nvec
    f = lambda y: pb.fun(np.concatenate([y, [t1]]))
    j = lambda y: pb.jac(np.concatenate([y, [t1]]))[:, :6 * nv + 1]
    r = least_squares(f, y0, jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return float(np.sum(f(r.x)[:pb.mcore] ** 2)), r.x


def run_core(args):
    tag, k, starts = args
    path, m = EF.SRC[tag]
    cores = json.load(open(path))['cores']
    ce, P = EF.compress([tuple(map(tuple, e)) for e in cores[k]])
    pb = RR.Problem(P, ce, m, 'closed')
    nv = pb.nvec
    rng = np.random.default_rng(12345 + k)
    pb.region = Cont(S3_SCHED[0])
    best = (np.inf, None)
    for s in range(starts):
        z0 = pb.start(rng, t=np.array([rng.uniform(0, np.pi), 0.0]))
        c, y = solve(pb, z0[:6 * nv + 1], 0.0, 6000)
        if np.isfinite(c) and c < best[0]:
            best = (c, y)
    path_out = []
    y = best[1]
    for s3 in S3_SCHED:
        pb.region = Cont(s3)
        c2, y2 = solve(pb, y, 0.0, 12000)
        if np.isfinite(c2):
            c, y = c2, y2
        else:
            c = float('nan')
        s2 = pb.region.amps(y[6 * nv:])[0]
        path_out.append([s3, float(s2), c])
    return tag, k, path_out


if __name__ == '__main__':
    tag = sys.argv[1]
    ks = [int(k) for k in sys.argv[2].split(',')]
    starts, outf = int(sys.argv[3]), sys.argv[4]
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    with Pool(2) as pool:
        for tag_, k, po in pool.imap_unordered(run_core, [(tag, k, starts) for k in ks]):
            out[f'{tag_}:{k}'] = po
            json.dump(out, open(outf, 'w'), indent=1)
            print(f'[{time.time()-t0:5.0f}s] {tag_} core {k}: ' + ' '.join(f'{a:.4f}/{b:.4f}:{c:.1e}' for a, b, c in po), flush=True)
