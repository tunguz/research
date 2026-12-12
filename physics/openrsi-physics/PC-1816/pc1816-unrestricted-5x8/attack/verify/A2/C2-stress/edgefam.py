#!/usr/bin/env python3
"""Stress test of claim C2: minimise the region_real residual (imported read-only) over
one-parameter families of states on the boundary of the admissible region, and at fixed states.

families (s1 = 1, h = 1/(2m)):
  'tri'   : s = (1, 1 - s3, s3), s3 = h + (S3MAX - h) sin^2(t0)       (closed triangle edge, free s3 >= h)
  'twom'  : s = (1, s2, h),      s2 = (1 - h) + h sin^2(t0)            (closed 2m edge, free s2)
  'fixed' : s fixed (given s2, s3)
Usage: python edgefam.py TAG core[,core] family [s2,s3|S3MAX] starts nfev workers out.json
"""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import least_squares

CORES = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
sys.path.insert(0, CORES)
sys.dont_write_bytecode = True
import region_real as RR  # noqa: E402

SRC = {'P4B11': (os.path.join(NONMAX, 'results/cegar_P4B11_state.json'), 15),
       'B8': (os.path.join(NONMAX, 'results/cegar_B8_state.json'), 13)}


class Fam:
    mode = 'closed'

    def __init__(self, fam, m, par):
        self.fam, self.h, self.par = fam, 1.0 / (2 * m), par

    def amps(self, t):
        h = self.h
        if self.fam == 'tri':
            smax = self.par
            s3 = h + (smax - h) * np.sin(t[0]) ** 2
            ds3 = (smax - h) * np.sin(2 * t[0])
            return 1 - s3, s3, -ds3, ds3
        if self.fam == 'twom':
            s2 = (1 - h) + h * np.sin(t[0]) ** 2
            return s2, h, h * np.sin(2 * t[0]), 0.0
        s2, s3 = self.par
        return s2, s3, 0.0, 0.0

    def state(self, t):
        s2, s3, d2, d3 = self.amps(t)
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.zeros((2, 3))
        dg[0, 1] = 2 * s2 * d2
        dg[0, 2] = 2 * s3 * d3
        return g, dg


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def work(args):
    P, ce, m, fam, par, seed, nfev = args
    pb = RR.Problem(P, ce, m, 'closed')
    pb.region = Fam(fam, m, par)
    rng = np.random.default_rng(seed)
    z0 = pb.start(rng, t=np.array([rng.uniform(0, np.pi), 0.0]))
    nv = pb.nvec
    if fam == 'fixed':
        t = z0[6 * nv:]
        f = lambda y: pb.fun(np.concatenate([y, t]))
        j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
        r = least_squares(f, z0[:6 * nv], jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        z = np.concatenate([r.x, t])
    else:
        # only t0 is a real parameter: freeze t1 by dropping its Jacobian column
        t1 = z0[6 * nv + 1]
        f = lambda y: pb.fun(np.concatenate([y, [t1]]))
        j = lambda y: pb.jac(np.concatenate([y, [t1]]))[:, :6 * nv + 1]
        r = least_squares(f, z0[:6 * nv + 1], jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        z = np.concatenate([r.x, [t1]])
    c = float(np.sum(pb.fun(z)[:pb.mcore] ** 2))
    s2, s3, _, _ = pb.region.amps(z[6 * nv:])
    return seed, c, float(s2), float(s3), z.tolist()


if __name__ == '__main__':
    tag, ks, fam = sys.argv[1], [int(k) for k in sys.argv[2].split(',')], sys.argv[3]
    par = [float(x) for x in sys.argv[4].split(',')]
    par = par[0] if fam == 'tri' else (tuple(par) if fam == 'fixed' else None)
    starts, nfev, workers, outf = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    path, m = SRC[tag]
    cores = json.load(open(path))['cores']
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k in ks:
            ce, P = compress([tuple(map(tuple, e)) for e in cores[k]])
            jobs = [(P, ce, m, fam, par, 1000 + s, nfev) for s in range(starts)]
            res = sorted(pool.imap_unordered(work, jobs, chunksize=1), key=lambda r: r[1])
            key = f'{tag}:{k}:{fam}:{sys.argv[4]}'
            out[key] = {'starts': starts, 'nfev': nfev, 'best': res[0][1], 'best_s': [1.0, res[0][2], res[0][3]],
                        'top5': [[r[1], r[2], r[3]] for r in res[:5]], 'z_best': res[0][4],
                        'all': [[r[1], r[3]] for r in res]}
            json.dump(out, open(outf, 'w'))
            print(f'[{time.time()-t0:6.0f}s] {key}: best {res[0][1]:.3e} at s=(1,{res[0][2]:.6f},{res[0][3]:.6f}); '
                  f'top5 ' + ', '.join(f'{r[1]:.2e}@s3={r[3]:.5f}' for r in res[:5]), flush=True)
