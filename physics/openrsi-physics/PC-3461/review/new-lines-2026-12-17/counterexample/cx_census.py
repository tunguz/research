"""Component census of the phase It at fixed K, on rays from the lower homogeneous data c(K). Floating point.

For each K:
  1. N rays from c(K) in the plane A = (log g, log p). On each ray the return side is marched outward
     (side-only shots), checked to be one interval [0, rho_s) (star shape), and its end rho_s (the stable
     curve) is located by bisection, finally in double-double (hi = c + rho0 e, lo = t e).
  2. The smooth half-time phase It (cx_shoot.cpp) is sampled on the ray at
        rho/rho_s = k/NLIN (k = 1 .. NLIN-1)   and   rho = rho_s (1 - 10^-u), u = U0 .. UMAX step 1/PERDEC,
     then intervals where It changes by more than DI_MAX are bisected (up to REFINE rounds).
  3. Saved: SCRATCH/census/K<K>.npz with the samples (It, I, d0, slope ratio, right-end data, flags).

Run:  python cx_census.py SCRATCH K1,K2,... [nrays=720] [procs=3]
Needs CX_LIB pointing at the compiled cx_shoot.cpp. Options (environment): CX_THETA=th0,th1 restricts the rays
to a sector (local refinement), CX_SUBDIR the output subfolder (default census), CX_NLIN, CX_PERDEC, CX_UMAX,
CX_DIMAX (largest It step between samples after refinement, default 0.2), CX_REFINE (rounds, default 6).
"""
import math
import os
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402

NLIN = int(os.environ.get('CX_NLIN', '48'))
PERDEC = int(os.environ.get('CX_PERDEC', '12'))
U0 = math.log10(NLIN)
UMAX = float(os.environ.get('CX_UMAX', '13'))
DI_MAX = float(os.environ.get('CX_DIMAX', '0.2'))
REFINE = int(os.environ.get('CX_REFINE', '6'))


def is_return(o):
    return o[0] == -1


def side_dd(hi, lo, K):
    o = C.shot(hi[0], hi[1], K, want=0, lo=lo)
    return o


def ray_job(args):
    K, c, thetas = args
    res = []
    for th in thetas:
        e = np.array([math.cos(th), math.sin(th)])
        # 1. march outward
        rho = 0.01
        prev_ret = True
        trans = []
        last_ret = 0.0
        first_out = None
        while rho < 40:
            A = c + rho*e
            if A[0] >= -1e-12:                 # g >= 1: outside the domain, no solutions (counts as exit)
                ret = False
            else:
                o = C.shot(A[0], A[1], K, want=0)
                ret = is_return(o)
            if ret != prev_ret:
                trans.append(rho)
            if ret:
                last_ret = rho
            elif first_out is None:
                first_out = rho
            prev_ret = ret
            if first_out is not None and rho > 2.0*first_out + 0.5:
                break
            rho *= 1.06
        nstar = len(trans)
        if first_out is None:
            res.append(dict(theta=th, ok=False, why='no exit', ntrans=nstar))
            continue
        # 2. bisection in double between the last return before first_out and first_out
        a, b = first_out/1.06, first_out
        for _ in range(60):
            mid = 0.5*(a + b)
            if mid == a or mid == b:
                break
            Am = c + mid*e
            o = C.shot(*Am, K, want=0) if Am[0] < -1e-12 else np.zeros(16)
            if is_return(o):
                a = mid
            else:
                b = mid
            if b - a < 1e-13*b:
                break
        rho0 = a
        hi = c + rho0*e
        # 3. double-double refinement: boundary at hi + t e, t in [ta, tb]
        ta, tb = 0.0, (b - a)*1.0000001 + 1e-15
        o = side_dd(hi, (tb*e[0], tb*e[1]), K)
        if is_return(o):
            tb *= 4
        for _ in range(40):
            tm = 0.5*(ta + tb)
            if tm == ta or tm == tb:
                break
            o = side_dd(hi, (tm*e[0], tm*e[1]), K)
            if is_return(o):
                ta = tm
            else:
                tb = tm
            if tb - ta < 1e-20*rho0:
                break
        rho_s = rho0 + ta
        # 4. samples
        fr_lin = np.arange(1, NLIN)/NLIN
        us = np.arange(U0 + 1.0/PERDEC, UMAX + 1e-9, 1.0/PERDEC)
        dist = np.concatenate([(1 - fr_lin)*rho_s, rho_s*10.0**(-us)])   # distance from the boundary
        def sample(dd):
            if dd > 1e-6*rho_s:
                A = c + (rho_s - dd)*e
                return C.shot(A[0], A[1], K, want=2)
            t = ta - dd                                                   # offset from hi along e
            return C.shot(hi[0], hi[1], K, want=2, lo=(t*e[0], t*e[1]))
        out = [sample(dd) for dd in dist]
        dist = list(dist)
        isbase = [True]*len(dist)
        # adaptive refinement: no step of It larger than DI_MAX between consecutive samples
        for _ in range(REFINE):
            It = np.array([o[3] if o[1] == 2 else np.nan for o in out])
            jumps = np.where(~(np.abs(np.diff(It)) <= DI_MAX))[0]
            if len(jumps) == 0:
                break
            for k in sorted(jumps, reverse=True):
                d1, d2 = dist[k], dist[k + 1]
                dm = math.sqrt(d1*d2) if d2 < 0.02*rho_s else 0.5*(d1 + d2)
                dist.insert(k + 1, dm)
                out.insert(k + 1, sample(dm))
                isbase.insert(k + 1, False)
        dist = np.array(dist)
        out = np.array(out)
        res.append(dict(theta=th, ok=True, rho_s=rho_s, rho0=rho0, t_s=ta, ntrans=nstar,
                        last_ret=last_ret, first_out=first_out, dist=dist, out=out, isbase=np.array(isbase)))
    return res


def run_level(scratch, K, nrays, procs):
    t0 = time.time()
    c = C.centre(K)
    sector = os.environ.get('CX_THETA')          # optional sector 'th0,th1' (radians) for local refinement
    if sector:
        t0_, t1_ = (float(x) for x in sector.split(','))
        thetas = np.linspace(t0_, t1_, nrays)
    else:
        thetas = np.linspace(0, 2*math.pi, nrays, endpoint=False)
    chunks = [(K, c, thetas[i::procs*4]) for i in range(procs*4)]
    with Pool(procs) as pool:
        parts = pool.map(ray_job, chunks)
    rays = sorted([r for p in parts for r in p], key=lambda r: r['theta'])
    ok = np.array([r['ok'] for r in rays])
    th = np.array([r['theta'] for r in rays])
    ns = max(len(r['dist']) for r in rays if r['ok'])
    dist = np.full((nrays, ns), np.nan)
    out = np.full((nrays, ns, 16), np.nan)
    rho_s = np.full(nrays, np.nan)
    base = np.zeros((nrays, ns), dtype=bool)
    ntrans = np.array([r['ntrans'] for r in rays])
    for i, r in enumerate(rays):
        if r['ok']:
            dist[i, :len(r['dist'])] = r['dist']
            out[i, :len(r['dist'])] = r['out']
            base[i, :len(r['dist'])] = r['isbase']
            rho_s[i] = r['rho_s']
    path = pathlib.Path(scratch)/os.environ.get('CX_SUBDIR', 'census')
    path.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path/('K%.8g.npz' % K), K=K, c=c, theta=th, ok=ok, rho_s=rho_s, dist=dist, out=out, base=base,
                        ntrans=ntrans, nlin=NLIN, perdec=PERDEC, umax=UMAX)
    return time.time() - t0


def main():
    scratch = sys.argv[1]
    ks = [float(x) for x in sys.argv[2].split(',')]
    nrays = int(sys.argv[3]) if len(sys.argv) > 3 else 720
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    for K in ks:
        if (pathlib.Path(scratch)/os.environ.get('CX_SUBDIR', 'census')/('K%.8g.npz' % K)).exists():
            continue
        dt = run_level(scratch, K, nrays, procs)
        print('K=%.8g done in %.0f s' % (K, dt), flush=True)


if __name__ == '__main__':
    main()
