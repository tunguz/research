"""Hand-over map, check pass: dense rays from the centre c (lower homogeneous axis data) at one level K.

Re-samples the phase I along rays from the stable curve to c much more densely than ho_trace.py
(16 samples per decade near the curve, 500 linear samples inside), on
  (a) every 3rd point of the traced curve (both arcs, up to the double end A_dbl), and
  (b) 40 extra rays per arc aimed at points interpolated on the curve between the end of the
      extreme arc and A_dbl (where the order sets of the interior slope range accumulate).
For every integer level I = n + 1 (n = 1 ... deepest with eps_n >= 1e-9) it counts the crossings along
each ray. Floating point only. Output: SCRATCH/ho_dense_K<K>.npz and a one-line summary on stdout.

Run:  python3 ho_rays_dense.py SCRATCH K [processes]
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1])
import ho_trace as T          # noqa: E402  (uses SCRATCH/libexp1shoot.so)
import ho_analysis as H       # noqa: E402


def ray_job(args):
    K, hi, lo, X, Xc = args
    fr = T.Frame(K)
    L = float(np.linalg.norm(Xc - X))
    u = (Xc - X)/L
    dA = fr.dirA(u)
    dl = np.concatenate([10.0**np.arange(-11, math.log10(0.05*L), 1/16), np.linspace(0.05*L, 0.99*L, 500)])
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
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    jobs, tags = [], []
    for b in (1, -1):
        B = H.load_branch(K, b)
        Xc = B['Xc']
        ex = B['extreme']
        n = len(B['X'])
        for i in range(0, n, 3):
            jobs.append((K, tuple(B['Ahi'][i]), tuple(B['Alo'][i]), B['X'][i], Xc))
            tags.append((B['sign'], i, bool(ex[i]), 0.0))
        # extra rays between the end of the extreme arc and A_dbl: interpolate the curve linearly in A
        i0 = int(np.where(ex)[0][-1])
        for t in np.linspace(0, 1, 41)[1:]:
            s = i0 + t*(n - 1 - i0)
            j = min(int(s), n - 2)
            w = s - j
            Ahi = (1 - w)*B['Ahi'][j] + w*B['Ahi'][j + 1]
            Alo = (1 - w)*B['Alo'][j] + w*B['Alo'][j + 1]
            Xs = (1 - w)*B['X'][j] + w*B['X'][j + 1]
            jobs.append((K, tuple(Ahi), tuple(Alo), Xs, Xc))
            tags.append((B['sign'], s, False, 1.0))
    with Pool(procs) as pool:
        res = pool.map(ray_job, jobs, chunksize=2)
    g, o = H.gam_om(K)
    nmax = int(math.floor(-math.log(1e-9)*o/(math.pi*g))) - 1
    counts = np.zeros((len(jobs), nmax + 1), int)
    for r, (dl, I) in enumerate(res):
        for nn in range(1, nmax + 1):
            counts[r, nn] = H.crossings(I, dl, nn + 1)[0]
    np.savez_compressed(SCRATCH / ('ho_dense_K%.7g.npz' % K), counts=counts, tags=np.array(tags, dtype=object),
                        D=np.array([r[0] for r in res], dtype=object), I=np.array([r[1] for r in res], dtype=object))
    bad = {nn: int(np.sum(counts[:, nn] != 1)) for nn in range(1, nmax + 1)}
    nc = next((nn for nn in range(1, nmax + 1) if all(bad[k] == 0 for k in range(nn, nmax + 1))), None)
    print('K=%.7g rays=%d nmax=%d  n_c(dense radial)=%s  rays with != 1 crossing by order: %s'
          % (K, len(jobs), nmax, nc, {k: v for k, v in bad.items() if v}))


if __name__ == '__main__':
    main()
