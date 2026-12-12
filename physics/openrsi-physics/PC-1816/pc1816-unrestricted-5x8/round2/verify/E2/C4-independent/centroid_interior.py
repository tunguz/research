#!/usr/bin/env python3
"""Verifier C4: interior-point certificate for "W larger than {I/3}".
(The identity margin in centroid_margin.py only certifies membership, because I itself lies
in K_w; it does NOT certify interiority.  This script uses an interior reference instead.)
For each word, C_w = sum_{a in w} P_{a^perp} / tr(...) lies in the interior of K_w (K_w is
full-dimensional when w has >= 3 distinct rays spanning, checked by the margin itself).
   m_w(G) = max{ s : G - s C_w in K_w }.
m_w(G) > 0  <=>  G in int K_w.  min_w m_w(Gc) > 0 (well above residuals) at the centroid Gc
of my 16 converged support points shows Gc is an interior point of W (relative to tr = 1),
so W is 8-dimensional and certainly not {I/3}.  Decompositions re-checked in numpy.
Numerical.  Usage: centroid_interior.py MYRUN.jsonl OUT.jsonl"""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy import sparse
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib


def ref(cfg, rays):
    C = np.zeros((3, 3), complex)
    for r in rays:
        a = cfg.rays[r] / np.linalg.norm(cfg.rays[r])
        C += np.eye(3) - np.outer(a, a.conj())
    C /= np.trace(C).real
    return wlib.h2x(C)


def margin(cfg, rays, g):
    r = len(rays)
    n = 1 + 4 * r
    cw = ref(cfg, rays)
    A = np.zeros((9 + 4 * r, n)); b = np.zeros(9 + 4 * r)
    A[:9, 0] = cw
    for t, ray in enumerate(rays):
        A[:9, 1 + 4 * t:5 + 4 * t] = cfg.M[ray]
        A[9 + 4 * t:13 + 4 * t, 1 + 4 * t:5 + 4 * t] = -np.eye(4)
    b[:9] = g
    c = np.zeros(n); c[0] = -1.0
    cones = [clarabel.ZeroConeT(9)] + [clarabel.SecondOrderConeT(4)] * r
    sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, sparse.csc_matrix(A), b, cones, cfg.st).solve()
    x = np.array(sol.x); s = x[0]; u = x[1:].copy()
    for t in range(r):
        blk = u[4 * t:4 * t + 4]; nv = np.linalg.norm(blk[1:])
        if blk[0] < nv:
            blk[0] = nv
    res = g - s * cw - sum(cfg.M[ray] @ u[4 * t:4 * t + 4] for t, ray in enumerate(rays))
    return float(s), float(np.linalg.norm(res)), str(sol.status)


def main():
    src, out = sys.argv[1], sys.argv[2]
    rays = wlib.e57_rays(); bases = wlib.e57_bases(rays)
    done = set()
    if os.path.exists(out):
        done = set(tuple(json.loads(l)['idx']) for l in open(out))
    with open(out, 'a') as f:
        for line in open(src):
            d = json.loads(line)
            if tuple(d['idx']) in done:
                continue
            t0 = time.time()
            pts = [np.array(r['g']) for r in d['directions'] if r['converged']]
            gc = np.mean(pts, axis=0); gc = gc / (gc[0] + gc[1] + gc[2])
            cfg = wlib.Config(d['idx'], rays, bases)
            cache = {}; mins = (np.inf, None, None); maxres = 0.0
            for w in itertools.product(range(3), repeat=7):
                key = cfg.word_rays(w)
                if key not in cache:
                    cache[key] = margin(cfg, list(key), gc)
                s, res, st = cache[key]
                maxres = max(maxres, res)
                if s < mins[0]:
                    mins = (s, list(w), st)
            # also at I/3 (expected 0 for words with I/3 on the boundary of K_w)
            gI = wlib.h2x(np.eye(3) / 3)
            mI = min(margin(cfg, list(k), gI)[0] for k in cache)
            G = wlib.x2h(gc); ev = np.sort(np.linalg.eigvalsh(G))[::-1]; amp = np.sqrt(np.maximum(ev, 0))
            rec = {'idx': d['idx'], 'n_conv_points': len(pts), 'dist_centroid_from_I3': float(np.linalg.norm(G - np.eye(3) / 3)),
                   'min_interior_margin': mins[0], 'argmin_word': mins[1], 'status_at_min': mins[2], 'max_residual': maxres,
                   'min_interior_margin_at_I3': mI,
                   's1_lt_s2_plus_s3': bool(amp[0] < amp[1] + amp[2]), 's1_le_26_s3': bool(amp[0] <= 26 * amp[2]),
                   'time': time.time() - t0}
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(d['idx'], 'min_int_margin %.3g' % mins[0], 'at_I3 %.2g' % mI, 'res %.1g' % maxres,
                  'dist %.3g' % rec['dist_centroid_from_I3'], '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
