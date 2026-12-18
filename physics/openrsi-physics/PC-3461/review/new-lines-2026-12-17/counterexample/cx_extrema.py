"""Refine and follow in K the local extrema of the smooth phase It(., K). Floating point.

A compact detached family is born and dies at local extrema of It(., K) whose value is an integer
(fold points of K on the order-n surface {It = n + 1}). Any local maximum or minimum of It other than
the global minimum is therefore a candidate site; it becomes a detached circle of order n at the first
level K where its value passes n + 1, provided the circle so created misses the affine curve d0 = 0.

Usage:
  python cx_extrema.py refine K theta frac type [SCRATCH]   # from a census node (ray angle, rho/rho_s)
  python cx_extrema.py follow K lg lp type Kmin Kmax nsteps   # follow an extremum at (lg, lp) in K
  python cx_extrema.py all K SCRATCH [subdir]                   # refine every discrete extremum of a census level
  python cx_extrema.py box K theta frac halfwidth N SCRATCH     # fine Cartesian grid of It around a census node
type is 'max' or 'min'. Needs CX_LIB.
"""
import math
import pathlib
import sys

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402


def It(A, K):
    o = C.shot(A[0], A[1], K, want=2)
    if o[1] != 2:
        return np.nan, o
    return o[3], o


def refine(A0, K, kind, scale=1e-3):
    sgn = -1.0 if kind == 'max' else 1.0

    def f(A):
        v, _ = It(A, K)
        return 1e6 if np.isnan(v) else sgn*v
    simplex = np.array([A0, A0 + [scale, 0], A0 + [0, scale]])
    r = minimize(f, A0, method='Nelder-Mead',
                 options=dict(initial_simplex=simplex, xatol=1e-9, fatol=1e-12, maxiter=600))
    A = r.x
    v, o = It(A, K)
    # Hessian by central differences
    h = max(1e-3*scale, 1e-9)
    H = np.zeros((2, 2))
    for i in range(2):
        for j in range(2):
            e_i = np.eye(2)[i]*h
            e_j = np.eye(2)[j]*h
            H[i, j] = (It(A + e_i + e_j, K)[0] - It(A + e_i - e_j, K)[0] - It(A - e_i + e_j, K)[0]
                       + It(A - e_i - e_j, K)[0])/(4*h*h)
    g = np.array([(It(A + np.eye(2)[i]*h, K)[0] - It(A - np.eye(2)[i]*h, K)[0])/(2*h) for i in range(2)])
    return dict(A=A, It=v, d0=o[4], logk=o[5], grad=g, hess_eig=np.linalg.eigvalsh(H), nfev=r.nfev,
                moved=float(np.linalg.norm(A - A0)))


def from_census(K, theta, frac, scratch):
    z = np.load(pathlib.Path(scratch)/'census'/('K%.8g.npz' % K))
    i = int(np.argmin(np.abs(z['theta'] - theta)))
    rho = frac*z['rho_s'][i]
    return z['c'] + rho*np.array([math.cos(z['theta'][i]), math.sin(z['theta'][i])])


def fmt(K, r):
    return ('K=%.8g A=(%.9f, %.9f) It=%.6f nearest-integer margin=%.4f d0=%+.3e log(kR/kL)=%+.3f |grad|=%.1e '
            'Hessian eig=(%.3g, %.3g) moved=%.2e' % (K, r['A'][0], r['A'][1], r['It'],
                                                     abs(r['It'] - round(r['It'])), r['d0'], r['logk'],
                                                     np.linalg.norm(r['grad']), r['hess_eig'][0], r['hess_eig'][1],
                                                     r['moved']))


def main():
    mode = sys.argv[1]
    if mode == 'refine':
        K, th, fr, kind = float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
        A0 = from_census(K, th, fr, sys.argv[6])
        r = refine(A0, K, kind)
        print(kind, fmt(K, r), flush=True)
    elif mode == 'all':
        # refine every discrete local extremum with It >= 1 found by cx_analyze on one census file
        import cx_analyze
        K, scratch = float(sys.argv[2]), sys.argv[3]
        sub = sys.argv[4] if len(sys.argv) > 4 else 'census'
        path = pathlib.Path(scratch)/sub/('K%.8g.npz' % K)
        rep = cx_analyze.analyze(str(path))
        z = np.load(path)
        for kind, th, fr, v in rep['crit']:
            if kind == 'saddle':
                continue
            i = int(np.argmin(np.abs(z['theta'] - th)))
            rho_s = z['rho_s'][i]
            A0 = z['c'] + fr*rho_s*np.array([math.cos(th), math.sin(th)])
            dist = (1 - fr)*rho_s
            r = refine(A0, K, kind, scale=max(0.2*dist, 1e-9))
            print('%s grid It=%.4f at theta=%.4f frac=%.6f -> %s' % (kind, v, th, fr, fmt(K, r)), flush=True)
    elif mode == 'box':
        # fine grid around a census node: is the discrete extremum an interior extremum of It?
        K, th, fr, w, N = float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
        A0 = from_census(K, th, fr, sys.argv[7])
        xs = np.linspace(-w, w, N)
        V = np.full((N, N), np.nan)
        for a, dx in enumerate(xs):
            o = C.batch(np.full(N, A0[0] + dx), A0[1] + xs, K, want=2)
            V[a] = np.where(o[:, 1] == 2, o[:, 3], np.nan)
        ia, ib = np.unravel_index(np.nanargmax(V), V.shape)
        ja, jb = np.unravel_index(np.nanargmin(V), V.shape)
        inner = lambda i, j: 0 < i < N - 1 and 0 < j < N - 1
        # interior discrete strict local maxima / minima
        loc = []
        for i in range(1, N - 1):
            for j in range(1, N - 1):
                nb = V[i - 1:i + 2, j - 1:j + 2].ravel()
                if np.any(np.isnan(nb)):
                    continue
                c = V[i, j]
                if c == nb.max() and np.sum(nb == c) == 1:
                    loc.append(('max', c))
                if c == nb.min() and np.sum(nb == c) == 1:
                    loc.append(('min', c))
        print('box K=%.8g centre=(%.6f, %.6f) half-width %.2e N=%d: It range [%.4f, %.4f]; max at %s, min at %s; '
              'interior discrete extrema: %s; nan %d' % (K, A0[0], A0[1], w, N, np.nanmin(V), np.nanmax(V),
                                                       'interior' if inner(ia, ib) else 'edge',
                                                       'interior' if inner(ja, jb) else 'edge', loc[:8],
                                                       int(np.isnan(V).sum())), flush=True)
        np.save(pathlib.Path(sys.argv[7])/('box_K%.8g_%.4f_%.6f.npy' % (K, th, fr)), V)
    elif mode == 'follow':
        K0, lg, lp, kind = float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
        Kmin, Kmax, ns = float(sys.argv[6]), float(sys.argv[7]), int(sys.argv[8])
        for direction, Kend in ((+1, Kmax), (-1, Kmin)):
            A = np.array([lg, lp])
            for K in np.geomspace(K0, Kend, ns):
                r = refine(A, K, kind)
                print(kind, fmt(K, r), flush=True)
                if r['moved'] > 0.3 or np.isnan(r['It']):
                    print('  lost (moved %.3f)' % r['moved'], flush=True)
                    break
                A = r['A']


if __name__ == '__main__':
    main()
