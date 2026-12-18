"""Search for a Lagrangian kernel L1 over which a whole order surface projects without singular point.
FLOATING POINT.

Points: all levels K of one order n in DATA_DIR (ms_surface.py output). At each crossing of the half with
kappa > 1 the tangent plane T = span(e1, e2) of the surface in R^4 = (t, kappa, V, u_R) is built from the local
central differences (e1 tangent to the fixed-K circle, e2 with dt = 1); the u_R-components are taken from the
first variation (du_R = (V dt - du_L)/kappa, du_L exact), the kappa and V components from the differences.
The half with kappa < 1 is the image of the first under the reversal Psi. Frames are oriented by (theta, t).

omega = dt^dV + dkappa^du_R. Four symplectic splittings (q; p):
  A (t, kappa; V, u_R)   B (t, u_R; V, -kappa)   C (V, kappa; -t, u_R)   D (V, u_R; -t, -kappa).
In each, the kernels L1 = {p = S q}, S symmetric 2x2, are Lagrangian, and every Lagrangian plane is such a graph
in at least one splitting. The projection along L1 is regular at x iff the 2x2 matrix
[p(e1) - S q(e1), p(e2) - S q(e2)] is invertible; its determinant D_x must keep one sign on the whole sample.
S = 0 is the kernel {p = 0}: in A <d/dt, d/dkappa>, the chart (V, u_R); in B <d/dt, d/du_R>, the chart (kappa, V)
of idea D; in C <d/dV, d/dkappa>, the chart (t, u_R); in D <d/dV, d/du_R>, the chart (t, kappa).
Margin at x: |D_x| / (|a| + |b|) where D_x = a - b are the two products of the 2x2 determinant (1: no
cancellation, 0: singular).

Run:  python ms_chart.py DATA_DIR n [n ...]
"""
import math
import pathlib
import sys

import numpy as np
np.seterr(all='ignore')
from scipy.optimize import minimize

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_frames import frames, psi  # noqa: E402

# coordinate order of the frames: (t, kappa, V, u_R) = indices 0..3
SPLIT = {'A': ((0, 1), (2, 3), None), 'B': ((0, 3), (2, 1), None),
         'C': ((2, 1), (0, 3), None), 'D': ((2, 3), (0, 1), None)}
NAMES = {'A': '(V, u_R)', 'B': '(kappa, V) [idea D]', 'C': '(t, u_R)', 'D': '(t, kappa)'}


def surface_points(files):
    P = []      # rows: K, half (0 kappa>1, 1 image), position along the circle, e1 (4), e2 (4), kappa, V, log kappa
    for f in files:
        z = dict(np.load(f))
        K = float(z['K']); c = z['c']; out = z['out']; th = z['th']
        with np.errstate(all='ignore'):
            Fs, E1, E2, G = frames(z)
        kap, V = Fs[:, 1], Fs[:, 2]
        E1[:, 3] = -E1[:, 4]/kap
        E2[:, 3] = (V*E2[:, 0] - E2[:, 4])/kap
        lk = np.log(kap)
        main = lk > 0
        N = len(lk)
        m = main.astype(int)
        starts = np.where((m == 1) & (np.roll(m, 1) == 0))[0]
        if main.all():
            thp_all = np.arctan2(np.log(out[:, 7]) - c[1], np.log(out[:, 6]) - c[0]) % (2*math.pi)
            starts = np.array([int(np.searchsorted(th, float(np.median(thp_all)))) % N])
        if len(starts) != 1:
            continue
        order = np.roll(np.arange(N), -starts[0]); order = order[main[order]]
        thp = np.arctan2(np.log(out[order, 7]) - c[1], np.log(out[order, 6]) - c[0])
        dtp = np.diff(np.unwrap(thp))
        sigma = 1 if (dtp > 0).sum() > (dtp < 0).sum() else -1
        M = len(order)
        for k, j in enumerate(order):
            if not (np.all(np.isfinite(E1[j, :4])) and np.all(np.isfinite(E2[j, :4]))):
                continue
            P.append([K, 0, k] + list(E1[j, :4]) + list(E2[j, :4]) + [kap[j], V[j], lk[j]])
            Fi, e1i = psi(Fs[j], E1[j]); _, e2i = psi(Fs[j], E2[j])
            P.append([K, 1, k if sigma == 1 else M - 1 - k] + list(sigma*e1i[:4]) + list(e2i[:4])
                     + [Fi[1], Fi[2], -lk[j]])
    return np.array(P)


def Dmat(P, split, S):
    (q1, q2), (p1, p2), _ = SPLIT[split]
    e1, e2 = P[:, 3:7], P[:, 7:11]
    def r(e):
        # signs: C and D use p1 = -t; B and D use p2 = -kappa
        Q1 = e[:, q1]; Q2 = e[:, q2]
        P1 = (-1 if split in 'CD' else 1)*e[:, p1]
        P2 = (-1 if split in 'BD' else 1)*e[:, p2]
        return P1 - S[0]*Q1 - S[1]*Q2, P2 - S[1]*Q1 - S[2]*Q2
    a1, a2 = r(e1); b1, b2 = r(e2)
    x, y = a1*b2, b1*a2
    return x - y, np.abs(x) + np.abs(y)


def score(D, W):
    pos, neg = int((D > 0).sum()), int((D < 0).sum())
    m = D/np.where(W > 0, W, 1)
    J = float(max(m.min(), (-m).min()))
    return min(pos, neg), J


def folds(P, D):
    """sign changes of D along each fixed-K circle (both halves in circle order)"""
    res = []
    for K in np.unique(P[:, 0]):
        sel = np.where(P[:, 0] == K)[0]
        Q = P[sel]
        o = np.lexsort((Q[:, 2], Q[:, 1]))
        s = np.sign(D[sel][o])
        ch = np.where(s != np.roll(s, 1))[0]
        res.append((K, len(ch), [round(float(Q[o][k, 13]), 2) for k in ch]))
    return res


def grid_search(P, grid, splits='ABCD'):
    """all kernels S = (s11, s12, s22) on grid^3 in each splitting; vectorized over s22.
    Returns a list of (minority count, -signed margin, splitting, S)."""
    e1, e2 = P[:, 3:7], P[:, 7:11]
    res = []
    s22 = grid[None, :]
    for sp in splits:
        (q1, q2), (p1, p2), _ = SPLIT[sp]
        sg1 = -1.0 if sp in 'CD' else 1.0
        sg2 = -1.0 if sp in 'BD' else 1.0
        Q1a, Q2a, P1a, P2a = e1[:, q1][:, None], e1[:, q2][:, None], sg1*e1[:, p1][:, None], sg2*e1[:, p2][:, None]
        Q1b, Q2b, P1b, P2b = e2[:, q1][:, None], e2[:, q2][:, None], sg1*e2[:, p1][:, None], sg2*e2[:, p2][:, None]
        for s11 in grid:
            for s12 in grid:
                a1 = P1a - s11*Q1a - s12*Q2a
                b1 = P1b - s11*Q1b - s12*Q2b
                a2 = P2a - s12*Q1a - s22*Q2a
                b2 = P2b - s12*Q1b - s22*Q2b
                x, y = a1*b2, b1*a2
                D = x - y
                W = np.abs(x) + np.abs(y)
                pos = (D > 0).sum(axis=0); neg = (D < 0).sum(axis=0)
                m = D/np.where(W > 0, W, 1)
                J = np.maximum(m.min(axis=0), (-m).min(axis=0))
                mino = np.minimum(pos, neg)
                for k in range(len(grid)):
                    res.append((int(mino[k]), -float(J[k]), sp, (float(s11), float(s12), float(grid[k]))))
    return res


def main():
    d = pathlib.Path(sys.argv[1])
    grid = np.concatenate([[0.0], 10.0**np.arange(-8, 8.5, 1.0), -10.0**np.arange(-8, 8.5, 1.0)])
    for n in [int(x) for x in sys.argv[2:]]:
        files = sorted(d.glob('ms_K*_n%d.npz' % n), key=lambda p: float(p.stem.split('_')[1][1:]))
        P = surface_points(files)
        if len(P) == 0:
            continue
        Ks = np.unique(P[:, 0])
        print('order %d: %d points on %d levels, K from %g to %g' % (n, len(P), len(Ks), Ks.min(), Ks.max()))
        for sp in 'ABCD':
            D, W = Dmat(P, sp, (0.0, 0.0, 0.0))
            mino, J = score(D, W)
            fl = folds(P, D)
            nfold = [f[1] for f in fl]
            print('  chart %-22s minority sign %6d of %d; sign changes per circle: min %d, max %d, median %d'
                  % (NAMES[sp], mino, len(P), min(nfold), max(nfold), int(np.median(nfold))))
        cand = grid_search(P, grid)
        cand.sort(key=lambda c: (c[0], c[1]))
        mino, negJ, sp, S = cand[0]
        print('  best of %d grid kernels: splitting %s, S = (%.0e, %.0e, %.0e): minority sign %d of %d (%.1f%%), '
              'signed margin %.2e' % (len(cand), sp, S[0], S[1], S[2], mino, len(P), 100.0*mino/len(P), -negJ))
        best = None
        # local refinement (Nelder-Mead on asinh S, |S| <= sinh 25) of the 40 best grid kernels
        for c in cand[:40]:
            spc = c[2]
            def f(a):
                D, W = Dmat(P, spc, np.sinh(np.clip(a, -25, 25)))
                m = D/np.where(W > 0, W, 1)
                return min(float(np.sum(np.maximum(m, 0)**2)), float(np.sum(np.maximum(-m, 0)**2)))
            r = minimize(f, np.arcsinh(np.array(c[3])), method='Nelder-Mead',
                         options=dict(xatol=1e-5, fatol=1e-14, maxiter=1500))
            Sx = np.sinh(np.clip(r.x, -25, 25))
            D, W = Dmat(P, spc, Sx)
            mi, J = score(D, W)
            if best is None or (mi, -J) < (best[0], -best[1]):
                best = (mi, J, spc, Sx)
        mi, J, spc, S = best
        D, W = Dmat(P, spc, S)
        nf = [f[1] for f in folds(P, D)]
        print('  refined: splitting %s, S = (%.3e, %.3e, %.3e): minority sign %d of %d (%.1f%%), signed margin %.2e, '
              'sign changes per circle: min %d, max %d' % (spc, S[0], S[1], S[2], mi, len(P), 100.0*mi/len(P), J,
                                                           min(nf), max(nf)))
        # single circles
        per = []
        for K in Ks:
            Q = P[P[:, 0] == K]
            cc = grid_search(Q, grid)
            m0 = min(c[0] for c in cc)
            Jb = max(-c[1] for c in cc if c[0] == m0)
            per.append((K, m0, len(Q), Jb))
        good = [x for x in per if x[1] == 0]
        print('  single circles: %d of %d levels admit a grid kernel transverse on the whole circle%s'
              % (len(good), len(per), (' (K = %s; best signed margins %s)' % (', '.join('%g' % x[0] for x in good),
                                       ', '.join('%.1e' % x[3] for x in good))) if good else ''))
        print('  single circles, least minority count per level: %s' % ', '.join('%g:%d/%d' % (x[0], x[1], x[2])
                                                                                for x in per), flush=True)


if __name__ == '__main__':
    main()
