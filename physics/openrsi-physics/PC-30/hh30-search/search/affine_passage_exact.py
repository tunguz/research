"""Exact-residual SLP saddle fitter: uses exact 113-bit QMap evaluations for residuals and 2nd-order jets for Jacobians."""
import pickle, warnings
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from local_faces_lp import Faces
from qmap import coordinates, fl
from anglefit import hess
from hh import Map
from meshjoin import grid, breaks, overlaps


def delta(a, b):
    return np.array([[(1 - a) / 2, (1 + a) / 2, 0., 0., b, 0.], [0., 0., (1 - b) / 2, (1 + b) / 2, 0., a]])


def elements(x):
    center = np.stack(((x[:, 0] + x[:, 1]) / 2, (x[:, 2] + x[:, 3]) / 2), axis=1)
    V = np.empty((len(x), 2, 2))
    V[:, 0, 0] = 1 + (x[:, 1] - x[:, 0]) / 2
    V[:, 1, 1] = 1 + (x[:, 3] - x[:, 2]) / 2
    V[:, 0, 1] = x[:, 4]
    V[:, 1, 0] = x[:, 5]
    return center, V


class ExactJetFit:
    def __init__(self, g, pre, r, ex, j, outer_weight=0.25, n_pts=11):
        self.F = F = Faces(g, pre, r, ex, j)
        self.tar = {}
        self.D = Map(float(g['E']))
        self.pairs = []
        self.N = len(F.z)
        self.E = F.es
        self.ex = ex
        self.outer_weight = outer_weight
        self.n_pts = n_pts
        for i, k in self.E:
            for back in [0, 1]:
                a, b = (k, i) if back else (i, k)
                z, t = F.z[a], F.z[b]
                Vs = fl([z['u'], z['s']]).T
                Vt = np.linalg.inv(fl([t['u'], t['s']]).T)
                q, J = (F.inv if back else F.P)(z['c'], True)
                off = fl(coordinates(q - t['c'], t['u'], t['s']))
                M = fl([coordinates(J @ v, t['u'], t['s']) for v in (z['u'], z['s'])]).T
                H = hess(self.D.inverse if back else self.D, fl(z['c']))
                T = np.einsum('ci,ijk,ja,kb->cab', Vt, H, Vs, Vs)
                self.tar[a, b, back] = off, M, T
        self.V = fl([[z['u'], z['s']] for z in F.z]).transpose(0, 2, 1)
        for i, z in enumerate(F.z):
            for k in range(i):
                d = fl(z['c'] - F.z[k]['c'])
                U = self.V[[i, k]]
                dirs = U.transpose(0, 2, 1).reshape(4, 2)[:, ::-1] * [-1, 1]
                den = np.abs(dirs @ np.vstack(U.transpose(0, 2, 1)).T).sum(axis=1)
                if max(abs(dirs @ d) / den) < 1.45:
                    self.pairs.append((i, k, d))

    def _exact_ab(self, i, k, back, p, Ck, Wk):
        zi = self.F.z[i]
        zk = self.F.z[k]
        pt = zi['c'] + p[0] * zi['u'] + p[1] * zi['s']
        q_phys = (self.F.inv if back else self.F.P)(pt)
        q_orig = fl(coordinates(q_phys - zk['c'], zk['u'], zk['s']))
        return Wk @ (q_orig - Ck)

    def matrices(self, x, seg, div, exact=False):
        C, V = elements(x)
        W = np.linalg.inv(V)
        N = self.N
        eq = []
        bs = []
        w = []
        ex = self.ex
        junc = self.F.junc

        def val(i, k, back, a, b):
            off, M, H = self.tar[i, k, back]
            p = C[i] + V[i] @ [a, b]
            M1 = M + np.einsum('cab,b->ca', H, p)
            if exact:
                ab = self._exact_ab(i, k, back, p, C[k], W[k])
            else:
                q = off + (M + M1) @ p * 0.5
                ab = W[k] @ (q - C[k])
            return ab, W[k] @ M1 @ delta(a, b), -W[k] @ delta(*ab)

        def add(i, k, back, a, b, ax, sg, bound, weight):
            ab, A, B = val(i, k, back, a, b)
            row = np.zeros((N, 6))
            row[i] = -sg * A[ax]
            row[k] = -sg * B[ax]
            eq.append(row.ravel())
            bs.append(sg * ab[ax] - 1 - bound)
            w.append(weight)

        def entry_line(i, k, b, bound, weight):
            left = val(i, k, 0, -1., b)[0][0]
            right = val(i, k, 0, 1., b)[0][0]
            cuts = []
            for side in [-1., 1.]:
                target = side * (1. + 1e-9)
                if min(left, right) <= target <= max(left, right):
                    t = 2 * (target - left) / (right - left) - 1
                    for _ in range(3):
                        ab, A, B = val(i, k, 0, t, b)
                        u = C[i] + V[i] @ [t, b]
                        off, M, H = self.tar[i, k, 0]
                        slope = W[k] @ (M + np.einsum('cab,b->ca', H, u)) @ V[i, :, 0]
                        t += (target - ab[0]) / slope[0]
                    cuts.append((t, True))
                else:
                    end = np.clip(2 * (target - left) / (right - left) - 1, -1, 1)
                    cuts.append((end, False))
            if cuts[0][0] == cuts[1][0]:
                return
            t0, t1 = cuts[0][0], cuts[1][0]
            alphas = np.linspace(0.0, 1.0, self.n_pts)[1:-1]
            pts = [cuts[0], cuts[1]] + [((1 - alpha) * t0 + alpha * t1, False) for alpha in alphas]
            for t, moving in pts:
                ab, A, B = val(i, k, 0, t, b)
                u = C[i] + V[i] @ [t, b]
                off, M, H = self.tar[i, k, 0]
                slope = W[k] @ (M + np.einsum('cab,b->ca', H, u)) @ V[i, :, 0]
                d = slope[1] / slope[0] if moving else 0.
                for sign in [1., -1.]:
                    row = np.zeros((N, 6))
                    row[i] = sign * (A[1] - d * A[0])
                    row[k] = sign * (B[1] - d * B[0])
                    eq.append(row.ravel())
                    bs.append(1. - sign * ab[1] - bound)
                    w.append(weight)

        p_grid = np.linspace(-1.0, 1.0, 33)
        for i, k in self.E:
            outer = i < ex or k > junc + 1
            ow = self.outer_weight
            ob = 2e-10 if exact else 2e-13
            for b in (-1., 1., 0.):
                entry_line(i, k, b, ob if outer else 2e-9, ow if outer else 1.)
            for sg in (-1., 1.):
                ab, A, B = val(k, i, 1, 0., sg)
                ax = int(np.argmax(abs(ab)))
                ss = np.sign(ab[ax])
                add(k, i, 1, 0., sg, ax, ss, 0., 0.05 if outer else 0.2)
            ori = np.sign(np.linalg.solve(V[k], self.tar[i, k, 0][1] @ V[i])[0, 0])
            for sg in [-1., 1.]:
                for p in p_grid:
                    add(i, k, 0, sg, p, 0, ori * sg, ob if outer else 2e-9, ow if outer else 1.)
                if outer:
                    ab, A, B = val(i, k, 0, sg, sg)
                    if max(abs(ab - sg)) < 0.002:
                        row = np.zeros((N, 6))
                        row[i] = sg * A[1]
                        row[k] = sg * B[1]
                        eq.append(row.ravel())
                        bs.append(1 - sg * ab[1] - ob)
                        w.append(0.1)
        if div is not None:
            for side, b in enumerate([-1., 1.]):
                t = -b * (1 - 2 * div[side] / (seg * 1024))
                i = junc
                k = i + 1
                ab, A, B = val(i, k, 0, t, b)
                for ax, direction in [(0, 1), (1, -1)]:
                    s = np.sign(ab[ax])
                    row = np.zeros((N, 6))
                    row[i] = -s * direction * A[ax]
                    row[k] = -s * direction * B[ax]
                    eq.append(row.ravel())
                    bs.append(direction * (s * ab[ax] - 1) - 1e-9)
                    w.append(1.5)
        for i, k, d in self.pairs:
            U = self.V[[i, k]] @ V[[i, k]]
            dirs = U.transpose(0, 2, 1).reshape(4, 2)[:, ::-1] * [-1, 1]
            den = np.abs(dirs @ np.vstack(U.transpose(0, 2, 1)).T).sum(axis=1)
            dd = d + self.V[i] @ C[i] - self.V[k] @ C[k]
            ratio = (dirs @ dd) / den
            n = np.argmax(abs(ratio))
            axis = dirs[n] * np.sign(ratio[n]) / den[n]
            row = np.zeros((N, 6))
            for z, s in [(i, 1), (k, -1)]:
                dd2 = s * axis @ self.V[z]
                corner = -np.sign(dd2 @ V[z])
                row[z] = -dd2 @ delta(*corner)
            eq.append(row.ravel())
            bs.append(abs(ratio[n]) - 1 - 4e-8)
            w.append(0.2)
        return np.column_stack([eq, w]), np.array(bs)

    def solve(self, seg, div, jet_iters=5, exact_iters=5):
        x = np.zeros((self.N, 6))
        n = x.size
        opt = dict(threads=1, dual_feasibility_tolerance=1e-10, primal_feasibility_tolerance=1e-10)
        gain = -np.inf
        # Phase 1: fast 2nd-order jet iterations
        for _ in range(jet_iters):
            A, b = self.matrices(x, seg, div, exact=False)
            bounds = []
            for i, s in enumerate(x):
                limit = np.array([.028] * 4 + [.012] * 2)
                for k, y in enumerate(s):
                    bounds.append((max(-0.006, -limit[k] - y), min(0.006, limit[k] - y)) if i not in [0, self.N - 1] else (0, 0))
            sol = linprog(np.r_[np.zeros(n), -1.], A_ub=A, b_ub=b, bounds=bounds + [(-.01, 3e-5)], method='highs', options=opt)
            if not sol.success:
                return None
            gain = sol.x[-1]
            M = np.block([[A[:, :-1], np.zeros((len(A), n))], [np.eye(n), -np.eye(n)], [-np.eye(n), -np.eye(n)]])
            rhs = np.r_[b - A[:, -1] * (gain - max(2e-10, abs(gain) * 0.004)), np.zeros(2 * n)]
            s2 = linprog(np.r_[np.zeros(n), np.ones(n)], A_ub=M, b_ub=rhs, bounds=bounds + [(0, .03)] * n, method='highs', options=opt)
            xx = (s2.x[:n] if s2.success else sol.x[:n]).reshape(x.shape)
            x += xx
            if np.max(abs(xx)) < 1.5e-9:
                break
        if gain < -8e-9:
            return None
        # Phase 2: exact QMap residual SLP iterations to eliminate all cubic jet errors
        for _ in range(exact_iters):
            A, b = self.matrices(x, seg, div, exact=True)
            bounds = []
            for i, s in enumerate(x):
                limit = np.array([.028] * 4 + [.012] * 2)
                for k, y in enumerate(s):
                    bounds.append((max(-0.002, -limit[k] - y), min(0.002, limit[k] - y)) if i not in [0, self.N - 1] else (0, 0))
            sol = linprog(np.r_[np.zeros(n), -1.], A_ub=A, b_ub=b, bounds=bounds + [(-.01, 3e-5)], method='highs', options=opt)
            if not sol.success:
                return None
            gain = sol.x[-1]
            M = np.block([[A[:, :-1], np.zeros((len(A), n))], [np.eye(n), -np.eye(n)], [-np.eye(n), -np.eye(n)]])
            rhs = np.r_[b - A[:, -1] * (gain - max(1e-10, abs(gain) * 0.004)), np.zeros(2 * n)]
            s2 = linprog(np.r_[np.zeros(n), np.ones(n)], A_ub=M, b_ub=rhs, bounds=bounds + [(0, .03)] * n, method='highs', options=opt)
            xx = (s2.x[:n] if s2.success else sol.x[:n]).reshape(x.shape)
            x += xx
            if np.max(abs(xx)) < 1e-10:
                break
        # Final exact verification of minimum signed slack at converged x
        A_fin, b_fin = self.matrices(x, seg, div, exact=True)
        exact_min = float(np.min(b_fin / np.maximum(A_fin[:, -1], 1e-9)))
        center, V = elements(x)
        zz = []
        for i, z in enumerate(self.F.z):
            T = np.array([z['u'], z['s']]).T
            c = z['c'] + T @ center[i]
            u, s = (T @ V[i]).T
            zz.append(dict(c=c, u=u, s=s))
        return exact_min, zz


def fitarm(g, pre, j, seeds, extra, accept=1e-10, outer_weight=0.35):
    for r in seeds:
        jf = ExactJetFit(g, pre, r, extra, j, outer_weight=outer_weight)
        best = -np.inf
        for seg, div in ([(240, (1, 1)), (192, (1, 1)), (175, (2, 2)), (136, (1, 1))] if j == 0 else [(16, None)]):
            res = jf.solve(seg, div)
            if res is None:
                continue
            v, z = res
            best = max(best, v)
            if v < accept or overlaps(z):
                continue
            pt, ar = jf.F.export(z, seg)
            loc = ar['zs']
            aa = breaks(jf.F.P, loc[-2], loc[-1], 'B') + breaks(jf.F.P, loc[-2], loc[-1], 'T')
            gp, se = grid(aa)
            if gp <= 0:
                continue
            ar['segments'] = se
            print('fitted EXACT saddle', j, 'exact_min', v, 'grid', se, 'cuts', r['ia'], r['ib'], flush=True)
            return pt, ar
        print('saddle', j, 'cuts', r['ia'], r['ib'], 'best exact margin', best, flush=True)
    return None
