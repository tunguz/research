"""Exact QMap dense-sampling sequential LP optimizer for a saddle passage."""
import argparse
import json
import pickle
import warnings
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

from audit import read_cert
from boxes import number
from diagonal_data import Inverse
from meshjoin import breaks, grid, overlaps
from qmap import QMap, coordinates, fl


def delta_mat(a, b):
    return np.array([[(1 - a) / 2, (1 + a) / 2, 0.0, 0.0, b, 0.0],
                     [0.0, 0.0, (1 - b) / 2, (1 + b) / 2, 0.0, a]])


def apply_params(zs_base, x):
    """Apply 6 affine parameters per box to produce updated mpmath h-sets."""
    out = []
    for z, p in zip(zs_base, x):
        cx = (p[0] + p[1]) * 0.5
        cy = (p[2] + p[3]) * 0.5
        v00 = 1.0 + (p[1] - p[0]) * 0.5
        v11 = 1.0 + (p[3] - p[2]) * 0.5
        v01 = p[4]
        v10 = p[5]
        c = z['c'] + cx * z['u'] + cy * z['s']
        u = v00 * z['u'] + v10 * z['s']
        s = v01 * z['u'] + v11 * z['s']
        out.append({'c': c, 'u': u, 's': s})
    return out


class ExactSaddleFit:
    def __init__(self, E_str, all_zs, all_edges, moving_ids, junc_edge=None):
        self.E_str = E_str
        self.P = QMap(E_str)
        self.inv = Inverse(self.P)
        self.moving_set = set(moving_ids)
        # Active edges touching any moving box
        self.active_edges = [(i, j) for (i, j) in all_edges if i in self.moving_set or j in self.moving_set]
        # Involved boxes: moving + fixed boundary endpoints of active edges
        involved = sorted(self.moving_set | {i for e in self.active_edges for i in e})
        self.idx_map = {orig: loc for loc, orig in enumerate(involved)}
        self.involved = involved
        self.N = len(involved)
        self.moving_loc = {self.idx_map[i] for i in moving_ids}
        self.local_edges = [(self.idx_map[i], self.idx_map[j]) for i, j in self.active_edges]
        self.junc_edge = (self.idx_map[junc_edge[0]], self.idx_map[junc_edge[1]]) if junc_edge else None
        self.zs_base = [all_zs[i] for i in involved]
        self.all_zs = all_zs
        # Identify close pairs (including fixed external neighbors for disjointness)
        self.ext_fixed = []
        self.close_internal = []
        self.close_external = []
        self._find_close_pairs(all_zs)
        # Determine exit orientations from initial geometry
        self.exit_ori = {}
        for i, k in self.local_edges:
            zi, zk = self.zs_base[i], self.zs_base[k]
            pL = self.P(zi['c'] + zi['u'])
            pR = self.P(zi['c'] - zi['u'])
            aL = float(coordinates(pL - zk['c'], zk['u'], zk['s'])[0])
            aR = float(coordinates(pR - zk['c'], zk['u'], zk['s'])[0])
            self.exit_ori[(i, k)] = 1.0 if aL > aR else -1.0

    def _find_close_pairs(self, all_zs):
        Vs = [fl([z['u'], z['s']]).T for z in all_zs]
        cs = [fl(z['c']) for z in all_zs]
        for loc_i, orig_i in enumerate(self.involved):
            if loc_i not in self.moving_loc:
                continue
            for orig_k in range(len(all_zs)):
                if orig_k == orig_i:
                    continue
                if orig_k in self.idx_map and self.idx_map[orig_k] < loc_i and self.idx_map[orig_k] in self.moving_loc:
                    continue
                d = cs[orig_i] - cs[orig_k]
                U = np.stack([Vs[orig_i], Vs[orig_k]], axis=0)
                dirs = U.transpose(0, 2, 1).reshape(4, 2)[:, ::-1] * np.array([-1.0, 1.0])
                den = np.abs(dirs @ np.vstack(U.transpose(0, 2, 1)).T).sum(axis=1)
                if np.max(np.abs(dirs @ d) / den) < 2.0:
                    if orig_k in self.idx_map:
                        self.close_internal.append((loc_i, self.idx_map[orig_k]))
                    else:
                        self.close_external.append((loc_i, orig_k))

    def _eval_and_lin(self, zs, i, k, back, a, b):
        """Exact map evaluation and derivative wrt 6 affine params of box i and k (in current box coords)."""
        zi, zk = zs[i], zs[k]
        p = zi['c'] + a * zi['u'] + b * zi['s']
        q, J = (self.inv if back else self.P)(p, True)
        ab = fl(coordinates(q - zk['c'], zk['u'], zk['s']))
        M = fl([coordinates(J @ v, zk['u'], zk['s']) for v in (zi['u'], zi['s'])]).T
        Ai = M @ delta_mat(a, b)
        Bk = -delta_mat(ab[0], ab[1])
        return ab, Ai, Bk, M

    def build_lp(self, zs, seg=None, div=None, n_exit=17, n_entry=17):
        N = self.N
        eq = []
        bs = []
        ws = []
        ts_exit = np.linspace(-1.0, 1.0, n_exit)
        ts_entry = np.linspace(-1.0, 1.0, n_entry)

        def add_row(i, k, back, a, b, ax, sg, bound, weight):
            ab, Ai, Bk, _ = self._eval_and_lin(zs, i, k, back, a, b)
            row = np.zeros((N, 6))
            row[i] = -sg * Ai[ax]
            row[k] = -sg * Bk[ax]
            eq.append(row.ravel())
            bs.append(sg * ab[ax] - 1.0 - bound)
            ws.append(weight)
            return sg * ab[ax] - 1.0

        min_margins = {}
        for i, k in self.local_edges:
            ori = self.exit_ori[(i, k)]
            is_junc = (self.junc_edge == (i, k))
            # 1. Exit edges L (a=+1) and R (a=-1) at dense points
            m_exit = np.inf
            for side_a in (-1.0, 1.0):
                sg = ori * side_a
                for b in ts_exit:
                    m = add_row(i, k, False, side_a, b, 0, sg, 0.0, 1.0)
                    m_exit = min(m_exit, m)
            min_margins[(i, k, 'exit')] = m_exit

            # 2. Entry edges T (b=+1), B (b=-1) and middle line C (b=0)
            m_entry = np.inf
            for b in (-1.0, 0.0, 1.0):
                # Evaluate at dense points along a in [-1, 1]
                pts_ab = []
                for a in ts_entry:
                    ab, Ai, Bk, M = self._eval_and_lin(zs, i, k, False, a, b)
                    pts_ab.append((a, ab, Ai, Bk, M))
                # Find crossings where |ab[0]| = 1 + 1e-8 and constrain interior + crossings
                for idx in range(len(pts_ab)):
                    a, ab, Ai, Bk, M = pts_ab[idx]
                    if is_junc and b != 0.0:
                        # For the junction T/B edge, skip points strictly outside |a| > 1.000001
                        # (the grid break constraint below handles the exact corner crossing)
                        if abs(ab[0]) > 1.000001:
                            continue
                    elif abs(ab[0]) > 1.002:
                        continue
                    for sign in (-1.0, 1.0):
                        row = np.zeros((N, 6))
                        row[i] = sign * Ai[1]
                        row[k] = sign * Bk[1]
                        eq.append(row.ravel())
                        bs.append(1.0 - sign * ab[1])
                        ws.append(1.0)
                        m_entry = min(m_entry, 1.0 - sign * ab[1])
                # Also refine exact crossing points where ab[0] crosses +-1
                if not (is_junc and b != 0.0):
                    for target_a in (-1.0, 1.0):
                        for idx in range(len(pts_ab) - 1):
                            v0 = pts_ab[idx][1][0] - target_a
                            v1 = pts_ab[idx + 1][1][0] - target_a
                            if v0 * v1 <= 0 and v0 != v1:
                                a0, a1 = pts_ab[idx][0], pts_ab[idx + 1][0]
                                t = a0 - v0 * (a1 - a0) / (v1 - v0)
                                for _ in range(3):
                                    ab, Ai, Bk, M = self._eval_and_lin(zs, i, k, False, t, b)
                                    if abs(M[0, 0]) > 1e-12:
                                        t = float(np.clip(t + (target_a - ab[0]) / M[0, 0], -1.0, 1.0))
                                ab, Ai, Bk, M = self._eval_and_lin(zs, i, k, False, t, b)
                                d = M[1, 0] / M[0, 0] if abs(M[0, 0]) > 1e-12 else 0.0
                                for sign in (-1.0, 1.0):
                                    row = np.zeros((N, 6))
                                    row[i] = sign * (Ai[1] - d * Ai[0])
                                    row[k] = sign * (Bk[1] - d * Bk[0])
                                    eq.append(row.ravel())
                                    bs.append(1.0 - sign * ab[1])
                                    ws.append(1.0)
                                    m_entry = min(m_entry, 1.0 - sign * ab[1])
            min_margins[(i, k, 'entry')] = m_entry

            # 3. Inverse entry midpoints (0, +-1) of target k must lie outside source i
            m_inv = np.inf
            for sg_b in (-1.0, 1.0):
                ab, Ai, Bk, _ = self._eval_and_lin(zs, k, i, True, 0.0, sg_b)
                ax = int(np.argmax(np.abs(ab)))
                ss = float(np.sign(ab[ax]))
                row = np.zeros((N, 6))
                row[k] = -ss * Ai[ax]
                row[i] = -ss * Bk[ax]
                eq.append(row.ravel())
                bs.append(ss * ab[ax] - 1.0)
                ws.append(0.5)
                m_inv = min(m_inv, ss * ab[ax] - 1.0)
            min_margins[(i, k, 'inv')] = m_inv

            # 4. Special grid-vertex constraint on junction edge (e.g. 191->0)
            if is_junc and seg is not None and div is not None:
                for side_idx, b in enumerate((-1.0, 1.0)):
                    t = -b * (1.0 - 2.0 * div[side_idx] / (seg * 1024))
                    ab, Ai, Bk, _ = self._eval_and_lin(zs, i, k, False, t, b)
                    for ax, direction in ((0, 1.0), (1, -1.0)):
                        s = float(np.sign(ab[ax]))
                        row = np.zeros((N, 6))
                        row[i] = -s * direction * Ai[ax]
                        row[k] = -s * direction * Bk[ax]
                        eq.append(row.ravel())
                        bs.append(direction * (s * ab[ax] - 1.0))
                        ws.append(1.5)

        # 5. Pairwise disjointness for close pairs
        V_loc = [fl([z['u'], z['s']]).T for z in zs]
        c_loc = [fl(z['c']) for z in zs]
        for i, k in self.close_internal:
            U = np.stack([V_loc[i], V_loc[k]], axis=0)
            dirs = U.transpose(0, 2, 1).reshape(4, 2)[:, ::-1] * np.array([-1.0, 1.0])
            den = np.abs(dirs @ np.vstack(U.transpose(0, 2, 1)).T).sum(axis=1)
            dd = c_loc[i] - c_loc[k]
            ratio = (dirs @ dd) / den
            n = int(np.argmax(np.abs(ratio)))
            axis = dirs[n] * np.sign(ratio[n]) / den[n]
            row = np.zeros((N, 6))
            for idx_box, sgn in ((i, 1.0), (k, -1.0)):
                dd2 = sgn * axis @ V_loc[idx_box]
                corner = -np.sign(dd2)
                row[idx_box] = -dd2 @ delta_mat(corner[0], corner[1])
            eq.append(row.ravel())
            bs.append(abs(ratio[n]) - 1.0 - 1e-7)
            ws.append(0.2)
        for i, orig_k in self.close_external:
            zk = self.all_zs[orig_k]
            Vk = fl([zk['u'], zk['s']]).T
            ck = fl(zk['c'])
            U = np.stack([V_loc[i], Vk], axis=0)
            dirs = U.transpose(0, 2, 1).reshape(4, 2)[:, ::-1] * np.array([-1.0, 1.0])
            den = np.abs(dirs @ np.vstack(U.transpose(0, 2, 1)).T).sum(axis=1)
            dd = c_loc[i] - ck
            ratio = (dirs @ dd) / den
            n = int(np.argmax(np.abs(ratio)))
            axis = dirs[n] * np.sign(ratio[n]) / den[n]
            row = np.zeros((N, 6))
            dd2 = axis @ V_loc[i]
            corner = -np.sign(dd2)
            row[i] = -dd2 @ delta_mat(corner[0], corner[1])
            eq.append(row.ravel())
            bs.append(abs(ratio[n]) - 1.0 - 1e-7)
            ws.append(0.2)

        return np.column_stack([eq, ws]), np.array(bs), min_margins

    def solve(self, seg=None, div=None, iterations=8, step_lim=5e-3):
        zs = [dict(z) for z in self.zs_base]
        N = self.N
        n = 6 * N
        for it in range(iterations):
            A, b, mins = self.build_lp(zs, seg, div)
            worst = min(mins.values())
            worst_key = min(mins, key=mins.get)
            print(f'  exact SLP iter {it}: worst margin {worst:.3e} at {worst_key}', flush=True)
            bounds = []
            for i in range(N):
                if i in self.moving_loc:
                    bounds.extend([(-step_lim, step_lim)] * 4 + [(-step_lim * 0.5, step_lim * 0.5)] * 2)
                else:
                    bounds.extend([(0.0, 0.0)] * 6)
            opt = dict(threads=1, dual_feasibility_tolerance=1e-11, primal_feasibility_tolerance=1e-11)
            sol = linprog(np.r_[np.zeros(n), -1.0], A_ub=A, b_ub=b, bounds=bounds + [(-0.01, 1e-4)],
                          method='highs', options=opt)
            if not sol.success:
                print(f'  LP failed at iter {it}: {sol.message}', flush=True)
                return None, zs
            gain = sol.x[-1]
            # Minimum-norm step achieving >= 99.5% of gain
            target_gain = gain - max(5e-11, abs(gain) * 0.005)
            M = np.block([[A[:, :-1], np.zeros((len(A), n))],
                          [np.eye(n), -np.eye(n)],
                          [-np.eye(n), -np.eye(n)]])
            rhs = np.r_[b - A[:, -1] * target_gain, np.zeros(2 * n)]
            s2 = linprog(np.r_[np.zeros(n), np.ones(n)], A_ub=M, b_ub=rhs,
                         bounds=bounds + [(0.0, step_lim)] * n, method='highs', options=opt)
            dx = (s2.x[:n] if s2.success else sol.x[:n]).reshape(N, 6)
            step_norm = float(np.max(np.abs(dx)))
            print(f'    predicted gain={gain:.3e}, max |dx|={step_norm:.3e}', flush=True)
            # Backtracking line search on true worst margin if needed
            zs_new = apply_params(zs, dx)
            zs = zs_new
            if step_norm < 1e-10 and worst > 0:
                break
        # Final audit
        _, _, mins = self.build_lp(zs, seg, div, n_exit=25, n_entry=25)
        worst = min(mins.values())
        print(f'  exact SLP final worst margin (25-pt check): {worst:.3e}', flush=True)
        return worst, zs


def refine_certificate(src_dir, out_dir, moving_ids, junc_edge, seg, div, iterations=8):
    doc, zs, es = read_cert(src_dir)
    fitter = ExactSaddleFit(doc['E'], zs, es, moving_ids, junc_edge=junc_edge)
    worst, zs_loc = fitter.solve(seg=seg, div=div, iterations=iterations)
    if worst is None or worst <= 0:
        print('Refinement did not achieve positive margin:', worst, flush=True)
        return False
    zs_out = list(zs)
    for loc_i, orig_i in enumerate(fitter.involved):
        if loc_i in fitter.moving_loc:
            zs_out[orig_i] = zs_loc[loc_i]
    ov = overlaps(zs_out)
    print('Overlaps after refinement:', ov[:5], flush=True)
    if ov:
        return False
    # Check grid break on junction edge
    if junc_edge is not None:
        s_box, t_box = zs_out[junc_edge[0]], zs_out[junc_edge[1]]
        ints = breaks(fitter.P, s_box, t_box, 'T') + breaks(fitter.P, s_box, t_box, 'B')
        gap, best_seg = grid(ints)
        print('Junction breaks:', ints, 'grid gap:', gap, 'best_seg:', best_seg, flush=True)
        if ints and gap <= 0:
            print('Junction grid break failed!', flush=True)
            return False
        if seg is not None:
            # Check gap at requested seg too
            delta = 2.0 / (1024 * seg)
            g_req = min(min(np.rint(((a + b) / 2 + 1) / delta) * delta - 1 - a,
                            b - (np.rint(((a + b) / 2 + 1) / delta) * delta - 1))
                        for a, b in ints) if ints else 0.01
            print(f'Gap at seg={seg}: {g_req:.3e} (best_seg={best_seg} gap={gap:.3e})', flush=True)
            doc['hsets'][junc_edge[0]]['segments'] = seg if g_req > gap * 0.5 else best_seg
    for i in moving_ids:
        h = doc['hsets'][i]
        z = zs_out[i]
        h['center'] = [number(v) for v in z['c']]
        h['u'] = [number(v) for v in z['u']]
        h['s'] = [number(v) for v in z['s']]
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    (out / 'certificate.json').write_text(json.dumps(doc, indent=1) + '\n')
    print('Wrote refined certificate to', out / 'certificate.json', flush=True)
    return True


if __name__ == '__main__':
    warnings.filterwarnings('ignore', category=OptimizeWarning)
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('out')
    ap.add_argument('--moving', type=int, nargs='+', default=list(range(180, 192)))
    ap.add_argument('--junc', type=int, nargs=2, default=[191, 0])
    ap.add_argument('--seg', type=int, default=192)
    ap.add_argument('--div', type=int, nargs=2, default=[1, 1])
    ap.add_argument('--iters', type=int, default=8)
    a = ap.parse_args()
    ok = refine_certificate(a.src, a.out, a.moving, tuple(a.junc), a.seg, tuple(a.div), a.iters)
    raise SystemExit(0 if ok else 1)
