#!/usr/bin/env python3
"""C6 stress test, step 2: independent check of the saved real3 realizations and a
continuation attack toward the admissible region.

(a) Independent residual check of every realization saved by repro_outside.py
    (orthonormality inside settings, phi_u^* G phi_v = 0 on the core edges, also after
    exact polar re-orthonormalization), triangle slack / s1/s3 of the state, and the least
    ray distance 1 - |<phi_u, phi_v>|^2 across settings (distinct-ray question).
(b) Continuation: unknowns = Alice vectors (complex) and log g2, log g3 (g1 = 1, NO box);
    minimize |core residual|^2 + W^2 (delta - slack)^2 + W^2 relu(1/26 - s3/s1)^2, where
    slack = (s2 + s3)/s1 - 1 on the sorted amplitudes, with delta raised in steps from the
    realization's slack to +0.02.  Every step is warm-started from the previous one.  We
    record the largest slack reached with core residual < 1e-20 (numerical lower bound on
    the sup of the slack over that component of the realization set).  A step with core
    residual < 1e-20, slack > 1e-8 and s1/s3 <= 26 is an INSIDE-REGION realization, i.e. a
    counterexample to "none inside".

Usage: python -B analyze_cont.py repro_outside.json --out analyze_cont.json [--workers 2]
"""
import argparse
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402
from multiprocessing import Pool  # noqa: E402
import real3 as R3  # noqa: E402

TOL = 1e-20
M2 = 26.0      # s1/s3 <= 2m = 26 for m = 13


class Cont:
    def __init__(self, P, edges):
        self.P = P
        self.nv = 3 * P
        pairs = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pairs.append((0, 3 * x + i, 3 * x + j, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in edges:
            pairs.append((1, 3 * x + i, 3 * y + j, 0.0))
        k, a, b, o = (np.array(c) for c in zip(*pairs))
        self.kind, self.ia, self.ib, self.off = k.astype(int), a.astype(int), b.astype(int), o.astype(float)
        self.nd = self.ia != self.ib

    def split(self, z):
        nv = self.nv
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        g = np.array([1.0, np.exp(z[6 * nv]), np.exp(z[6 * nv + 1])])
        return V, g

    def core_res(self, z):
        V, g = self.split(z)
        W = np.stack([np.ones(3), g])[self.kind]
        val = np.einsum('pk,pk,pk->p', V[self.ia].conj(), W, V[self.ib]) - self.off
        return np.concatenate([val.real, val[self.nd].imag])

    @staticmethod
    def state(g):
        s = np.sort(np.sqrt(g))[::-1]
        s = s / s[0]
        return s, s[1] + s[2] - 1.0, 1.0 / s[2]

    def fun(self, z, delta, w):
        r = self.core_res(z)
        V, g = self.split(z)
        s, slack, ratio = self.state(g)
        p2m = max(0.0, 1.0 / M2 - s[2])
        out = np.concatenate([r, [w * (delta - slack), w * p2m]])
        return self.pad(out)

    def pad(self, r):
        n = 6 * self.nv + 2
        return r if len(r) >= n else np.concatenate([r, np.zeros(n - len(r))])

    def z_from_real3(self, zr):
        U, g, _ = R3.unpack(np.asarray(zr), self.P)
        V = np.concatenate([U[x].T for x in range(self.P)])
        return np.concatenate([V.real.ravel(), V.imag.ravel(), [np.log(g[1]), np.log(g[2])]])


def check_realization(P, edges, zr):
    U, g, _ = R3.unpack(np.asarray(zr), P)
    on = max(np.max(np.abs(U[x].conj().T @ U[x] - np.eye(3))) for x in range(P))
    er = max([abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in edges] or [0.0])
    Up = []
    for x in range(P):
        A, _, Bh = np.linalg.svd(U[x])
        Up.append(A @ Bh)
    erp = max([abs(np.vdot(Up[x][:, i], g * Up[y][:, j])) for (x, i), (y, j) in edges] or [0.0])
    dmin, pair, close = 2.0, None, []
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                d = 1.0 - abs(np.vdot(Up[x][:, i], Up[y][:, j])) ** 2
                if d < 1e-6:
                    close.append([[x, i], [y, j], d])
                if d < dmin:
                    dmin, pair = d, [[x, i], [y, j]]
    s, slack, ratio = Cont.state(g)
    eig = [x for x in range(P) if np.max(np.abs(np.abs(Up[x]) ** 2 - np.round(np.abs(Up[x]) ** 2))) < 1e-6]
    return {'orthonormality_defect': float(on), 'edge_residual': float(er), 'edge_residual_after_polar': float(erp),
            'min_ray_distance_across_settings': float(dmin), 'closest_pair': pair, 'coincident_pairs(<1e-6)': close,
            'amplitudes': s.tolist(), 'triangle_slack': float(slack), 's1/s3': float(ratio),
            'eigenbasis_settings': eig, 'g': g.tolist()}


def continuation(args):
    P, edges, zr, nsteps, target, w = args[:6]
    nfev = args[6] if len(args) > 6 else 4000
    pb = Cont(P, edges)
    z = pb.z_from_real3(zr)
    _, g = pb.split(z)
    _, slack0, _ = pb.state(g)
    best = {'slack': float(slack0), 'res2': float(np.sum(pb.core_res(z) ** 2)), 'ratio': float(pb.state(g)[2])}
    hist = []
    inside = None
    for k in range(1, nsteps + 1):
        delta = slack0 + (target - slack0) * k / nsteps
        res = least_squares(pb.fun, z, args=(delta, w), method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        z2 = res.x
        r2 = float(np.sum(pb.core_res(z2) ** 2))
        _, g2 = pb.split(z2)
        s, sl, ra = pb.state(g2)
        hist.append([round(delta, 5), r2, float(sl), float(ra)])
        if r2 < TOL:
            z = z2
            if sl > best['slack']:
                best = {'slack': float(sl), 'res2': r2, 'ratio': float(ra), 'amplitudes': s.tolist()}
            if sl > 1e-8 and ra <= M2 and inside is None:
                inside = {'step': k, 'slack': float(sl), 's1/s3': float(ra), 'res2': r2, 'amplitudes': s.tolist(),
                          'z': z2.tolist()}
                break
        else:
            # one rescue: re-solve the pure core system from z2 (pull back onto the variety)
            res2 = least_squares(lambda zz: pb.pad(pb.core_res(zz)), z2, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                 max_nfev=nfev)
            r2b = float(np.sum(pb.core_res(res2.x) ** 2))
            _, g3 = pb.split(res2.x)
            s3_, sl3, ra3 = pb.state(g3)
            hist.append(['rescue', r2b, float(sl3), float(ra3)])
            if r2b < TOL:
                z = res2.x
                if sl3 > best['slack']:
                    best = {'slack': float(sl3), 'res2': r2b, 'ratio': float(ra3), 'amplitudes': s3_.tolist()}
                if sl3 > 1e-8 and ra3 <= M2 and inside is None:
                    inside = {'step': k, 'slack': float(sl3), 's1/s3': float(ra3), 'res2': r2b,
                              'amplitudes': s3_.tolist(), 'z': res2.x.tolist()}
                    break
            else:
                break
    return {'slack0': float(slack0), 'best_realized': best, 'inside': inside, 'steps_done': len(hist), 'hist': hist}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('repro')
    ap.add_argument('--out', required=True)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--steps', type=int, default=30)
    ap.add_argument('--target', type=float, default=0.02)
    ap.add_argument('--w', type=float, default=1e-3)
    ap.add_argument('--nfev', type=int, default=4000)
    ap.add_argument('--budget', type=float, default=1e9)
    ap.add_argument('--skip', default='')
    a = ap.parse_args()
    global NFEV
    NFEV = a.nfev
    rows = json.load(open(a.repro))['rows']
    skip = {int(x) for x in a.skip.split(',') if x}
    real = [r for r in rows if r['realized']]
    # closest to the region first (largest triangle slack of the saved realization)
    real.sort(key=lambda r: -r['triangle_slack'])
    out = {'checks': [], 'cont': []}
    t0 = time.time()
    for r in real:
        c = check_realization(r['P'], r['edges'], r['z'])
        c['core'] = r['core']
        out['checks'].append(c)
    todo = [r for r in real if r['core'] not in skip]
    jobs = [(r['P'], [tuple(map(tuple, e)) for e in r['edges']], r['z'], a.steps, a.target, a.w, a.nfev) for r in todo]
    with Pool(a.workers) as pool:
        for r, res in zip(todo, pool.imap(continuation, jobs)):
            if time.time() - t0 > a.budget:
                print('budget reached', flush=True)
                break
            res['core'] = r['core']
            out['cont'].append(res)
            print(json.dumps({'core': r['core'], 'slack0': res['slack0'], 'best': res['best_realized'],
                              'inside': (res['inside'] is not None), 'steps': res['steps_done']}), flush=True)
            json.dump(out, open(a.out, 'w'))
    out['summary'] = {
        'realizations_checked': len(out['checks']),
        'max_edge_residual_after_polar': max(c['edge_residual_after_polar'] for c in out['checks']),
        'max_orthonormality_defect': max(c['orthonormality_defect'] for c in out['checks']),
        'with_coincident_rays(<1e-6)': [c['core'] for c in out['checks'] if c['coincident_pairs(<1e-6)']],
        'min_ray_distance_overall': min(c['min_ray_distance_across_settings'] for c in out['checks']),
        'all_violate_triangle': all(c['triangle_slack'] < 0 for c in out['checks']),
        'inside_found': [c['core'] for c in out['cont'] if c['inside'] is not None],
        'max_slack_reached': max(c['best_realized']['slack'] for c in out['cont']),
        'continued': len(out['cont']), 'skipped(done in first run)': sorted(skip),
        'time_s': time.time() - t0}
    json.dump(out, open(a.out, 'w'))
    print(out['summary'])


if __name__ == '__main__':
    main()
