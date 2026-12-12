#!/usr/bin/env python3
"""High-precision (mpmath) Newton polish of the MERGED system for selected cores.

Uses only this folder's realize_indep.py.  For a core: rerun the double-precision search at
eps = 1e-3 (same seed rule as the first28 run), merge coincident rays (d < 1e-6) into one vector
unknown, then run Newton steps  delta = -J^T (J J^T + lam I)^{-1} r  in mpmath (dps digits) with
an analytic Jacobian.  The state amplitudes (s2, s3) are free unknowns (s1 = 1).  Reports the
residual norm per iteration, the final state, triangle / 2m slacks, and the least ray distance
among the NON-merged cross-setting pairs.  Quadratic convergence to ~10^-(dps-10) is strong
numerical evidence of an exact solution with exactly coincident rays (merged by construction).
"""
import os

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import argparse  # noqa: E402
import itertools  # noqa: E402
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import mpmath as mp  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import realize_indep as RI  # noqa: E402


def build(core):
    used = sorted({u[0] for e in core for u in e})
    ren = {x: t for t, x in enumerate(used)}
    edges = [(ren[e[0][0]], e[0][1], ren[e[1][0]], e[1][1]) for e in core]
    return len(used), edges


def mp_system(Mg, w, s2, s3):
    """Return residual vector r (list of mpf) and Jacobian rows (list of lists) at (w, s2, s3)."""
    nv = Mg.nv
    nvar = 6 * nv + 2
    V = [[mp.mpc(w[6 * k + l], w[6 * k + 3 + l]) for l in range(3)] for k in range(nv)]
    g = [mp.mpf(1), s2 * s2, s3 * s3]
    R, J = [], []
    for k in Mg.norms:
        row = [mp.mpf(0)] * nvar
        f = mp.mpf(-1)
        for l in range(3):
            f += w[6 * k + l] ** 2 + w[6 * k + 3 + l] ** 2
            row[6 * k + l] = 2 * w[6 * k + l]
            row[6 * k + 3 + l] = 2 * w[6 * k + 3 + l]
        R.append(f)
        J.append(row)

    def sesq(a, b, metric):
        f = mp.mpc(0)
        da = {}
        for l in range(3):
            f += mp.conj(V[a][l]) * metric[l] * V[b][l]
        rre = [mp.mpf(0)] * nvar
        rim = [mp.mpf(0)] * nvar
        for l in range(3):
            c_xa = metric[l] * V[b][l]            # d f / d x_al
            c_ya = -1j * metric[l] * V[b][l]      # d f / d y_al
            c_xb = metric[l] * mp.conj(V[a][l])   # d f / d x_bl
            c_yb = 1j * metric[l] * mp.conj(V[a][l])
            for idx, c in ((6 * a + l, c_xa), (6 * a + 3 + l, c_ya), (6 * b + l, c_xb), (6 * b + 3 + l, c_yb)):
                rre[idx] += mp.re(c)
                rim[idx] += mp.im(c)
        return f, rre, rim

    one = [mp.mpf(1)] * 3
    for a, b in Mg.orth:
        f, rre, rim = sesq(a, b, one)
        R += [mp.re(f), mp.im(f)]
        J += [rre, rim]
    for a, b in Mg.gedges:
        f, rre, rim = sesq(a, b, g)
        # state derivatives (g1 = 1 fixed): d/ds2 -> 2 s2 conj(v_a1) v_b1, d/ds3 -> 2 s3 conj(v_a2) v_b2
        d2 = 2 * s2 * mp.conj(V[a][1]) * V[b][1]
        d3 = 2 * s3 * mp.conj(V[a][2]) * V[b][2]
        rre[6 * nv] += mp.re(d2)
        rim[6 * nv] += mp.im(d2)
        rre[6 * nv + 1] += mp.re(d3)
        rim[6 * nv + 1] += mp.im(d3)
        R += [mp.re(f), mp.im(f)]
        J += [rre, rim]
    return R, J


def polish_core(st, c, dps, iters, lam_exp, seed_base=777_000, starts=60):
    core = st['cores'][c]
    P, edges = build(core)
    eps = 1e-3
    best = RI.search_core(P, edges, eps, starts, seed_base + 1000 * c + int(-np.log10(eps)), 2500)
    S, z = best['S'], best['z']
    U = S.unitaries(z)
    rd = RI.ray_distances(U)
    coinc = [(a, b) for d, a, b in rd if d < RI.COINC]
    Mg = RI.Merged(P, edges, coinc, eps, None)
    w0 = Mg.pack(U, float(z[-2]), float(z[-1]))
    free = list(range(6 * Mg.nv + 2))

    def clip(ww):
        ww = ww.copy()
        ww[-2:] = np.clip(ww[-2:], 0.0, 1.0)
        return ww
    c1, w1 = RI.gn_polish(Mg.res, w0, free, iters=30, clip=clip)
    s_d = RI.state_map(w1[-2], w1[-1], eps)
    mp.mp.dps = dps
    w = [mp.mpf(float(t)) for t in w1[:6 * Mg.nv]]
    s2, s3 = mp.mpf(float(s_d[1])), mp.mpf(float(s_d[2]))
    lam = mp.mpf(10) ** lam_exp
    hist = []
    for it in range(iters):
        R, Jr = mp_system(Mg, w, s2, s3)
        nr = mp.sqrt(mp.fsum(x * x for x in R))
        hist.append(float(mp.log10(nr)) if nr > 0 else -999.0)
        if nr < mp.mpf(10) ** (-(dps - 8)):
            break
        Jm = mp.matrix(Jr)
        Rm = mp.matrix(R)
        A = Jm * Jm.T
        for i in range(A.rows):
            A[i, i] += lam
        y = mp.lu_solve(A, Rm)
        d = Jm.T * y
        for k in range(6 * Mg.nv):
            w[k] -= d[k]
        s2 -= d[6 * Mg.nv]
        s3 -= d[6 * Mg.nv + 1]
    R, _ = mp_system(Mg, w, s2, s3)
    nr = mp.sqrt(mp.fsum(x * x for x in R))
    # non-merged cross-setting ray distances at the polished point
    V = [[mp.mpc(w[6 * k + l], w[6 * k + 3 + l]) for l in range(3)] for k in range(Mg.nv)]
    vid = lambda v: Mg.idx[Mg.rep[v]]  # noqa: E731
    dmin_nonmerged = None
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                a, b = vid((x, i)), vid((y, j))
                if a == b:
                    continue
                va, vb = V[a], V[b]
                ov = abs(mp.fsum(mp.conj(va[l]) * vb[l] for l in range(3))) ** 2
                na = mp.fsum(abs(t) ** 2 for t in va)
                nb = mp.fsum(abs(t) ** 2 for t in vb)
                dd = mp.sqrt(max(mp.mpf(0), 1 - ov / (na * nb)))
                if dmin_nonmerged is None or dd < dmin_nonmerged:
                    dmin_nonmerged = dd
    return {'core': c, 'settings': P, 'n_edges': len(edges), 'n_merged_pairs': len(coinc),
            'merged_pairs': coinc, 'n_vectors': Mg.nv, 'n_equations': Mg.n_eq, 'n_unknowns': 6 * Mg.nv + 2,
            'double_cost_after_merge': c1, 'dps': dps, 'log10_residual_norm_history': hist,
            'final_log10_residual_norm': float(mp.log10(nr)) if nr > 0 else -999.0,
            's2': mp.nstr(s2, 30), 's3': mp.nstr(s3, 30),
            'triangle_slack': mp.nstr(s2 + s3 - 1, 20), 'twom_slack': mp.nstr(26 * s3 - 1, 20),
            'ordered': bool(1 >= s2 >= s3 > 0),
            'min_dist_nonmerged_cross_setting': mp.nstr(dmin_nonmerged, 10)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--cores', required=True)
    ap.add_argument('--dps', type=int, default=70)
    ap.add_argument('--iters', type=int, default=12)
    ap.add_argument('--lam-exp', type=int, default=-55)
    ap.add_argument('--fastjac', action='store_true')
    ap.add_argument('--seed-base', type=int, default=777_000)
    ap.add_argument('--starts', type=int, default=60)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    RI.FASTJAC = a.fastjac
    st = json.load(open(a.state))
    rows = []
    for c in [int(t) for t in a.cores.split(',')]:
        t0 = time.time()
        try:
            r = polish_core(st, c, a.dps, a.iters, a.lam_exp, a.seed_base, a.starts)
        except Exception as ex:
            r = {'core': c, 'error': repr(ex)}
        r['time_s'] = time.time() - t0
        rows.append(r)
        print(json.dumps({k: r.get(k) for k in ('core', 'n_merged_pairs', 'n_equations', 'n_unknowns',
                                                  'log10_residual_norm_history', 'triangle_slack', 'twom_slack',
                                                  'ordered', 'min_dist_nonmerged_cross_setting', 'error', 'time_s')}),
              flush=True)
        json.dump({'rows': rows, 'args': vars(a)}, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
