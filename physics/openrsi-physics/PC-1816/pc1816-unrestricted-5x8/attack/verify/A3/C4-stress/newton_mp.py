#!/usr/bin/env python3
"""C4-stress: decide whether a tiny least residual of a numerical core hides a true zero.
Free-state LM starts (float64, own code) locate the best points; then minimum-norm Gauss-Newton
in 60-digit arithmetic (mpmath) on the unknowns (A_x complex 3x3 -> Gram-Schmidt, s2, s3 free
real) is run from the best points.  Quadratic convergence of the residual to ~0 => a true zero
(then its state is compared with the admissible region); a plateau => a positive minimum.
Usage: python -B newton_mp.py CORE_INDEX [starts] [nbest]"""
import json, os, sys, time
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa
mp.mp.dps = 60


def mp_res(x, ia, ib, P):
    """x: list of mpf, length 18P + 2 (Re A, Im A, s2, s3) -> list of residuals (Re, Im)."""
    V = []
    for X in range(P):
        A = [[mp.mpc(x[9 * X + 3 * i + k], x[9 * P + 9 * X + 3 * i + k]) for k in range(3)] for i in range(3)]
        vs = []
        for i in range(3):
            v = A[i][:]
            for w in vs:
                c = sum(mp.conj(w[k]) * v[k] for k in range(3))
                v = [v[k] - c * w[k] for k in range(3)]
            nrm = mp.sqrt(sum(abs(v[k]) ** 2 for k in range(3)))
            vs.append([v[k] / nrm for k in range(3)])
        V.extend(vs)
    s2, s3 = x[18 * P], x[18 * P + 1]
    g = [mp.mpf(1), s2 * s2, s3 * s3]
    out = []
    for a, b in zip(ia, ib):
        val = sum(mp.conj(V[a][k]) * g[k] * V[b][k] for k in range(3))
        out.append(val.real)
        out.append(val.imag)
    return out


def newton(x0, ia, ib, P, iters=12):
    x = [mp.mpf(float(t)) for t in x0]
    n = len(x)
    hist = []
    for it in range(iters):
        r = mp_res(x, ia, ib, P)
        nr = mp.sqrt(sum(t * t for t in r))
        hist.append(float(nr ** 2))
        if nr < mp.mpf(10) ** -50:
            break
        eps = mp.mpf(10) ** -30
        J = mp.matrix(len(r), n)
        for j in range(n):
            xp = x[:]
            xp[j] += eps
            rp = mp_res(xp, ia, ib, P)
            for i in range(len(r)):
                J[i, j] = (rp[i] - r[i]) / eps
        # minimum-norm step: dx = -J^T (J J^T + mu I)^-1 r   (tiny Tikhonov mu for rank safety)
        JJt = J * J.T
        mu = mp.mpf(10) ** -40
        for i in range(len(r)):
            JJt[i, i] += mu
        y = mp.lu_solve(JJt, mp.matrix(r))
        dx = J.T * y
        x = [x[j] - dx[j] for j in range(n)]
    r = mp_res(x, ia, ib, P)
    return x, hist + [float(sum(t * t for t in r))]


def main():
    k = int(sys.argv[1])
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    nbest = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    st = json.load(open(os.path.join(IR.TR, 'results/coincident_state.json')))
    C = st['cores'][k]
    ce, P = IR.compress(C)
    pb = IR.Prob(ce, P)
    rng = np.random.default_rng(100 + k)
    pts = []
    T0 = time.time()
    for s in range(starts):
        z0 = np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, size=2)])
        c, x, inf = IR.lm(pb, z0, 4000)
        pts.append((c, x, inf))
    pts.sort(key=lambda t: t[0])
    res = []
    for c, x, inf in pts[:nbest]:
        x0 = list(x[:18 * P]) + [inf['s2'], inf['s3']]
        xs, hist = newton(x0, pb.ia, pb.ib, P)
        s2, s3 = float(xs[18 * P]), float(xs[18 * P + 1])
        sa = sorted([1.0, abs(s2), abs(s3)], reverse=True)
        sa = [t / sa[0] for t in sa]
        rec = {'lm_cost': c, 'lm_state': [inf['s2'], inf['s3']], 'newton_res2_history': hist,
               'final_state_raw': [s2, s3],
               'final_amplitudes_sorted_normalized': sa,
               'final_triangle_slack': sa[1] + sa[2] - 1, 'final_s3_over_s1': sa[2],
               'final_in_region': bool(sa[1] + sa[2] - 1 > 1e-8 and sa[2] >= 1 / 26 - 1e-12)}
        res.append(rec)
        print(json.dumps(rec), flush=True)
    out = {'core_index': k, 'it': st['core_info'][k]['it'], 'track_residual2': st['core_info'][k].get('residual2'),
           'track_state': st['core_info'][k].get('state'), 'lm_starts': starts, 'refined': res, 'time_s': time.time() - T0}
    json.dump(out, open(os.path.join(HERE, f'newton_mp_{k}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
