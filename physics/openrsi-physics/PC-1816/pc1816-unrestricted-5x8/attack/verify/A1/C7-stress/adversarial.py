#!/usr/bin/env python3
"""C7 stress test, part 2: independent adversarial searches for frames with b > s3/s1.

Differences from the track's search (test_hemisphere.py part C):
 * general frame family: rows of conj(Q) D^{1/2} for a K x 3 isometry Q (any rank-1 POVM with K
   outcomes), K in {3,5,8}; no doubling/softmax structure imposed;
 * spectra include the hardest case s1 = s2 (the bad-set problem is monotone in s2/s1, see monotone_check.py
   and the C7 report) and large s3/s1 (0.2, 0.5, 0.9), where the track did not look;
 * every optimised frame is LP-polished: for its grid bad set B, the cheapest frame whose bad set
   contains B is found by a linear program over atom directions (p_j >= 0, sum p_j = s1+s2,
   sum p_j u_j = (s1-s2) z, cost sum p_j max(0, max_B n.u_j)) over a 2500-direction grid plus +-z (NOT the frame's own directions, so this re-optimises rather than provably improves); the polished frame's ratio
   b / c_LP is re-measured on an independent rotated grid;
 * a set-level search: random bad-set shapes B (intersections of cap complements with H) with LP
   cost; the ratio mu(B)/c_LP must be <= 1 if the theorem holds.
Writes results/adversarial.json (checkpoint after each block).
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import minimize, linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F  # noqa: E402

OUT = os.path.join(HERE, 'results', 'adversarial.json')


def save(d):
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(d, open(OUT, 'w'), indent=1, default=float)


def fib_sphere(N):
    k = np.arange(N)
    z = -1 + (2 * k + 1) / N
    ph = np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(1 - z ** 2)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def general_frame(x, K, s):
    Z = (x[:3 * K] + 1j * x[3 * K:6 * K]).reshape(K, 3)
    Q, _ = np.linalg.qr(Z)                     # K x 3 isometry
    return Q.conj() * np.sqrt(s)[None, :]     # rows v_i, sum v_i v_i^dag = D


def margins(V, grid):
    p, ph, q = F.bloch_data(V)
    return (grid @ ph.T - q[None, :]) / (p + q + 1e-300)[None, :]


def smooth_bad(V, grid, tau):
    m = margins(V, grid).max(axis=1)
    return float(np.mean(1 / (1 + np.exp(np.clip(m / tau, -50, 50)))))


def bad_mask(V, grid):
    p, ph, q = F.bloch_data(V)
    return (grid @ ph.T - q[None, :]).max(axis=1) <= 0


def lp_polish(Bpts, s, U):
    """Cheapest atom measure on directions U whose bad set contains the point set Bpts."""
    if len(Bpts) == 0:
        return None
    Phi = np.maximum(0.0, (Bpts @ U.T).max(axis=0))
    A_eq = np.vstack([np.ones(len(U)), U.T])
    b_eq = np.array([s[0] + s[1], 0.0, 0.0, s[0] - s[1]])
    res = linprog(Phi, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    if res.status != 0:
        return None
    pj = res.x
    keep = pj > 1e-12
    return dict(cost=float(res.fun), p=pj[keep], u=U[keep], t=Phi[keep])


def frame_from_atoms(p, u, t, s3_total=None):
    rows = []
    for pj, uj, tj in zip(p, u, t):
        w = np.sqrt(pj) * F.qubit_ray(uj)
        qj = pj * tj
        rows.append(np.concatenate([w, [np.sqrt(qj / 2) * np.sqrt(2)]]) / np.sqrt(2))
        rows.append(np.concatenate([w, [-np.sqrt(qj / 2) * np.sqrt(2)]]) / np.sqrt(2))
    V = np.array(rows, dtype=complex)
    if s3_total is not None:
        extra = s3_total - float(np.sum(np.abs(V[:, 2]) ** 2))
        if extra > 1e-15:
            V = np.vstack([V, [0, 0, np.sqrt(extra)]])
    return V


def check_resolves(V, s, tol=1e-8):
    return float(np.abs(V.T @ V.conj() - np.diag(s)).max())


def frame_search(rng, out, t0):
    grid_c = F.hemisphere_grid(6000, rotate=0.37)
    grid_f = F.hemisphere_grid(400000, rotate=1.234)    # independent of the coarse grid
    grid_lp = F.hemisphere_grid(100000, rotate=2.1)
    U = np.vstack([fib_sphere(2500), [[0, 0, 1.0], [0, 0, -1.0]]])
    spectra = [[1.0, 1.0, 0.02], [1.0, 1.0, 1 / 13], [1.0, 1.0, 0.2], [1.0, 1.0, 0.5], [1.0, 1.0, 0.9],
               [1.0, 0.95, 0.05]]
    recs = []
    for s_raw in spectra:
        s = np.array(s_raw)
        r = s[2] / s[0]
        best = dict(ratio_frame=0.0, ratio_polished=0.0)
        for K in (3, 5, 8):
            for rs in range(3):
                if rs == 0:      # seeded near the extremal frame embedded in K rows
                    V0 = np.zeros((K, 3), dtype=complex)
                    V0[0] = [np.sqrt(s[0] / 2), 0, np.sqrt(s[2] / 2)]
                    V0[1] = [np.sqrt(s[0] / 2), 0, -np.sqrt(s[2] / 2)]
                    V0[2] = [0, np.sqrt(s[1]), 0]
                    Q0 = (V0 / np.sqrt(s)[None, :]).conj()
                    x0 = np.concatenate([Q0.real.ravel(), Q0.imag.ravel()]) + 0.2 * rng.normal(size=6 * K)
                else:
                    x0 = rng.normal(size=6 * K)
                for tau in (3e-2, 1e-2, 3e-3):
                    o = minimize(lambda x: -smooth_bad(general_frame(x, K, s), grid_c, tau), x0,
                                 method='Powell', options=dict(maxiter=3000, xtol=1e-5, ftol=1e-8))
                    x0 = o.x
                V = general_frame(x0, K, s)
                b_f = float(bad_mask(V, grid_f).mean())
                ratio = b_f / r
                # LP polish on an independent grid, then re-measure on the fine grid
                Bpts = grid_lp[bad_mask(V, grid_lp)]
                pol = lp_polish(Bpts, s, U)
                ratio_pol, b_pol, c_lp = None, None, None
                if pol is not None and pol['cost'] > 1e-12:
                    Vp = frame_from_atoms(pol['p'], pol['u'], pol['t'])
                    sp = np.array([s[0], s[1], pol['cost']])
                    err = check_resolves(Vp, sp)
                    assert err < 1e-8, err
                    b_pol = float(bad_mask(Vp, grid_f).mean())
                    c_lp = pol['cost']
                    ratio_pol = b_pol / (c_lp / s[0])
                if ratio > best['ratio_frame']:
                    best.update(ratio_frame=ratio, b_frame=b_f, K_frame=K, restart_frame=rs)
                if ratio_pol is not None and ratio_pol > best['ratio_polished']:
                    best.update(ratio_polished=ratio_pol, b_polished=b_pol, c_lp=c_lp, K_pol=K, restart_pol=rs)
                print('s=%s K=%d rs=%d  b=%.5f  b/r=%.5f  polished b/c_lp=%s (%.0fs)' % (
                    s_raw, K, rs, b_f, ratio, None if ratio_pol is None else '%.5f' % ratio_pol,
                    time.time() - t0), flush=True)
        rec = dict(s=s_raw, r_over_s1=r, **best)
        recs.append(rec)
        out['frame_search'] = recs
        save(out)


def random_sets(rng, out, t0, n_sets=400):
    grid = F.hemisphere_grid(100000, rotate=0.77)
    U = np.vstack([fib_sphere(2500), [[0, 0, 1.0], [0, 0, -1.0]]])
    recs = []
    worst = dict(ratio=0.0)
    for it in range(n_sets):
        a = [1.0, 0.97, 0.8][it % 3]
        s = np.array([1.0, a, 0.0])
        J = int(rng.integers(1, 7))
        mode = it % 4
        H, T = [], []
        for j in range(J):
            if mode == 0:            # directions near +z (thin regions near the equator)
                h = np.array([0, 0, 1.0]) + rng.uniform(0, 0.6) * rng.normal(size=3)
            elif mode == 1:          # arbitrary directions
                h = rng.normal(size=3)
            elif mode == 2:          # near-horizontal directions (lunes / wedges)
                h = rng.normal(size=3); h[2] *= 0.2
            else:                    # mixture with +-z
                h = rng.normal(size=3) if j else np.array([0, 0, 1.0])
            h /= np.linalg.norm(h)
            H.append(h)
            T.append(rng.uniform(-0.2, 0.9) if mode != 0 else rng.uniform(0.0, 0.6))
        H, T = np.array(H), np.array(T)
        mask = (grid @ H.T <= T[None, :]).all(axis=1)
        if mask.sum() < 50:
            continue
        mu = float(mask.mean())
        pol = lp_polish(grid[mask], s, U)
        if pol is None or pol['cost'] <= 0:
            continue
        c_lp = pol['cost']
        ratio = mu / c_lp       # theorem predicts <= 1 (up to grid/direction discretisation)
        recs.append(ratio)
        if ratio > worst['ratio']:
            worst = dict(ratio=ratio, mu=mu, c_lp=c_lp, a=a, J=J, mode=mode, H=H.tolist(), T=T.tolist())
    out['random_sets'] = dict(n=len(recs), max_ratio_mu_over_cLP=max(recs) if recs else None,
                              quantiles=np.quantile(recs, [0.5, 0.9, 0.99]).tolist() if recs else None,
                              worst=worst)
    print('random sets', out['random_sets'], '(%.0fs)' % (time.time() - t0), flush=True)
    save(out)


def main():
    t0 = time.time()
    rng = np.random.default_rng(7031)
    out = dict(description=__doc__)
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'sets'):
        random_sets(rng, out, t0)
    if which in ('all', 'frames'):
        frame_search(rng, out, t0)
    out['seconds'] = time.time() - t0
    save(out)


if __name__ == '__main__':
    main()
