#!/usr/bin/env python3
"""K6 numerical companion (independent code, different method from the track's meridian quadrature).

Checks that the algebraic chain composes correctly, i.e. that for actual frames the bad-set measure never exceeds
the six derived bounds, and that the bathtub inequality holds per outcome on the actual bad sets.
  * frames: rank-one POVMs (columns of random isometries, 2..6 outcomes), filtered by D^(1/2);
  * overlaps computed directly from the spinor e(n) = (cos chi, e^{i phi} sin chi, 0), cos 2chi = n_z
    (no use of the Bloch-vector formula);
  * measure on an equal-area (z, phi) midpoint grid (Archimedes), fraction of bad cells;
  * adversarial search with scipy Nelder-Mead (track used Powell) from random and E/E'-like starts.
Label: numerical (floating point, grid quadrature).  Grid error ~ O(1/Nz + 1/Nphi), reported.
"""
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
RULES = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')


def bounds(s):
    s1, s2, s3 = s
    S, D, T = s1 + s2, s1 - s2, s1 + s2 + s3
    Q = 2 * s1 * (2 * s1 + s3) / T
    return {'symH': s3 / s1, 'symF': (s3 + D) / (2 * s1), 'asymH': 2 * s3 / s1, 'asymF': (s1 - s2 + s3) / s1,
            'pdF': 2 * (s3 + D) / Q, 'pdH': 4 * s3 / Q}


class Grid:
    def __init__(self, Nz, Nph, hemi):
        lo = 0.0 if hemi else -1.0
        z = lo + (1 - lo) * (np.arange(Nz) + 0.5) / Nz
        ph = 2 * np.pi * (np.arange(Nph) + 0.5) / Nph
        Zg, Pg = np.meshgrid(z, ph, indexing='ij')
        self.z = Zg.ravel()
        self.ph = Pg.ravel()
        chi = np.arccos(np.clip(self.z, -1, 1)) / 2
        self.ca = np.cos(chi)
        self.sb = np.exp(-1j * self.ph) * np.sin(chi)    # conj of e_2
        self.cell = (1 - lo) * 2 * np.pi / (Nz * Nph)      # area of one cell
        self.total = (1 - lo) * 2 * np.pi
        self.hemi = hemi


def thetas(rule, s, z):
    s1, s2, s3 = s
    S, D, T = s1 + s2, s1 - s2, s1 + s2 + s3
    if rule in ('symH', 'symF'):
        return np.full_like(z, 0.5)
    if rule == 'asymH':
        return np.full_like(z, 1 - S / (2 * T))
    if rule == 'asymF':
        return np.full_like(z, 1 - s2 / T)
    return 1 - (S + D * z) / (2 * T)


def ratios(V, s, grids, rules=RULES, with_bathtub=False):
    """V: 3 x N complex, columns v_i with sum v v^dag = D."""
    out = {}
    norms = (np.abs(V) ** 2).sum(0)
    keep = norms > 1e-14
    V = V[:, keep]
    norms = norms[keep]
    for rule in rules:
        g = grids['H' if rule.endswith('H') else 'F']
        ov = np.abs(np.outer(g.ca, V[0]) + np.outer(g.sb, V[1])) ** 2 / norms[None, :]   # r_i(n)
        th = thetas(rule, s, g.z)
        bad = np.all(ov <= th[:, None], axis=1)
        frac = bad.mean()
        b = bounds(s)[rule]
        out[rule] = frac / b
        if with_bathtub and bad.any():
            # per-outcome bathtub: int_B d_i >= kappa_i A^2/(4 pi), d_i = tau_i - n.h_i, via r_i <= theta
            A = bad.sum() * g.cell
            w = V[:2]
            p = (np.abs(w) ** 2).sum(0)
            q = np.abs(V[2]) ** 2
            okb = True
            for i in range(V.shape[1]):
                if p[i] < 1e-12:
                    continue
                # d_i = 2 theta (1+t) - 1 - n.h = 2(1+t)(theta - r_i) >= 0 on B
                d = 2 * (1 + q[i] / p[i]) * (th - ov[:, i])
                if rule in ('pdF', 'pdH'):
                    hb = np.array([2 * np.real(np.conj(w[0, i]) * w[1, i]), 2 * np.imag(np.conj(w[0, i]) * w[1, i]),
                                   abs(w[0, i]) ** 2 - abs(w[1, i]) ** 2]) / p[i]
                    s1, s2, s3 = s
                    beta = (s1 - s2) * (1 + q[i] / p[i]) / (s1 + s2 + s3)
                    kap = np.linalg.norm(hb + beta * np.array([0, 0, 1.0]))
                else:
                    kap = 1.0
                lhs = d[bad].sum() * g.cell
                rhs = kap * A ** 2 / (4 * np.pi)
                if lhs < rhs - 5e-3 * max(1.0, rhs):
                    okb = False
            out[rule + '_bathtub_ok'] = okb
    return out


def frame_from_params(x, N, s):
    M = (x[:3 * N] + 1j * x[3 * N:6 * N]).reshape(N, 3)
    Uq, _ = np.linalg.qr(M)                 # N x 3 isometry: columns orthonormal
    alphas = Uq.T                            # 3 x N, sum_i alpha_i alpha_i^dag = I_3
    return np.diag(np.sqrt(s)) @ np.conj(alphas)


def E_frame(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1 / 2), np.sqrt(s1 / 2), 0], [0, 0, np.sqrt(s2)], [np.sqrt(s3 / 2), -np.sqrt(s3 / 2), 0]],
                    dtype=complex)


def Ep_frame(s):
    s1, s2, s3 = s
    return np.array([[np.sqrt(s1), 0, 0], [0, np.sqrt(s2 / 2), np.sqrt(s2 / 2)], [0, np.sqrt(s3 / 2), -np.sqrt(s3 / 2)]],
                    dtype=complex)


def main():
    t0 = time.time()
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
    tag = sys.argv[2] if len(sys.argv) > 2 else 'a'
    fine = {'H': Grid(1000, 360, True), 'F': Grid(2000, 360, False)}
    coarse = {'H': Grid(300, 120, True), 'F': Grid(600, 120, False)}
    errz = 1 / 1000
    log = []
    worst = {r: 0.0 for r in RULES}
    bath_ok = True
    # (1) extremal frames
    for s in [(1, 1, 0.2), (1, 1, 0.1), (1, 0.9, 0.12), (1, 17 / 19, 2 / 19), (1, 13 / 15, 2 / 15)]:
        s = np.array(s, float)
        for nm, F in [('E', E_frame(s)), ("E'", Ep_frame(s))]:
            assert np.allclose(F @ F.conj().T, np.diag(s))
            rr = ratios(F, s, fine, with_bathtub=True)
            log.append(dict(kind=nm, s=s.tolist(), ratios={k: v for k, v in rr.items()}))
            for r in RULES:
                worst[r] = max(worst[r], rr[r])
            bath_ok = bath_ok and all(v for k, v in rr.items() if k.endswith('_bathtub_ok'))
    # (2) random frames
    spectra = []
    for _ in range(40):
        s = np.sort(rng.random(3))[::-1]
        s = s / s[0]
        if s[2] < 0.03:
            s[2] = 0.03 + 0.1 * rng.random()
            s = np.sort(s)[::-1]
        spectra.append(s)
    nrand = 0
    for s in spectra:
        for _ in range(6):
            N = int(rng.integers(3, 8))   # rank-one refinement needs >= 3 outcomes
            x = rng.normal(size=6 * N)
            F = frame_from_params(x, N, s)
            assert np.allclose(F @ F.conj().T, np.diag(s), atol=1e-10)
            rr = ratios(F, s, fine, with_bathtub=True)
            nrand += 1
            for r in RULES:
                worst[r] = max(worst[r], rr[r])
            bath_ok = bath_ok and all(v for k, v in rr.items() if k.endswith('_bathtub_ok'))
    log.append(dict(kind='random', n=nrand, worst_so_far=dict(worst)))
    # (3) adversarial Nelder-Mead
    adv = []
    adv_spectra = [(1, 17 / 19, 2 / 19), (1, 1, 0.2), (1, 0.95, 0.15), (1, 0.8, 0.25)]
    for s in adv_spectra:
        s = np.array(s, float)
        for rule in RULES:
            best = (0.0, None)
            for start in range(3):
                N = 3 + start
                x0 = rng.normal(size=6 * N)
                fobj = lambda x: -ratios(frame_from_params(x, N, s), s, coarse, rules=(rule,))[rule]
                res = minimize(fobj, x0, method='Nelder-Mead', options=dict(maxfev=600, xatol=1e-4, fatol=1e-5))
                val = ratios(frame_from_params(res.x, N, s), s, fine, rules=(rule,))[rule]
                if val > best[0]:
                    best = (val, res.x.tolist(), N)
            adv.append(dict(s=s.tolist(), rule=rule, best_ratio_fine=best[0], N=best[2]))
            worst[rule] = max(worst[rule], best[0])
            print(tag, 'adv', s.round(4).tolist(), rule, round(best[0], 5), 'elapsed %.0fs' % (time.time() - t0), flush=True)
            if time.time() - t0 > 1500:
                break
        if time.time() - t0 > 1500:
            log.append(dict(note='adversarial phase stopped by 1500 s safeguard'))
            break
    out = dict(label='numerical', grid=dict(H='1000x360', F='2000x360', z_step=errz),
               worst_ratio=worst, bathtub_all_ok=bath_ok, n_random=nrand, extremal_and_log=log, adversarial=adv,
               elapsed_s=time.time() - t0)
    json.dump(out, open(os.path.join(HERE, 'numeric_chain_%s.json' % tag), 'w'), indent=1)
    print(tag, 'worst ratios', {k: round(v, 5) for k, v in worst.items()}, 'bathtub ok', bath_ok, flush=True)


if __name__ == '__main__':
    main()
