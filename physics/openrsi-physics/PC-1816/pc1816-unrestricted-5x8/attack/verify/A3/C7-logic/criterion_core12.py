#!/usr/bin/env python3
"""Numerical cross-checks of the closed-form realizability criterion for core 12
(A1-B1, A1-B2, A1-C2, B0-C1, B2-C1, B2-C2) derived in this audit:

  Pole rule => realizable at metric K iff some orthonormal p, q have
      f(p, q) = (q^* K^-1 p)(p^* K q) = 1.
  In K's eigenbasis (kappa_i = 1/sigma_i, sigma_i = s_i^2, sigma_1 > sigma_2 > sigma_3) put
  w_i = conj(p_i) q_i: sum w = 0, |w_i| <= 1/2, f = conj(L1(w)) L2(w) with
  L1 = sum sigma_i w_i, L2 = sum w_i / sigma_i.  f = 1 forces L1, L2 to share a phase, which
  for distinct sigma forces w real up to a global phase; real w fill the hexagon
  {sum w = 0, |w_i| <= 1/2}; Q = L1 L2 is a product of independent linear forms, maximal on
  the edge w_2 = +-1/2, giving
      Qmax = (s1-s2)^2 (s2-s3)^2 / (16 s1 s2^2 s3)   [here s = sigma]
  so: realizable  <=>  (sigma1-sigma2)(sigma2-sigma3) >= 4 sigma2 sqrt(sigma1 sigma3).
  On the closed triangle region s1 <= s2 + s3 the left side is <= half the right side.

Checks (all numerical):
  A. Qmax formula vs brute-force maximum of f over REAL orthonormal pairs (random rotations
     + local optimization) for random spectra.
  B. complex realizability (min |f-1|^2 over complex orthonormal pairs, multistart LM) vs the
     criterion, for random spectra away from the criterion boundary.
  C. independent realizer in region_real's phi-model with FREE diagonal G (no pole rule):
     every realization found must satisfy the criterion and violate the triangle condition.
  D. region_real (track A2, imported read-only) on core 12 over the closed 5x8 region:
     least residual found (expected bounded away from 0).
  E. random sampling of the closed triangle region: criterion ratio LHS/RHS <= 1/2.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares, minimize

OUT = os.path.dirname(os.path.abspath(__file__))
CORES = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores'
CORE = [((0, 1), (1, 1)), ((0, 1), (1, 2)), ((0, 1), (2, 2)), ((1, 0), (2, 1)), ((1, 2), (2, 1)),
        ((1, 2), (2, 2))]


def crit(sig):
    s1, s2, s3 = sorted(sig, reverse=True)
    L = (s1 - s2) * (s2 - s3)
    R = 4 * s2 * np.sqrt(s1 * s3)
    return L, R


def qmax_formula(sig):
    s1, s2, s3 = sorted(sig, reverse=True)
    return (s1 - s2) ** 2 * (s2 - s3) ** 2 / (16 * s1 * s2 ** 2 * s3)


def rot(x):
    """Rotation from 3 parameters (Rodrigues)."""
    th = np.linalg.norm(x)
    if th < 1e-15:
        return np.eye(3)
    k = x / th
    Kx = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + np.sin(th) * Kx + (1 - np.cos(th)) * Kx @ Kx


def f_real(x, kap):
    R = rot(x)
    p, q = R[:, 0], R[:, 1]
    return (q @ (p / kap)) * (p @ (kap * q))


def unitary(y):
    A = (y[:9] + 1j * y[9:]).reshape(3, 3)
    Q, Rr = np.linalg.qr(A)
    return Q * (np.diag(Rr) / np.abs(np.diag(Rr)))


def f_cplx(y, kap):
    U = unitary(y)
    p, q = U[:, 0], U[:, 1]
    return (np.conj(q) @ (p / kap)) * (np.conj(p) @ (kap * q))


def check_A(rng, n=150, starts=30):
    worst = 0.0
    rows = []
    for _ in range(n):
        sig = np.sort(np.exp(rng.uniform(-6, 0, 3)))[::-1]
        kap = 1 / sig
        best = -np.inf
        for _ in range(starts):
            r = minimize(lambda x: -f_real(x, kap), rng.normal(size=3) * 2, method='Nelder-Mead',
                         options={'xatol': 1e-12, 'fatol': 1e-14, 'maxiter': 4000})
            best = max(best, -r.fun)
        qf = qmax_formula(sig)
        rel = abs(best - qf) / max(1.0, abs(qf))
        worst = max(worst, rel)
        rows.append((sig.tolist(), qf, best))
    return {'n_spectra': n, 'starts_each': starts, 'max_rel_diff_bruteforce_vs_formula': worst,
            'examples': rows[:3]}


def min_abs_f_minus_1(kap, rng, starts=20):
    best = np.inf
    for _ in range(starts):
        y0 = rng.normal(size=18)
        r = least_squares(lambda y: (lambda v: np.array([v.real - 1, v.imag]))(f_cplx(y, kap)), y0,
                          method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
        c = float(np.sum(r.fun ** 2))
        best = min(best, c)
        if best < 1e-24:
            break
    return best


def check_B(rng, n=120):
    agree = disagree = skipped = 0
    bad = []
    minpos_false = np.inf
    for _ in range(n):
        sig = np.sort(np.exp(rng.uniform(-6, 0, 3)))[::-1]
        L, R = crit(sig)
        if abs(L - R) / R < 0.02:
            skipped += 1
            continue
        c = min_abs_f_minus_1(1 / sig, rng)
        real_ok = c < 1e-20
        if real_ok == (L >= R):
            agree += 1
        else:
            disagree += 1
            bad.append((sig.tolist(), L, R, c))
        if L < R:
            minpos_false = min(minpos_false, c)
    return {'n_spectra': n, 'agree': agree, 'disagree': disagree, 'skipped_within_2pct_of_boundary': skipped,
            'least_min|f-1|^2_where_criterion_false': minpos_false, 'disagreements': bad[:5]}


# ---- C: free-G realizer in the phi-model (orthonormal phi, edges phi_a^* G phi_b = 0) ----
def resid_free(zz):
    V = (zz[:27] + 1j * zz[27:54]).reshape(3, 3, 3)          # V[x][:, i] = phi_{x,i}
    g = np.array([1.0, np.exp(zz[54]), np.exp(zz[55])])
    r = []
    for x in range(3):
        Mx = V[x]
        Gm = Mx.conj().T @ Mx - np.eye(3)
        for i in range(3):
            r.append(Gm[i, i].real)
            for j in range(i + 1, 3):
                r += [Gm[i, j].real, Gm[i, j].imag]
    for (xa, ia), (xb, ib) in CORE:
        v = np.conj(V[xa][:, ia]) @ (g * V[xb][:, ib])
        r += [v.real, v.imag]
    r = np.array(r)
    return np.concatenate([r, np.zeros(max(0, 56 - len(r)))])   # pad (as region_real's mpad) so LM accepts it


def check_C(rng, starts=300):
    found = []
    costs = []
    for k in range(starts):
        z0 = np.concatenate([rng.normal(size=54) / np.sqrt(2), rng.uniform(-5, 5, 2)])
        r = least_squares(resid_free, z0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        c = float(np.sum(r.fun ** 2))
        costs.append(c)
        if c < 1e-20:
            g = np.array([1.0, np.exp(r.x[54]), np.exp(r.x[55])])
            s = np.sort(np.sqrt(g))[::-1]
            s = s / s[0]
            L, R = crit(s ** 2)
            found.append({'amplitudes': s.tolist(), 'triangle_slack': float(s[1] + s[2] - 1),
                          'crit_L_over_R': float(L / R), 's1/s3': float(1 / s[2])})
    viol = [f for f in found if f['triangle_slack'] >= 0 or f['crit_L_over_R'] < 1 - 1e-6]
    return {'starts': starts, 'n_realizations': len(found),
            'n_inconsistent_with_criterion_or_inside_triangle': len(viol),
            'min_crit_L_over_R_among_found': min((f['crit_L_over_R'] for f in found), default=None),
            'max_triangle_slack_among_found': max((f['triangle_slack'] for f in found), default=None),
            'examples': found[:4], 'inconsistent': viol[:4],
            'cost_quantiles_all_starts': np.quantile(costs, [0, 0.25, 0.5, 0.75, 1]).tolist()}


def check_D(starts=60):
    sys.path.insert(0, CORES)
    import region_real as RR
    pb = RR.Problem(3, CORE, 13, 'closed')
    best = (np.inf, None)
    for k in range(starts):
        c, zz, nf = pb.solve(seed=10_000 + k, max_nfev=3000)
        if c < best[0]:
            best = (c, zz)
    info = pb.state_info(best[1])
    return {'starts': starts, 'least_cost_closed_region_m13': best[0], 'state_at_best': info['amplitudes_s1_1'],
            'active': info['active'], 'triangle_slack': info['triangle_slack']}


def check_E(rng, n=200000):
    s1 = np.ones(n)
    s2 = rng.uniform(0.5, 1, n)
    s3 = rng.uniform(0, 1, n) * s2
    keep = (s1 <= s2 + s3) & (s3 > 0)
    # add exact boundary points s1 = s2 + s3
    t = rng.uniform(0.5, 1, 20000)
    s2 = np.concatenate([s2[keep], t])
    s3 = np.concatenate([s3[keep], 1 - t])
    s1 = np.ones_like(s2)
    L = (s1 ** 2 - s2 ** 2) * (s2 ** 2 - s3 ** 2)
    R = 4 * s1 * s2 ** 2 * s3
    return {'n_points': int(len(s2)), 'max_L_over_R': float(np.max(L / R))}


if __name__ == '__main__':
    parts = sys.argv[1] if len(sys.argv) > 1 else 'EABCD'
    rng = np.random.default_rng(20261206 + (0 if parts == 'EABCD' else 7))
    path = os.path.join(OUT, 'criterion_core12_%s.json' % parts)
    out = json.load(open(path)) if os.path.exists(path) else {}
    t0 = time.time()
    fns = {'E': ('E_triangle_region_sampling', lambda: check_E(rng)),
           'A': ('A_qmax_formula_vs_bruteforce_real', lambda: check_A(rng)),
           'B': ('B_complex_realizability_vs_criterion', lambda: check_B(rng)),
           'C': ('C_free_G_phi_model_realizer', lambda: check_C(rng)),
           'D': ('D_region_real_closed_m13', lambda: check_D())}
    for ch in parts:
        key, fn = fns[ch]
        out[key] = fn()
        print(ch, out[key], round(time.time() - t0, 1), flush=True)
        json.dump(out, open(path, 'w'), indent=1, default=float)
