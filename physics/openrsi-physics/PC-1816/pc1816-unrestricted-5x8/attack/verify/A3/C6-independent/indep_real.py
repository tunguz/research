#!/usr/bin/env python3
"""Independent realizability re-check for claim C6 (track A3 numerical cores).

Independent of nonmax/real3.py and attack/state/cores/region_real.py (no code reused):
  * Alice bases are kept EXACTLY unitary: U_x <- U_x Cayley(A_x), A_x skew-Hermitian
    (Riemannian Levenberg-Marquardt with a Cayley retraction; Jacobian taken at A = 0),
    so orthonormality is never a residual;
  * residuals are the NORMALIZED cosines between the steered vectors of each core edge,
        r_e = phi_u^* G phi_v / sqrt(phi_u^* G phi_u * phi_v^* G phi_v)
    (scale-free; |r_e| is the |cos| of the angle between the two steered vectors);
  * own LM loop (min-norm Levenberg step), own seeds, own starting distribution.
State parametrizations:
  'box'    : G = diag(1, e^{c1}, e^{c2}), c_i = 5 sin(theta_i)   (same box |log g| <= 5 as
             real3, but reaching the boundary at finite parameter; ignores Astra's conditions)
  'region' : ordered amplitudes s1 = 1 >= s2 >= s3 on the CLOSED admissible region
             s2 + s3 >= 1, s3 >= 1/(2m), m = 13:  s2 = 1/2 + sin^2(a)/2,
             lo = max(1 - s2, 1/26), s3 = lo + (s2 - lo) sin^2(b)  (different map from A2's).
A realization 'counts' when cost = sum |r_e|^2 < TOL_COST (= 1e-24, i.e. all |cos| < 1e-12).
"""
import json
import os
import sys
import time

import numpy as np

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')

TOL_COST = 1e-24
H = 1.0 / 26.0

# basis of 3x3 skew-Hermitian matrices (9 real parameters)
_E = []
for j in range(3):
    M = np.zeros((3, 3), complex); M[j, j] = 1j; _E.append(M)
for j in range(3):
    for k in range(j + 1, 3):
        M = np.zeros((3, 3), complex); M[j, k] = 1; M[k, j] = -1; _E.append(M)
        M = np.zeros((3, 3), complex); M[j, k] = 1j; M[k, j] = 1j; _E.append(M)
EB = np.array(_E)  # (9,3,3)


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def state(theta, mode):
    """returns g (3,), dg (2,3), info dict pieces (sorted amplitudes s1=1 normalization)."""
    if mode == 'box':
        c = 5.0 * np.sin(theta)
        dc = 5.0 * np.cos(theta)
        g = np.array([1.0, np.exp(c[0]), np.exp(c[1])])
        dg = np.zeros((2, 3))
        dg[0, 1] = g[1] * dc[0]
        dg[1, 2] = g[2] * dc[1]
        return g, dg
    a, b = theta
    u, w = np.sin(a) ** 2, np.sin(b) ** 2
    du, dw = np.sin(2 * a), np.sin(2 * b)
    s2 = 0.5 + 0.5 * u
    ds2 = 0.5 * du
    if 1 - s2 > H:
        lo, dlo = 1 - s2, -ds2
    else:
        lo, dlo = H, 0.0
    s3 = lo + (s2 - lo) * w
    ds3_a = dlo * (1 - w) + ds2 * w
    ds3_b = (s2 - lo) * dw
    g = np.array([1.0, s2 * s2, s3 * s3])
    dg = np.zeros((2, 3))
    dg[0, 1] = 2 * s2 * ds2
    dg[0, 2] = 2 * s3 * ds3_a
    dg[1, 2] = 2 * s3 * ds3_b
    return g, dg


def amplitudes(g):
    s = np.sort(np.sqrt(g))[::-1]
    return s / s[0]


class Core:
    def __init__(self, edges):
        ce, P = compress(edges)
        self.P = P
        self.ux = np.array([u[0] for u, v in ce]); self.ui = np.array([u[1] for u, v in ce])
        self.vx = np.array([v[0] for u, v in ce]); self.vi = np.array([v[1] for u, v in ce])
        self.E = len(ce)
        self.n = 9 * P + 2

    def resid(self, U, g):
        pu = U[self.ux, :, self.ui]          # (E,3)
        pv = U[self.vx, :, self.vi]
        N = np.einsum('ea,a,ea->e', pu.conj(), g, pv)
        Du = np.einsum('ea,a->e', np.abs(pu) ** 2, g)
        Dv = np.einsum('ea,a->e', np.abs(pv) ** 2, g)
        r = N / np.sqrt(Du * Dv)
        return r, pu, pv, N, Du, Dv

    def resjac(self, U, g, dg):
        r, pu, pv, N, Du, Dv = self.resid(U, g)
        s = np.sqrt(Du * Dv)
        # dU_x/dp_k at A = 0 : -2 U_x E_k ; column i -> dphi_{x,i}
        dU = -2.0 * np.einsum('xab,kbc->xkac', U, EB)      # (P,9,3,3)
        dpu = dU[self.ux, :, :, self.ui]                    # (E,9,3)
        dpv = dU[self.vx, :, :, self.vi]
        dNu = np.einsum('eka,a,ea->ek', dpu.conj(), g, pv)
        dNv = np.einsum('ea,a,eka->ek', pu.conj(), g, dpv)
        dDu = 2 * np.real(np.einsum('ea,a,eka->ek', pu.conj(), g, dpu))
        dDv = 2 * np.real(np.einsum('ea,a,eka->ek', pv.conj(), g, dpv))
        dru = dNu / s[:, None] - 0.5 * r[:, None] * dDu / Du[:, None]
        drv = dNv / s[:, None] - 0.5 * r[:, None] * dDv / Dv[:, None]
        Jc = np.zeros((self.E, self.n), complex)
        cols = np.arange(9)
        np.add.at(Jc, (np.arange(self.E)[:, None], 9 * self.ux[:, None] + cols[None, :]), dru)
        np.add.at(Jc, (np.arange(self.E)[:, None], 9 * self.vx[:, None] + cols[None, :]), drv)
        # state
        dNg = pu.conj() * pv                                 # (E,3)
        drg = dNg / s[:, None] - 0.5 * r[:, None] * (np.abs(pu) ** 2 / Du[:, None] + np.abs(pv) ** 2 / Dv[:, None])
        Jc[:, 9 * self.P:] = drg @ dg.T
        rr = np.concatenate([r.real, r.imag])
        J = np.concatenate([Jc.real, Jc.imag], axis=0)
        return rr, J


def cayley(A):
    I = np.eye(3)
    return np.linalg.solve((I + A).transpose(0, 2, 1), (I - A).transpose(0, 2, 1)).transpose(0, 2, 1)
    # (I - A)(I + A)^{-1} computed as solve from the right


def haar(rng, P):
    Z = rng.normal(size=(P, 3, 3)) + 1j * rng.normal(size=(P, 3, 3))
    Q, R = np.linalg.qr(Z)
    d = np.diagonal(R, axis1=1, axis2=2)
    return Q * (d / np.abs(d))[:, None, :]


def reortho(U):
    W, _, Vh = np.linalg.svd(U)
    return W @ Vh


def lm(core, U, theta, mode, maxit=1500, tol=1e-31):
    g, dg = state(theta, mode)
    r, J = core.resjac(U, g, dg)
    cost = float(r @ r)
    mu = 1e-3
    it = 0
    P = core.P
    while it < maxit and cost > tol and mu < 1e12:
        it += 1
        JJ = J @ J.T
        try:
            y = np.linalg.solve(JJ + mu * np.eye(JJ.shape[0]), r)
        except np.linalg.LinAlgError:
            mu *= 10; continue
        d = -J.T @ y
        A = np.einsum('xk,kab->xab', d[:9 * P].reshape(P, 9), EB)
        U2 = U @ cayley(A)
        th2 = theta + d[9 * P:]
        g2, dg2 = state(th2, mode)
        r2 = core.resid(U2, g2)[0]
        c2 = float(np.sum(np.abs(r2) ** 2))
        if c2 < cost:
            U, theta, g, dg = U2, th2, g2, dg2
            if it % 40 == 0:
                U = reortho(U)
            r, J = core.resjac(U, g, dg)
            cost = float(r @ r)
            mu = max(mu / 4, 1e-16)
        else:
            mu *= 6
    return cost, U, theta, it


def ray_stats(core, U):
    """least 1-|<phi_u,phi_v>|^2 over cross-setting pairs: all vertices, and vertices on core edges."""
    P = core.P
    used = set(zip(core.ux.tolist(), core.ui.tolist())) | set(zip(core.vx.tolist(), core.vi.tolist()))
    best_all, best_used, pair_used = 1.0, 1.0, None
    for x in range(P):
        for y in range(x + 1, P):
            O = np.abs(U[x].conj().T @ U[y]) ** 2
            for i in range(3):
                for j in range(3):
                    d = 1 - O[i, j]
                    best_all = min(best_all, d)
                    if (x, i) in used and (y, j) in used and d < best_used:
                        best_used, pair_used = d, [(x, i), (y, j)]
    return best_all, best_used, pair_used


def search(core, mode, starts, seed0, stop_first=True):
    best = None
    nfound = 0
    sols = []
    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        U0 = haar(rng, core.P)
        th0 = rng.uniform(-np.pi, np.pi, size=2)
        cost, U, th, it = lm(core, U0, th0, mode)
        g, _ = state(th, mode)
        s = amplitudes(g)
        rec = {'start': k, 'cost': cost, 'iters': it, 'amp': s.tolist(), 'slack': float(s[1] + s[2] - 1),
               's1/s3': float(1 / s[2])}
        if cost < TOL_COST:
            nfound += 1
            ra, ru, pu = ray_stats(core, U)
            gg, dgg = state(th, mode)
            _, J = core.resjac(U, gg, dgg)
            sv = np.linalg.svd(J, compute_uv=False)
            rec.update({'min_ray_dist_all': float(ra), 'min_ray_dist_edges': float(ru), 'closest_pair': pu,
                        'J_sigma_min': float(sv[-1]), 'J_sigma_max': float(sv[0]), 'J_rows': int(J.shape[0]),
                        'U': [[[ [float(z.real), float(z.imag)] for z in row] for row in Ux] for Ux in U],
                        'theta': th.tolist(), 'g': g.tolist()})
            sols.append(rec)
            if best is None or best['cost'] >= TOL_COST or True:
                pass
        if best is None or cost < best['cost']:
            best = rec
        if stop_first and nfound:
            break
    return best, nfound, sols


def run_core(args):
    k, edges, starts_box, starts_reg, extra_box = args
    core = Core([tuple(map(tuple, e)) for e in edges])
    t0 = time.time()
    out = {'core': k, 'n_edges': core.E, 'settings': core.P}
    # 1) inside the closed admissible region (all starts; record every realization)
    breg, nreg, sreg = search(core, 'region', starts_reg, 9_100_000 + 1000 * k, stop_first=False)
    out['region_best'] = {kk: v for kk, v in breg.items() if kk not in ('U',)}
    out['region_n_realized'] = nreg
    out['region_realized_strict_inside'] = sum(1 for s in sreg if s['slack'] > 1e-8)
    out['region_realized_slacks'] = [s['slack'] for s in sreg]
    # 2) real3-type box, stop at the first realization; collect up to extra_box more for spread
    bbox, nbox, sbox = search(core, 'box', starts_box, 7_300_000 + 1000 * k, stop_first=True)
    out['box_best'] = bbox
    out['box_realized'] = nbox > 0
    if nbox and extra_box:
        _, n2, s2 = search(core, 'box', extra_box, 7_800_000 + 1000 * k, stop_first=False)
        out['box_extra_realized'] = n2
        out['box_extra_slacks'] = [s['slack'] for s in s2]
        out['box_extra_min_ray_dist_edges'] = [s['min_ray_dist_edges'] for s in s2]
        out['box_extra_min_ray_dist_all'] = [s['min_ray_dist_all'] for s in s2]
        out['box_extra_sigma_min'] = [s['J_sigma_min'] for s in s2]
    out['time_s'] = time.time() - t0
    return out


def main():
    import argparse
    from multiprocessing import get_context
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--out', required=True)
    ap.add_argument('--starts-box', type=int, default=28)
    ap.add_argument('--starts-reg', type=int, default=16)
    ap.add_argument('--extra-box', type=int, default=4)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--only', type=str, default='')
    a = ap.parse_args()
    st = json.load(open(a.state))
    sel = [(k, C) for k, (C, i) in enumerate(zip(st['cores'], st['core_info'])) if i['kind'] != 'exact']
    if a.only:
        keep = set(int(x) for x in a.only.split(','))
        sel = [(k, C) for k, C in sel if k in keep]
    done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            try:
                done.add(json.loads(line)['core'])
            except Exception:
                pass
    jobs = [(k, C, a.starts_box, a.starts_reg, a.extra_box) for k, C in sel if k not in done]
    print(f'{len(sel)} numerical cores, {len(jobs)} to do', flush=True)
    with get_context('spawn').Pool(a.workers) as pool, open(a.out, 'a') as f:
        for res in pool.imap_unordered(run_core, jobs):
            f.write(json.dumps(res) + '\n'); f.flush()
            print(res['core'], res['settings'], 'box', res['box_realized'], '%.1e' % res['box_best']['cost'],
                  'slack %.3f' % res['box_best']['slack'], '| region n=%d strict=%d best %.1e slack %.2e' % (
                      res['region_n_realized'], res['region_realized_strict_inside'], res['region_best']['cost'],
                      res['region_best']['slack']), '%.1fs' % res['time_s'], flush=True)


if __name__ == '__main__':
    main()
