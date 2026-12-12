#!/usr/bin/env python3
"""Independent re-check of claim C8 (track A2): smallest-margin 5x8 cores 43, 100, 131.

Own code, written from the problem statement (not reusing region_real.py / real3.py):
  * Alice bases are EXACT unitaries U_x (columns phi_{x,i}); updates U_x <- U_x expm(A_x)
    with A_x anti-Hermitian (Riemannian / manifold Levenberg-Marquardt, own loop,
    analytic Jacobian at A = 0, re-centred every iteration).
  * cost = sum_edges |phi_u^* G phi_v|^2 with G = diag(1, s2^2, s3^2) (s1 = 1),
    i.e. the 'G' part of the track's residual; the orthonormality part is identically 0.
  * state: box variables (s3, w) in [1/(2m), 1] x [0, 1], s2 = lo + w (1 - lo),
    lo = max(s3, 1 - s3): a map onto the CLOSED admissible region
    {1 >= s2 >= s3 >= 1/(2m), s2 + s3 >= 1}; bounds by an active-set rule.
Modes:
  free  <core> <starts> <seed0> <maxit> <out.json>     random starts over the closed region
  fixed <core> <s2> <s3list> <starts> <seed0> <maxit> <out.json>   unitaries only, fixed state
  zcheck                                                evaluate the track's z_best with this cost
"""
import json
import sys
import time

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
STATE = ROOT + '/nonmax/results/cegar_B8_state.json'
M = 13
S3MIN = 1.0 / (2 * M)

# basis of anti-Hermitian 3x3 matrices
EK = []
for k in range(3):
    E = np.zeros((3, 3), complex); E[k, k] = 1j; EK.append(E)
for k in range(3):
    for l in range(k + 1, 3):
        E = np.zeros((3, 3), complex); E[k, l] = 1; E[l, k] = -1; EK.append(E)
        E = np.zeros((3, 3), complex); E[k, l] = 1j; E[l, k] = 1j; EK.append(E)
EK = np.array(EK)          # (9,3,3)


def load_core(idx):
    cores = json.load(open(STATE))['cores']
    edges = [((a[0], a[1]), (b[0], b[1])) for a, b in cores[idx]]
    P = 1 + max(max(a[0], b[0]) for a, b in edges)
    return edges, P


def haar(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def expm_ah(A):
    """expm of a batch of anti-Hermitian 3x3 matrices via eigh of the Hermitian -iA."""
    H = -1j * A
    H = 0.5 * (H + np.conj(np.swapaxes(H, -1, -2)))
    lam, V = np.linalg.eigh(H)
    return np.einsum('...ij,...j,...kj->...ik', V, np.exp(1j * lam), np.conj(V))


def state_of(s3, w):
    lo = max(s3, 1.0 - s3)
    dlo = 1.0 if s3 > 0.5 else -1.0
    s2 = lo + w * (1.0 - lo)
    return s2, dlo * (1.0 - w), (1.0 - lo)      # s2, ds2/ds3, ds2/dw


class Model:
    def __init__(self, edges, P):
        self.P = P
        e = np.array([[a[0], a[1], b[0], b[1]] for a, b in edges])
        self.ex, self.ei, self.ey, self.ej = e.T
        self.E = len(edges)
        self.n = 9 * P + 2

    def resid(self, U, s2, s3):
        g = np.array([1.0, s2 * s2, s3 * s3])
        a = U[self.ex, :, self.ei]     # (E,3)  phi_{x,i}
        b = U[self.ey, :, self.ej]
        return np.sum(np.conj(a) * g * b, axis=1)

    def cost(self, U, s2, s3):
        r = self.resid(U, s2, s3)
        return float(np.sum(np.abs(r) ** 2))

    def jac(self, U, s3, w, fix_state):
        s2, ds2_ds3, ds2_dw = state_of(s3, w)
        g = np.array([1.0, s2 * s2, s3 * s3])
        a = U[self.ex, :, self.ei]
        b = U[self.ey, :, self.ej]
        r = np.sum(np.conj(a) * g * b, axis=1)
        E = self.E
        J = np.zeros((E, self.n), complex)
        c = np.einsum('eml,em->el', np.conj(U[self.ex]), g * b)          # U_x^* G b
        dA = np.einsum('kle,el->ek', np.conj(EK[:, :, self.ei]), c)
        d = np.einsum('em,eml->el', np.conj(a) * g, U[self.ey])          # a^* G U_y
        dB = np.einsum('kle,el->ek', EK[:, :, self.ej], d)
        rows = np.arange(E)[:, None]
        J[rows, 9 * self.ex[:, None] + np.arange(9)] = dA
        J[rows, 9 * self.ey[:, None] + np.arange(9)] = dB
        if not fix_state:
            dr_ds2 = np.conj(a[:, 1]) * 2 * s2 * b[:, 1]
            dr_ds3 = np.conj(a[:, 2]) * 2 * s3 * b[:, 2]
            J[:, 9 * self.P] = dr_ds3 + dr_ds2 * ds2_ds3
            J[:, 9 * self.P + 1] = dr_ds2 * ds2_dw
        return np.concatenate([r.real, r.imag]), np.vstack([J.real, J.imag])


def lm(model, U, s3, w, fix_state=False, maxit=3000, tolrel=1e-13, patience=60, s2fixed=None, fix_s3=False):
    """Manifold LM. If fix_state, (s3, w) stay fixed (s2 = s2fixed if given)."""
    P = model.P
    def full_state(s3, w):
        if fix_state and s2fixed is not None:
            return s2fixed
        return state_of(s3, w)[0]
    U = U.copy()
    cost = model.cost(U, full_state(s3, w), s3)
    lam = 1e-3
    stall = 0
    it = 0
    for it in range(maxit):
        if fix_state and s2fixed is not None:
            # Jacobian w.r.t. unitaries only, at the fixed (s2, s3)
            g = np.array([1.0, s2fixed ** 2, s3 ** 2])
            r, J = model.jac_fixed(U, g) if hasattr(model, 'jac_fixed') else jac_fixed(model, U, g)
        else:
            r, J = model.jac(U, s3, w, fix_state)
        if fix_state:
            J = J[:, :9 * P]
        n = J.shape[1]
        D = np.sqrt(np.maximum(np.sum(J * J, axis=0), 1e-12))
        free = np.ones(n, bool)
        if not fix_state:
            # active set for box variables
            grad = J.T @ r
            k3, kw = 9 * P, 9 * P + 1
            if fix_s3: free[k3] = False
            if s3 <= S3MIN + 1e-15 and grad[k3] > 0: free[k3] = False
            if s3 >= 1.0 - 1e-15 and grad[k3] < 0: free[k3] = False
            if w <= 1e-15 and grad[kw] > 0: free[kw] = False
            if w >= 1.0 - 1e-15 and grad[kw] < 0: free[kw] = False
        improved = False
        for _ in range(30):
            Jf = J[:, free]
            Aug = np.vstack([Jf, np.sqrt(lam) * np.diag(D[free])])
            rhs = np.concatenate([-r, np.zeros(free.sum())])
            dfree = np.linalg.lstsq(Aug, rhs, rcond=None)[0]
            delta = np.zeros(n); delta[free] = dfree
            A = np.einsum('xk,kij->xij', delta[:9 * P].reshape(P, 9), EK)
            Un = np.einsum('xij,xjk->xik', U, expm_ah(A))
            if fix_state:
                s3n, wn = s3, w
            else:
                s3n = s3 if fix_s3 else min(max(s3 + delta[9 * P], S3MIN), 1.0)
                wn = min(max(w + delta[9 * P + 1], 0.0), 1.0)
            cn = model.cost(Un, full_state(s3n, wn), s3n)
            if cn < cost:
                rel = (cost - cn) / max(cost, 1e-300)
                U, s3, w, cost = Un, s3n, wn, cn
                lam = max(lam / 3.0, 1e-15)
                improved = True
                stall = stall + 1 if rel < tolrel else 0
                break
            lam *= 4.0
            if lam > 1e16:
                break
        if not improved or stall >= patience or cost == 0.0:
            break
        if it % 50 == 49:      # polar re-orthonormalization (drift control)
            W_, _, Vh = np.linalg.svd(U)
            U = W_ @ Vh
            cost = model.cost(U, full_state(s3, w), s3)
    W_, _, Vh = np.linalg.svd(U)
    U = W_ @ Vh
    s2 = full_state(s3, w)
    return model.cost(U, s2, s3), U, s2, s3, w, it + 1


def jac_fixed(model, U, g):
    a = U[model.ex, :, model.ei]
    b = U[model.ey, :, model.ej]
    r = np.sum(np.conj(a) * g * b, axis=1)
    E = model.E
    J = np.zeros((E, 9 * model.P), complex)
    c = np.einsum('eml,em->el', np.conj(U[model.ex]), g * b)
    dA = np.einsum('kle,el->ek', np.conj(EK[:, :, model.ei]), c)
    d = np.einsum('em,eml->el', np.conj(a) * g, U[model.ey])
    dB = np.einsum('kle,el->ek', EK[:, :, model.ej], d)
    rows = np.arange(E)[:, None]
    J[rows, 9 * model.ex[:, None] + np.arange(9)] = dA
    J[rows, 9 * model.ey[:, None] + np.arange(9)] = dB
    return np.concatenate([r.real, r.imag]), np.vstack([J.real, J.imag])


def fd_check(core=43, seed=1):
    """Finite-difference check of the analytic Jacobian (directional derivatives)."""
    edges, P = load_core(core)
    mo = Model(edges, P)
    rng = np.random.default_rng(seed)
    U = np.array([haar(rng) for _ in range(P)])
    s3, w = 0.2, 0.4
    r0, J = mo.jac(U, s3, w, False)
    errs = []
    for trial in range(5):
        dv = rng.normal(size=mo.n)
        h = 1e-6
        A = np.einsum('xk,kij->xij', (h * dv[:9 * P]).reshape(P, 9), EK)
        U1 = np.einsum('xij,xjk->xik', U, expm_ah(A))
        s31, w1 = s3 + h * dv[-2], w + h * dv[-1]
        A2 = np.einsum('xk,kij->xij', (-h * dv[:9 * P]).reshape(P, 9), EK)
        U2 = np.einsum('xij,xjk->xik', U, expm_ah(A2))
        s32, w2 = s3 - h * dv[-2], w - h * dv[-1]
        rp = mo.resid(U1, state_of(s31, w1)[0], s31); rm = mo.resid(U2, state_of(s32, w2)[0], s32)
        fd = (np.concatenate([rp.real, rp.imag]) - np.concatenate([rm.real, rm.imag])) / (2 * h)
        errs.append(float(np.max(np.abs(fd - J @ dv)) / max(1e-12, np.max(np.abs(J @ dv)))))
    return errs


def random_state(rng, edge_bias):
    if rng.random() < edge_bias:
        s3 = S3MIN + abs(rng.normal(scale=0.01))
    else:
        s3 = rng.uniform(S3MIN, 1.0)
    return min(s3, 1.0), rng.uniform(0, 1)


def run_free(core, starts, seed0, maxit, out):
    edges, P = load_core(core)
    mo = Model(edges, P)
    recs = []
    best = None
    t0 = time.time()
    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        U0 = np.array([haar(rng) for _ in range(P)])
        s3, w = random_state(rng, 0.5)
        c, U, s2, s3, w, nit = lm(mo, U0, s3, w, maxit=maxit)
        recs.append({'seed': seed0 + k, 'cost': c, 's2': s2, 's3': s3, 'tri_slack': s2 + s3 - 1, 'nit': nit})
        if best is None or c < best[0]:
            best = (c, U, s2, s3, w, seed0 + k)
        if k % 10 == 9 or k == starts - 1:
            costs = sorted(r['cost'] for r in recs)
            json.dump({'core': core, 'mode': 'free', 'starts_done': k + 1, 'maxit': maxit, 'seed0': seed0,
                       'elapsed_s': time.time() - t0,
                       'best': {'cost': best[0], 's2': best[2], 's3': best[3], 'w': best[4], 'seed': best[5],
                                'tri_slack': best[2] + best[3] - 1, 's3_minus_1/2m': best[3] - S3MIN,
                                'U_re': best[1].real.tolist(), 'U_im': best[1].imag.tolist()},
                       'sorted_costs_first20': costs[:20],
                       'n_below': {t: int(sum(c < 10.0 ** -t for c in costs)) for t in (12, 14, 16, 17, 18, 20)},
                       'records': recs}, open(out, 'w'))


def run_fixed(core, s2, s3list, starts, seed0, maxit, out):
    edges, P = load_core(core)
    mo = Model(edges, P)
    res = {}
    t0 = time.time()
    for s3 in s3list:
        costs = []
        bestU = None
        for k in range(starts):
            rng = np.random.default_rng(seed0 + k)
            U0 = np.array([haar(rng) for _ in range(P)])
            c, U, _, _, _, nit = lm(mo, U0, s3, 0.0, fix_state=True, maxit=maxit, s2fixed=s2)
            costs.append(c)
            if bestU is None or c <= min(costs):
                bestU = U
        costs.sort()
        res[repr(s3)] = {'s3_times_2m': s3 * 2 * M, 'min': costs[0], 'second': costs[1], 'median': costs[len(costs) // 2],
                         'n_starts': starts, 'first10': costs[:10]}
        json.dump({'core': core, 'mode': 'fixed', 's2': s2, 'maxit': maxit, 'seed0': seed0,
                   'elapsed_s': time.time() - t0, 'results': res}, open(out, 'w'), indent=1)


def zcheck():
    """Evaluate the track's stored z_best (B8_table.json) with this independent cost (after polar)."""
    tab = json.load(open(ROOT + '/attack/state/cores/results/B8_table.json'))
    out = {}
    for core in (43, 100, 131):
        edges, P = load_core(core)
        mo = Model(edges, P)
        z = np.array(tab[str(core)]['z_best'])
        nv = 3 * P
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        U = np.array([V[3 * x:3 * x + 3].T for x in range(P)])
        W_, _, Vh = np.linalg.svd(U)
        Up = W_ @ Vh
        amp = tab[str(core)]['best']['amplitudes_s1_1']
        s2, s3 = amp[1], amp[2]
        c_raw = mo.cost(U, s2, s3)
        c_pol = mo.cost(Up, s2, s3)
        # also polish from it with own LM at free state (start from track's point)
        s3b = max(s3, S3MIN)
        lo = max(s3b, 1 - s3b)
        wb = min(max((s2 - lo) / (1 - lo), 0.0), 1.0)
        c2, U2, s22, s32, w2, nit = lm(mo, Up, s3b, wb, maxit=20000, patience=200)
        out[core] = {'track_reported': tab[str(core)]['best_residual2'], 'own_cost_raw_vectors': c_raw,
                     'own_cost_after_polar': c_pol, 'own_LM_polish_from_track_point': c2,
                     'polished_state': [1.0, s22, s32], 'nit': nit}
    return out


def run_free2(core, starts, seed0, maxit1, keep, maxit2, out):
    """Two stages: `starts` random starts x maxit1 iterations; polish best `keep` for maxit2."""
    edges, P = load_core(core)
    mo = Model(edges, P)
    recs, pts = [], []
    t0 = time.time()
    def dump(stage, pol):
        costs = sorted(r['cost'] for r in recs)
        allc = sorted([r['cost'] for r in recs] + [p['cost'] for p in pol])
        json.dump({'core': core, 'mode': 'free2', 'stage': stage, 'starts_done': len(recs), 'maxit1': maxit1,
                   'keep': keep, 'maxit2': maxit2, 'seed0': seed0, 'elapsed_s': time.time() - t0,
                   'stage1_sorted_first20': costs[:20],
                   'stage1_n_below': {t: int(sum(c < 10.0 ** -t for c in costs)) for t in (12, 14, 16, 17, 18, 20)},
                   'polished': pol, 'overall_min': allc[0] if allc else None,
                   'records': recs}, open(out, 'w'))
    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        U0 = np.array([haar(rng) for _ in range(P)])
        s3, w = random_state(rng, 0.5)
        c, U, s2, s3, w, nit = lm(mo, U0, s3, w, maxit=maxit1)
        recs.append({'seed': seed0 + k, 'cost': c, 's2': s2, 's3': s3, 'tri_slack': s2 + s3 - 1, 'nit': nit})
        pts.append((c, U, s3, w, seed0 + k))
        if k % 20 == 19:
            dump(1, [])
    pts.sort(key=lambda p: p[0])
    pol = []
    for c0, U, s3, w, sd in pts[:keep]:
        c, U2, s2, s3b, wb, nit = lm(mo, U, s3, w, maxit=maxit2, patience=400, tolrel=1e-12)
        pol.append({'seed': sd, 'cost_stage1': c0, 'cost': c, 's2': s2, 's3': s3b, 'tri_slack': s2 + s3b - 1,
                    's3_minus_1/2m': s3b - S3MIN, 'nit': nit,
                    'U_re': U2.real.tolist(), 'U_im': U2.imag.tolist()})
        dump(2, pol)
    dump(2, pol)


def run_homotopy(core, branches, seed0, s3_start_frac, nsteps, maxit, out):
    """Find near-solutions at s3 = s3_start_frac/(2m) (s2 free), then continue s3 up to 1/(2m)
    in nsteps (s2 free at each step), finally free polish over the closed region."""
    edges, P = load_core(core)
    mo = Model(edges, P)
    t0 = time.time()
    s3s = np.linspace(s3_start_frac * S3MIN, S3MIN, nsteps + 1)
    res = []
    for k in range(branches):
        rng = np.random.default_rng(seed0 + k)
        U = np.array([haar(rng) for _ in range(P)])
        s3 = s3s[0]
        w = rng.uniform(0, 1)
        path = []
        for i, s3v in enumerate(s3s):
            c, U, s2, _, w, nit = lm(mo, U, s3v, w, maxit=(4 * maxit if i == 0 else maxit), fix_s3=True,
                                     patience=200, tolrel=1e-12)
            path.append([float(s3v * 2 * M), c, s2])
        cfin, Uf, s2f, s3f, wf, nit = lm(mo, U, S3MIN, w, maxit=4 * maxit, patience=400, tolrel=1e-12)
        res.append({'seed': seed0 + k, 'path_[s3*2m,cost,s2]': path, 'final_free_cost': cfin, 'final_s2': s2f,
                    'final_s3': s3f, 'final_tri_slack': s2f + s3f - 1})
        json.dump({'core': core, 'mode': 'homotopy', 'branches_done': k + 1, 'seed0': seed0,
                   's3_start_frac': s3_start_frac, 'nsteps': nsteps, 'maxit': maxit,
                   'elapsed_s': time.time() - t0,
                   'min_final': min(r['final_free_cost'] for r in res),
                   'min_at_edge_fixed_s3': min(r['path_[s3*2m,cost,s2]'][-1][1] for r in res),
                   'branches': res}, open(out, 'w'), indent=0)


def run_edge(core, s2list, starts, seed0, maxit, keep, maxit2, out):
    """On the closed 2m edge s3 = 1/(2m): (a) fixed-state scans at each s2 in s2list (unitaries only,
    `starts` random starts x maxit); (b) from the best `keep` points of the whole scan, polish with
    s2 free (w free, s3 fixed at 1/(2m)), then with s3 free too (bounded below by 1/(2m))."""
    edges, P = load_core(core)
    mo = Model(edges, P)
    t0 = time.time()
    scan = {}
    pool = []
    for s2 in s2list:
        costs = []
        for k in range(starts):
            rng = np.random.default_rng(seed0 + k)
            U0 = np.array([haar(rng) for _ in range(P)])
            c, U, _, _, _, nit = lm(mo, U0, S3MIN, 0.0, fix_state=True, maxit=maxit, s2fixed=s2,
                                    patience=200, tolrel=1e-12)
            costs.append(c)
            pool.append((c, U, s2))
        costs.sort()
        scan[repr(s2)] = {'min': costs[0], 'second': costs[1], 'median': costs[len(costs) // 2], 'n': starts}
        json.dump({'core': core, 'mode': 'edge', 'stage': 'scan', 'seed0': seed0, 'maxit': maxit,
                   'elapsed_s': time.time() - t0, 'scan': scan}, open(out, 'w'), indent=1)
    pool.sort(key=lambda p: p[0])
    pol = []
    lo = 1 - S3MIN
    for c0, U, s2 in pool[:keep]:
        w = (s2 - lo) / (1 - lo)
        c1, U1, s21, _, w1, n1 = lm(mo, U, S3MIN, w, maxit=maxit2, fix_s3=True, patience=400, tolrel=1e-12)
        c2, U2, s22, s32, w2, n2 = lm(mo, U1, S3MIN, w1, maxit=maxit2, patience=400, tolrel=1e-12)
        pol.append({'start_s2': s2, 'start_cost': c0, 'edge_free_s2_cost': c1, 'edge_s2': s21,
                    'free_cost': c2, 'free_s2': s22, 'free_s3': s32, 'free_tri_slack': s22 + s32 - 1,
                    'free_s3_minus_1/2m': s32 - S3MIN})
        json.dump({'core': core, 'mode': 'edge', 'stage': 'polish', 'seed0': seed0, 'maxit': maxit,
                   'maxit2': maxit2, 'elapsed_s': time.time() - t0, 'scan': scan, 'polished': pol,
                   'overall_min': min([p['free_cost'] for p in pol] + [p['edge_free_s2_cost'] for p in pol]
                                      + [v['min'] for v in scan.values()])},
                  open(out, 'w'), indent=1)


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'free':
        run_free(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
    elif mode == 'fixed':
        run_fixed(int(sys.argv[2]), float(sys.argv[3]), [float(t) for t in sys.argv[4].split(',')],
                  int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8])
    elif mode == 'free2':
        run_free2(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]),
                  int(sys.argv[7]), sys.argv[8])
    elif mode == 'homotopy':
        run_homotopy(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]),
                     int(sys.argv[7]), sys.argv[8])
    elif mode == 'edge':
        run_edge(int(sys.argv[2]), [float(t) for t in sys.argv[3].split(',')], int(sys.argv[4]), int(sys.argv[5]),
                 int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]), sys.argv[9])
    elif mode == 'zcheck':
        print('fd_check rel errors:', fd_check())
        print(json.dumps(zcheck(), indent=1))
