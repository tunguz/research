#!/usr/bin/env python3
"""Independent re-check of claim C3 (track A3): distinct-ray exact cores become realizable in the
m = 13 region once rays from different Alice settings may coincide.

Written from scratch for this verification; it imports nothing from the track's code and only
READS the track's state file (cores and core_info).

Model (nonmax/README.md, followup/README.md):
  shared state sum_i s_i |ii>, G = diag(s_i^2); Alice settings x = orthonormal bases phi_{x,0..2}
  of C^3 (standard inner product).  A core edge (x,i)-(y,j) requires phi_{x,i}^* G phi_{y,j} = 0.
  Region (m = |X|+|Y| = 13), ordered amplitudes 1 = s1 >= s2 >= s3 (WLOG: a common coordinate
  permutation is absorbed by the bases):  s1 < s2 + s3 (strict),  s1 <= 2m s3 (closed).

Stage 1 (search), different from the track's realizer:
  * each basis is U_x = W_x * Cayley(H_x), W_x a fixed random Haar unitary, H_x Hermitian
    (9 real parameters), so orthonormality is exact by construction (no 'I' residuals);
  * the state is (p, q) in [0,1]^2 mapped onto the closed set
        R_eps = {1 >= s2 >= s3 >= 1/(2m), s2 + s3 >= 1 + eps}
    (s2 = a + p(1-a), a = (1+eps)/2; s3 = lo + q(s2-lo), lo = max(1+eps-s2, 1/(2m))),
    so EVERY point visited satisfies the strict triangle condition with slack >= eps;
  * scipy least_squares, method 'trf' with box bounds and finite-difference Jacobian, own seeds;
    then minimal-norm Gauss-Newton polish.
Stage 2 (verification of a found point):
  * least ray distance across settings d(u,v) = sqrt(1 - |phi_u^* phi_v|^2);
  * coincident pairs (d < 1e-6) are MERGED into one vector unknown (exact coincidence by
    construction); the merged polynomial system (unit norms, in-basis orthogonality, G-edges,
    duplicates removed) is re-polished by Gauss-Newton and its Jacobian rank / smallest
    singular value is reported.  Full row rank at a point with tiny residual means (implicit
    function theorem / Newton-Kantorovich heuristics) an exact solution WITH exactly coincident
    rays exists nearby.
"""
import os

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS',
           'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'

import argparse  # noqa: E402
import itertools  # noqa: E402
import json  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

M_GAME = 13
TOL = 1e-20          # squared-residual threshold used by the claim
FASTJAC = False      # --fastjac: batched forward-difference Jacobian (same model, faster)
S3MIN = None         # None -> 1/(2m) (the region); set by --s3min only for OUTSIDE-region diagnostics
COINC = 1e-6         # ray distance below which two rays are called coincident


def haar(rng):
    Z = (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))) / np.sqrt(2)
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    return Q * (d / np.abs(d))


def state_map(p, q, eps, m=M_GAME):
    a = 0.5 * (1.0 + eps)
    s2 = a + p * (1.0 - a)
    lo = max(1.0 + eps - s2, 1.0 / (2 * m) if S3MIN is None else S3MIN)
    s3 = lo + q * (s2 - lo)
    return np.array([1.0, s2, s3])


class Search:
    def __init__(self, P, edges, eps, rng):
        self.P = P
        self.E = np.array(edges, dtype=int)  # rows: x, i, y, j
        self.eps = eps
        self.W = np.stack([haar(rng) for _ in range(P)])
        self.n = 9 * P + 2
        self.I = np.eye(3)

    def unitaries(self, z):
        h = z[:9 * self.P].reshape(self.P, 9)
        H = np.zeros((self.P, 3, 3), complex)
        H[:, 0, 0], H[:, 1, 1], H[:, 2, 2] = h[:, 0], h[:, 1], h[:, 2]
        H[:, 0, 1] = h[:, 3] + 1j * h[:, 4]
        H[:, 1, 0] = h[:, 3] - 1j * h[:, 4]
        H[:, 0, 2] = h[:, 5] + 1j * h[:, 6]
        H[:, 2, 0] = h[:, 5] - 1j * h[:, 6]
        H[:, 1, 2] = h[:, 7] + 1j * h[:, 8]
        H[:, 2, 1] = h[:, 7] - 1j * h[:, 8]
        C = np.linalg.solve(self.I - 1j * H, self.I + 1j * H)
        return self.W @ C

    def state(self, z):
        return state_map(z[-2], z[-1], self.eps)

    def jac_batch(self, z, h=1e-8):
        """Forward-difference Jacobian with all perturbed points evaluated in one batched call."""
        B = self.n
        Z = np.repeat(z[None, :], B, axis=0) + h * np.eye(B)
        # keep the bounded state parameters inside [0, 1]: step backwards at the upper bound
        sgn = np.ones(B)
        for k in (B - 2, B - 1):
            if z[k] + h > 1.0:
                Z[k, k] = z[k] - h
                sgn[k] = -1.0
        P = self.P
        hh = Z[:, :9 * P].reshape(B, P, 9)
        H = np.zeros((B, P, 3, 3), complex)
        H[:, :, 0, 0], H[:, :, 1, 1], H[:, :, 2, 2] = hh[:, :, 0], hh[:, :, 1], hh[:, :, 2]
        H[:, :, 0, 1] = hh[:, :, 3] + 1j * hh[:, :, 4]
        H[:, :, 1, 0] = hh[:, :, 3] - 1j * hh[:, :, 4]
        H[:, :, 0, 2] = hh[:, :, 5] + 1j * hh[:, :, 6]
        H[:, :, 2, 0] = hh[:, :, 5] - 1j * hh[:, :, 6]
        H[:, :, 1, 2] = hh[:, :, 7] + 1j * hh[:, :, 8]
        H[:, :, 2, 1] = hh[:, :, 7] - 1j * hh[:, :, 8]
        C = np.linalg.solve(self.I - 1j * H, self.I + 1j * H)
        U = self.W[None] @ C
        G = np.stack([state_map(Z[b, -2], Z[b, -1], self.eps) ** 2 for b in range(B)])
        E = self.E
        A = U[:, E[:, 0], :, E[:, 1]]   # (nE, B, 3)
        Bv = U[:, E[:, 2], :, E[:, 3]]
        r = np.sum(np.conj(A) * G[None, :, :] * Bv, axis=2)   # (nE, B)
        R = np.concatenate([r.real, r.imag], axis=0)          # (2nE, B)
        f0 = self.res(z)
        return (R - f0[:, None]) / (h * sgn[None, :])

    def res(self, z):
        U = self.unitaries(z)
        g = self.state(z) ** 2
        E = self.E
        A = U[E[:, 0], :, E[:, 1]]
        B = U[E[:, 2], :, E[:, 3]]
        r = np.sum(np.conj(A) * g * B, axis=1)
        return np.concatenate([r.real, r.imag])


def numjac(f, z, free, h=1e-7):
    f0 = f(z)
    J = np.zeros((f0.size, len(free)))
    for c, k in enumerate(free):
        zp = z.copy()
        zm = z.copy()
        zp[k] += h
        zm[k] -= h
        J[:, c] = (f(zp) - f(zm)) / (2 * h)
    return J


def gn_polish(f, z, free, iters=25, clip=None):
    z = z.copy()
    best = (float(np.sum(f(z) ** 2)), z.copy())
    for _ in range(iters):
        r = f(z)
        J = numjac(f, z, free)
        step = np.linalg.lstsq(J, -r, rcond=1e-13)[0]
        z2 = z.copy()
        z2[free] += step
        if clip is not None:
            z2 = clip(z2)
        c2 = float(np.sum(f(z2) ** 2))
        if c2 < best[0]:
            best = (c2, z2.copy())
            z = z2
        else:
            break
        if c2 < 1e-33:
            break
    return best


def search_core(P, edges, eps, starts, seed, max_nfev):
    rng = np.random.default_rng(seed)
    best = None
    tried = 0
    for st in range(starts):
        tried += 1
        S = Search(P, edges, eps, rng)
        x0 = np.concatenate([rng.standard_normal(9 * P) * rng.choice([0.3, 1.0, 3.0]),
                             rng.uniform(0, 1, 2)])
        lb = np.full(S.n, -np.inf)
        ub = np.full(S.n, np.inf)
        lb[-2:] = 0.0
        ub[-2:] = 1.0
        try:
            sol = least_squares(S.res, x0, bounds=(lb, ub), method='trf', jac=S.jac_batch if FASTJAC else '2-point',
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        except Exception as ex:  # pragma: no cover
            continue
        z = sol.x
        cost = float(np.sum(S.res(z) ** 2))
        if cost < 1e-10:
            free = list(range(9 * P))
            for k in (S.n - 2, S.n - 1):
                if 1e-12 < z[k] < 1 - 1e-12:
                    free.append(k)

            def clip(zz):
                zz = zz.copy()
                zz[-2:] = np.clip(zz[-2:], 0.0, 1.0)
                return zz
            cost, z = gn_polish(S.res, z, free, clip=clip)
        if best is None or cost < best['cost']:
            best = {'cost': cost, 'z': z, 'S': S, 'start': st}
        if cost < TOL:
            break
    best['tried'] = tried
    return best


def ray_distances(U):
    P = U.shape[0]
    out = []
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                ov = abs(np.vdot(U[x][:, i], U[y][:, j])) ** 2
                out.append((float(np.sqrt(max(0.0, 1.0 - ov))), (x, i), (y, j)))
    out.sort()
    return out


class Merged:
    """Vector unknowns for merged vertices; equations: unit norm per distinct vector, in-basis
    orthogonality (standard), G-edges; duplicates removed.  State (p, q) as in Search."""

    def __init__(self, P, edges, coinc_pairs, eps, fix_state):
        self.P, self.eps, self.fix_state = P, eps, fix_state
        parent = {(x, i): (x, i) for x in range(P) for i in range(3)}

        def find(a):
            while parent[a] != a:
                a = parent[a]
            return a
        for a, b in coinc_pairs:
            ra, rb = find(tuple(a)), find(tuple(b))
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
        self.rep = {v: find(v) for v in parent}
        reps = sorted(set(self.rep.values()))
        self.idx = {r: k for k, r in enumerate(reps)}
        self.nv = len(reps)
        vid = lambda v: self.idx[self.rep[v]]  # noqa: E731
        norms = sorted(set(range(self.nv)))
        orth = set()
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                a, b = vid((x, i)), vid((x, j))
                if a == b:
                    raise ValueError('merged two vectors of one basis')
                orth.add((min(a, b), max(a, b)))
        gedges = set()
        for (x, i, y, j) in edges:
            a, b = vid((x, i)), vid((y, j))
            if a == b:
                raise ValueError('G-edge between merged vertices (would need a^*Ga = 0)')
            gedges.add((min(a, b), max(a, b)))
        self.norms, self.orth, self.gedges = norms, sorted(orth), sorted(gedges)
        self.n_eq = len(norms) + 2 * len(self.orth) + 2 * len(self.gedges)

    def unpack(self, w):
        V = w[:6 * self.nv].reshape(self.nv, 2, 3)
        V = V[:, 0, :] + 1j * V[:, 1, :]
        return V

    def res(self, w):
        V = self.unpack(w)
        g = (self.fix_state if self.fix_state is not None else state_map(w[-2], w[-1], self.eps)) ** 2
        rn = np.sum(np.abs(V[self.norms]) ** 2, axis=1) - 1.0
        o = np.array(self.orth)
        ro = np.sum(np.conj(V[o[:, 0]]) * V[o[:, 1]], axis=1)
        ge = np.array(self.gedges)
        rg = np.sum(np.conj(V[ge[:, 0]]) * g * V[ge[:, 1]], axis=1)
        return np.concatenate([rn, ro.real, ro.imag, rg.real, rg.imag])

    def pack(self, U, p, q):
        w = np.zeros(6 * self.nv + 2)
        for v, r in self.rep.items():
            if v == r:
                k = self.idx[r]
                vec = U[v[0]][:, v[1]]
                w[6 * k:6 * k + 3] = vec.real
                w[6 * k + 3:6 * k + 6] = vec.imag
        w[-2], w[-1] = p, q
        return w


def analyse(P, edges, best, eps):
    S, z = best['S'], best['z']
    U = S.unitaries(z)
    s = S.state(z)
    unit_def = float(max(np.max(np.abs(U[x].conj().T @ U[x] - np.eye(3))) for x in range(P)))
    rd = ray_distances(U)
    coinc = [(a, b) for d, a, b in rd if d < COINC]
    out = {'cost': best['cost'], 'state_s': s.tolist(), 'triangle_slack': float(s[1] + s[2] - s[0]),
           'twom_slack': float(2 * M_GAME * s[2] - s[0]), 'unitarity_defect': unit_def,
           'min_ray_distance_across_settings': rd[0][0], 'closest_pair': [rd[0][1], rd[0][2]],
           'n_coincident_pairs': len(coinc), 'coincident_pairs': coinc[:12],
           'second_ray_distance_noncoinc': next((d for d, a, b in rd if d >= COINC), None),
           'p': float(z[-2]), 'q': float(z[-1]), 'start': best['start'], 'tried': best['tried']}
    # merged-system regularity
    if best['cost'] < TOL and coinc:
        try:
            p, q = float(z[-2]), float(z[-1])
            p_free = 1e-9 < p < 1 - 1e-9
            q_free = 1e-9 < q < 1 - 1e-9
            Mg = Merged(P, edges, coinc, eps, None)
            w = Mg.pack(U, p, q)
            free = list(range(6 * Mg.nv)) + ([6 * Mg.nv] if p_free else []) + ([6 * Mg.nv + 1] if q_free else [])

            def clip(ww):
                ww = ww.copy()
                ww[-2:] = np.clip(ww[-2:], 0.0, 1.0)
                return ww
            c0 = float(np.sum(Mg.res(w) ** 2))
            c1, w1 = gn_polish(Mg.res, w, free, iters=30, clip=clip)
            J = numjac(Mg.res, w1, free)
            sv = np.linalg.svd(J, compute_uv=False)
            rank = int(np.sum(sv > 1e-9 * sv[0]))
            s_m = state_map(w1[-2], w1[-1], eps)
            Vm = Mg.unpack(w1)
            out['merged'] = {'n_vectors': Mg.nv, 'n_equations': Mg.n_eq, 'n_free_unknowns': len(free),
                             'cost_before': c0, 'cost_after': c1, 'rank': rank,
                             'full_row_rank': rank == Mg.n_eq,
                             'sigma_min_rows': float(sv[min(Mg.n_eq, len(sv)) - 1]),
                             'sigma_max': float(sv[0]),
                             'state_s': s_m.tolist(), 'triangle_slack': float(s_m[1] + s_m[2] - 1.0),
                             'twom_slack': float(2 * M_GAME * s_m[2] - 1.0),
                             'p_free': p_free, 'q_free': q_free,
                             'max_abs_norm_defect': float(np.max(np.abs(np.sum(np.abs(Vm) ** 2, axis=1) - 1)))}
        except ValueError as ex:
            out['merged'] = {'error': str(ex)}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--cores', default='first28', help="'first28', 'all', or comma list of indices")
    ap.add_argument('--part', default='0/1')
    ap.add_argument('--eps', default='1e-3,1e-6')
    ap.add_argument('--starts', type=int, default=40)
    ap.add_argument('--nfev', type=int, default=2500)
    ap.add_argument('--seed', type=int, default=777_000)
    ap.add_argument('--s3min', type=float, default=None,
                    help='DIAGNOSTIC ONLY: lower bound on s3 instead of 1/(2m) (outside the region if < 1/26)')
    ap.add_argument('--fastjac', action='store_true')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    global S3MIN, FASTJAC
    S3MIN = a.s3min
    FASTJAC = a.fastjac
    st = json.load(open(a.state))
    dist = [k for k, inf in enumerate(st['core_info']) if inf['kind'] == 'exact' and not inf['exact_coincident']]
    if a.cores == 'first28':
        sel = dist[:28]
    elif a.cores == 'all':
        sel = dist
    elif a.cores == 'rest':
        sel = dist[28:]
    else:
        sel = [int(t) for t in a.cores.split(',')]
    k, n = map(int, a.part.split('/'))
    sel = sel[k::n]
    epss = [float(t) for t in a.eps.split(',')]
    rows = []
    t0 = time.time()
    for c in sel:
        core = st['cores'][c]
        info = st['core_info'][c]
        used = sorted({u[0] for e in core for u in e})
        ren = {x: t for t, x in enumerate(used)}
        edges = [(ren[e[0][0]], e[0][1], ren[e[1][0]], e[1][1]) for e in core]
        P = len(used)
        row = {'core': c, 'n_edges': len(core), 'settings': P, 'it': info.get('it'),
               'rule': (info.get('certificate') or {}).get('rule'),
               'cert_pair': [(info.get('certificate') or {}).get('a'), (info.get('certificate') or {}).get('b')],
               'settings_map': used, 'attempts': []}
        tc = time.time()
        for eps in epss:
            best = search_core(P, edges, eps, a.starts, a.seed + 1000 * c + int(-np.log10(eps)), a.nfev)
            res = analyse(P, edges, best, eps)
            res['eps'] = eps
            row['attempts'].append(res)
            if best['cost'] < TOL:
                break
        last = row['attempts'][-1]
        row['realized'] = last['cost'] < TOL
        row['eps_realized'] = last['eps'] if row['realized'] else None
        row['time_s'] = time.time() - tc
        rows.append(row)
        print(json.dumps({'core': c, 'realized': row['realized'], 'eps': row['eps_realized'],
                          'cost': last['cost'], 's': last['state_s'], 'slack': last['triangle_slack'],
                          'dmin': last['min_ray_distance_across_settings'],
                          'ncoinc': last['n_coincident_pairs'], 'pair': last['closest_pair'],
                          'merged': {kk: last.get('merged', {}).get(kk) for kk in
                                     ('full_row_rank', 'rank', 'n_equations', 'sigma_min_rows', 'cost_after', 'error')},
                          't': round(row['time_s'], 1)}), flush=True)
        json.dump({'rows': rows, 'args': vars(a), 'elapsed_s': time.time() - t0}, open(a.out, 'w'), indent=1)
    print('done', len(rows), 'realized', sum(r['realized'] for r in rows), 'time', time.time() - t0)


if __name__ == '__main__':
    main()
