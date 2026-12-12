#!/usr/bin/env python3
"""Region-exact realizability test for steered-basis G-adjacency graphs.

Adapted from ../../../nonmax/real3.py (same unknowns and residuals, analytic
Jacobian, here vectorized), but the shared state is restricted EXACTLY to the
region allowed by the two necessary conditions of ../../../followup/README.md:

    Schmidt amplitudes s1 >= s2 >= s3 > 0 (G = diag(s1^2, s2^2, s3^2)) with
        s1 <  s2 + s3          (strict triangle condition)
        s1 <= 2 m s3           (closed conditioning bound, m = |X| + |Y|)

WLOG G is diagonal and ordered (Alice's bases are free unitaries, so a common
permutation of coordinates is absorbed) and s1 = 1 (all residuals of type 'G'
are homogeneous in G).  The closure of the ordered region in the (s2, s3)
plane is the convex quadrilateral

    P00 = (1/2, 1/2)            triangle edge  ^  s2 = s3
    P10 = (1 - 1/2m, 1/2m)      triangle edge  ^  2m edge
    P11 = (1, 1/2m)             2m edge        ^  s2 = 1   (g1 = g2)
    P01 = (1, 1)                maximally entangled state

and the bilinear map Q(u, v) = (1-u)(1-v)P00 + u(1-v)P10 + uvP11 + (1-u)vP01
is a diffeomorphism of the unit square onto it (convex quadrilateral):
    v = 0 : triangle edge s2 + s3 = 1    (strict: excluded)
    u = 1 : 2m edge s3 = 1/(2m)          (closed: allowed)
    v = 1 : s2 = 1, i.e. g1 = g2         (ordering edge only)
    u = 0 : s2 = s3, i.e. g2 = g3        (ordering edge only)
State parameters t = (a, b):  u = sin^2 a  (both u-edges reached at finite a);
    mode 'open'   : v = exp(-b^2) in (0, 1]: the strict triangle edge is only
                    approached as a limit (b -> infinity);
    mode 'closed' : v = sin^2 b in [0, 1]: minimizes over the closure, so the
                    least residual equals the infimum over the (open) region
                    and an active triangle edge is located exactly.
A realization counts only if it lies strictly inside the triangle condition
(slack s2 + s3 - s1 > INTERIOR), whatever the mode.

Rays are NOT required to be distinct (coincident rays across settings are
allowed); describe() reports the least ray distance across settings.

Unknowns: complex vectors (Alice phi_{x,i} = column i of M_x, and optional Bob
'line' vectors c = conj(beta)), and t.  Residuals (sesquilinear):
    'I'  : c_a^* c_b - delta     (orthonormality inside an Alice basis; lines)
    'G'  : phi_a^* G phi_b       (G-adjacency of Alice vectors)
    'L'  : phi_a^* L c_b         (Bob line vector orthogonal to steered state a)
with L = Lambda = diag(sqrt g).
"""
import itertools

import numpy as np
from scipy.optimize import least_squares

TOL = 1e-20        # squared residual counted as an exact realization
INTERIOR = 1e-8    # least triangle slack (s2 + s3 - s1, s1 = 1) for a realization to count
EDGE_TOL = 1e-6    # slack below which a boundary is reported as active
REG = 1e-12        # open mode only: tiny residual REG * b (b = triangle-direction parameter)


def quad(m):
    h = 1.0 / (2.0 * m)
    return (np.array([0.5, 0.5]), np.array([1.0 - h, h]), np.array([1.0, h]), np.array([1.0, 1.0]))


class Region:
    """Exact parametrization of the admissible Schmidt region for a given m."""

    def __init__(self, m, mode='closed'):
        if mode not in ('open', 'closed'):
            raise ValueError(mode)
        self.m = m
        self.mode = mode
        self.P00, self.P10, self.P11, self.P01 = quad(m)

    def uv(self, t):
        a, b = t[0], t[1]
        u = np.sin(a) ** 2
        du = np.sin(2 * a)
        if self.mode == 'closed':
            v = np.sin(b) ** 2
            dv = np.sin(2 * b)
        else:
            v = np.exp(-b * b)
            dv = -2.0 * b * v
        return u, v, du, dv

    def amplitudes(self, u, v):
        s = (1 - u) * (1 - v) * self.P00 + u * (1 - v) * self.P10 + u * v * self.P11 + (1 - u) * v * self.P01
        s_u = (1 - v) * (self.P10 - self.P00) + v * (self.P11 - self.P01)
        s_v = (1 - u) * (self.P01 - self.P00) + u * (self.P11 - self.P10)
        return s, s_u, s_v

    def state(self, t):
        u, v, du, dv = self.uv(t)
        s, s_u, s_v = self.amplitudes(u, v)
        g = np.array([1.0, s[0] ** 2, s[1] ** 2])
        dg = np.zeros((2, 3))
        dg[0, 1:] = 2 * s * s_u * du
        dg[1, 1:] = 2 * s * s_v * dv
        return g, dg

    def params(self, u, v):
        """Inverse parametrization: (u, v) in the unit square -> t (v > 0 in open mode)."""
        a = np.arcsin(np.sqrt(np.clip(u, 0, 1)))
        if self.mode == 'closed':
            b = np.arcsin(np.sqrt(np.clip(v, 0, 1)))
        else:
            b = np.sqrt(-np.log(np.clip(v, 1e-300, 1)))
        return np.array([a, b])

    def random_t(self, rng):
        a = rng.uniform(0, np.pi)
        if self.mode == 'closed':
            b = rng.uniform(0, np.pi)
        else:
            b = np.sqrt(-np.log(rng.uniform(1e-12, 1.0)))   # v uniform in (0, 1]
        return np.array([a, b])

    def info(self, t):
        u, v, _, _ = self.uv(t)
        s, _, _ = self.amplitudes(u, v)
        s2, s3 = float(s[0]), float(s[1])
        tri = s2 + s3 - 1.0
        bnd = s3 - 1.0 / (2 * self.m)
        active = []
        if tri < EDGE_TOL:
            active.append('triangle')
        if bnd < EDGE_TOL:
            active.append('2m')
        if 1.0 - s2 < EDGE_TOL:
            active.append('g1=g2')
        if s2 - s3 < EDGE_TOL:
            active.append('g2=g3')
        g = np.array([1.0, s2 * s2, s3 * s3])
        return {'u': float(u), 'v': float(v), 'amplitudes_s1_1': [1.0, s2, s3],
                'schmidt_probabilities': (g / g.sum()).tolist(),
                'g1/g2': 1.0 / g[1], 'g2/g3': g[1] / g[2], 'g1/g3': 1.0 / g[2],
                's1/s3': 1.0 / s3, 'triangle_slack': tri, 'bound_slack_2m': bnd,
                'active': active}


class Problem:
    """Same residual system as real3.Problem, with the state on the admissible region."""

    def __init__(self, P, edges, m, mode='closed', lines=None, line_alice=(), line_line=()):
        self.P = P
        self.nl = len(lines or [])
        nv = self.nvec = 3 * P + self.nl
        self.n = 6 * nv + 2
        self.region = Region(m, mode)
        pairs = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pairs.append((0, 3 * x + i, 3 * x + j, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in edges:
            pairs.append((1, 3 * x + i, 3 * y + j, 0.0))
        for (x, i), l in line_alice:
            pairs.append((2, 3 * x + i, 3 * P + l, 0.0))
        for l1, l2 in line_line:
            pairs.append((0, 3 * P + l1, 3 * P + l2, 0.0))
        for l in range(self.nl):
            pairs.append((0, 3 * P + l, 3 * P + l, 1.0))
        kind, ia, ib, off = (np.array(c) for c in zip(*pairs))
        self.kind, self.ia, self.ib, self.off = kind.astype(int), ia.astype(int), ib.astype(int), off.astype(float)
        self.nd = self.ia != self.ib
        npairs = len(pairs)
        row_re = np.zeros(npairs, int)
        row_im = np.full(npairs, -1)
        k = 0
        for p in range(npairs):
            row_re[p] = k
            k += 1
            if self.nd[p]:
                row_im[p] = k
                k += 1
        self.row_re, self.row_im_nd = row_re, row_im[self.nd]
        self.mcore = k                      # rows of the actual equations
        if mode == 'open':
            k += 1                          # + REG * b: stops b running off to infinity along flat
        self.mres = k                       #   directions (adds <= REG^2 b^2 ~ 1e-22 for b <= 10)
        self.mpad = max(k, self.n)
        k3 = np.arange(3)
        cols = np.concatenate([3 * self.ia[:, None] + k3, 3 * nv + 3 * self.ia[:, None] + k3,
                               3 * self.ib[:, None] + k3, 3 * nv + 3 * self.ib[:, None] + k3], axis=1)
        self.flat = np.concatenate([(row_re[:, None] * self.n + cols).ravel(),
                                    (self.row_im_nd[:, None] * self.n + cols[self.nd]).ravel()])

    def split(self, z):
        nv = self.nvec
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        g, dg = self.region.state(z[6 * nv:6 * nv + 2])
        return V, g, dg

    def fun(self, z):
        V, g, _ = self.split(z)
        W = np.stack([np.ones(3), g, np.sqrt(g)])[self.kind]
        val = np.einsum('pk,pk,pk->p', V[self.ia].conj(), W, V[self.ib]) - self.off
        r = np.zeros(self.mpad)
        r[self.row_re] = val.real
        r[self.row_im_nd] = val[self.nd].imag
        if self.region.mode == 'open':
            r[self.mcore] = REG * z[6 * self.nvec + 1]
        return r

    def cost(self, z):
        """Squared residual of the equations only (without the open-mode regularizer)."""
        return float(np.sum(self.fun(z)[:self.mcore] ** 2))

    def jac(self, z):
        V, g, dg = self.split(z)
        nv = self.nvec
        A, B = V[self.ia], V[self.ib]
        sg = np.sqrt(g)
        Wt = np.stack([np.ones(3), g, sg])
        dWt = np.stack([np.zeros((2, 3)), dg, dg / (2 * sg)])
        W = Wt[self.kind]
        WB = W * B
        WA = W * A.conj()
        D = np.concatenate([WB, -1j * WB, WA, 1j * WA], axis=1)
        vals = np.concatenate([D.real.ravel(), D[self.nd].imag.ravel()])
        J = np.bincount(self.flat, weights=vals, minlength=self.mpad * self.n).reshape(self.mpad, self.n)
        dval = np.einsum('pk,plk,pk->pl', A.conj(), dWt[self.kind], B)
        J[self.row_re, 6 * nv:6 * nv + 2] = dval.real
        J[self.row_im_nd, 6 * nv:6 * nv + 2] = dval[self.nd].imag
        if self.region.mode == 'open':
            J[self.mcore, 6 * nv + 1] = REG
        return J

    def start(self, rng, t=None):
        V = []
        for _ in range(self.P):
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            V.extend(Q.T)
        for _ in range(self.nl):
            c = rng.normal(size=3) + 1j * rng.normal(size=3)
            V.append(c / np.linalg.norm(c))
        V = np.array(V)
        if t is None:
            t = self.region.random_t(rng)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), np.asarray(t, float)])

    def solve(self, seed=None, max_nfev=3000, z0=None, t=None):
        if z0 is None:
            z0 = self.start(np.random.default_rng(seed), t)
        res = least_squares(self.fun, z0, jac=self.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=max_nfev)
        return self.cost(res.x), res.x, res.nfev

    def state_info(self, z):
        return self.region.info(z[6 * self.nvec:6 * self.nvec + 2])

    def describe(self, z, edges):
        """State, active constraints, residual after exact re-orthonormalization, ray coincidences."""
        V, g, _ = self.split(z)
        out = self.state_info(z)
        out['residual2'] = self.cost(z)
        U = []
        for x in range(self.P):
            W_, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
            U.append(W_ @ Vh)
        out['max_edge_residual_after_polar'] = float(max(
            [abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in edges] or [0.0]))
        out['max_orthonormality_defect'] = float(max(
            np.max(np.abs(V[3 * x:3 * x + 3].conj() @ V[3 * x:3 * x + 3].T - np.eye(3))) for x in range(self.P)))
        dmin, pair = 2.0, None
        for x, y in itertools.combinations(range(self.P), 2):
            for i in range(3):
                for j in range(3):
                    d = 1.0 - abs(np.vdot(U[x][:, i], U[y][:, j])) ** 2
                    if d < dmin:
                        dmin, pair = d, [[x, i], [y, j]]
        out['min_ray_distance_across_settings'] = float(dmin)
        out['closest_rays'] = pair
        # is some Alice setting (numerically) an eigenbasis of G?
        out['eigenbasis_settings'] = [x for x in range(self.P)
                                      if np.max(np.abs(np.abs(U[x]) ** 2 - np.round(np.abs(U[x]) ** 2))) < 1e-6]
        return out


def interior(info):
    return info['triangle_slack'] > INTERIOR


def one_start(args):
    """Worker: (P, edges, m, mode, seed, max_nfev[, extra[, t]]) -> (cost, z, nfev, seed)."""
    P, edges, m, mode, seed, max_nfev = args[:6]
    extra = args[6] if len(args) > 6 else {}
    t = args[7] if len(args) > 7 else None
    pb = Problem(P, edges, m, mode, **(extra or {}))
    try:
        c, z, nf = pb.solve(seed, max_nfev, t=t)
        return c, z, nf, seed
    except Exception:
        return np.inf, None, 0, seed


def polish_one(args):
    """Worker: continue LM from z: (P, edges, m, mode, z, max_nfev[, extra]) -> (cost, z, nfev)."""
    P, edges, m, mode, z, max_nfev = args[:6]
    extra = args[6] if len(args) > 6 else {}
    pb = Problem(P, edges, m, mode, **(extra or {}))
    try:
        c, z2, nf = pb.solve(max_nfev=max_nfev, z0=np.asarray(z, float))
        return c, z2, nf
    except Exception:
        return np.inf, None, 0


def switch_mode(z, nvec, m, src, dst, vmin=1e-12):
    """Map a parameter vector between 'closed' and 'open' modes (same point; v clipped to >= vmin)."""
    z = np.array(z, float)
    t = z[6 * nvec:6 * nvec + 2]
    u, v, _, _ = Region(m, src).uv(t)
    z[6 * nvec:6 * nvec + 2] = Region(m, dst).params(u, max(v, vmin))
    return z


def interior_retry(P, edges, m, z, extra=None, nfev=20000, tol=TOL):
    """A sub-tol point on (or numerically at) the triangle edge: try to move it strictly inside.

    Restart LM from the same vectors with the state pushed inside (several v values, both
    modes).  Returns (cost, z_closed_mode) of an interior realization, or None."""
    extra = extra or {}
    pbc = Problem(P, edges, m, 'closed', **extra)
    nv = pbc.nvec
    u, v, _, _ = pbc.region.uv(z[6 * nv:6 * nv + 2])
    for vv in (1e-6, 1e-4, 1e-2, 0.1, 0.5):
        for mode in ('closed', 'open'):
            pb = Problem(P, edges, m, mode, **extra)
            z0 = np.array(z, float)
            z0[6 * nv:6 * nv + 2] = pb.region.params(u, max(v, vv))
            c, z2, _ = pb.solve(max_nfev=nfev, z0=z0)
            if c < tol and interior(pb.state_info(z2)):
                return c, (z2 if mode == 'closed' else switch_mode(z2, nv, m, 'open', 'closed'))
    return None


def test(edges, P, pool, starts=200, m=15, seed0=0, extra=None, mode='closed', max_nfev=1500,
         polish=4, polish_nfev=20000, tol=TOL, return_all=False):
    """Analogue of real3.test with the state restricted to the admissible region for m.

    Runs `starts` random LM starts (max_nfev each), then continues the best `polish`
    of them for polish_nfev more evaluations.  Returns (ok, best_cost, best_z):
    ok = some start reached squared residual < tol strictly inside the triangle
    condition.  In 'closed' mode a sub-tol point on the triangle edge is re-examined
    in 'open' mode (continuation from a point just inside) before ok is decided.
    With return_all=True a fourth element (list of per-start costs) is returned.
    """
    edges = [tuple(map(tuple, e)) for e in edges]
    extra = extra or {}
    jobs = [(P, edges, m, mode, seed0 + k, max_nfev, extra) for k in range(starts)]
    results = []
    pb = Problem(P, edges, m, mode, **extra)
    for c, z, nf, sd in pool.imap_unordered(one_start, jobs, chunksize=max(1, starts // 64)):
        results.append((c, sd, z))
        if c < tol and z is not None and interior(pb.state_info(z)):
            break                           # an interior realization: done
    results.sort(key=lambda r: r[0])
    best = results[0]
    if best[0] >= tol and polish > 0:
        pj = [(P, edges, m, mode, r[2], polish_nfev, extra) for r in results[:polish] if r[2] is not None]
        for c, z, nf in pool.imap_unordered(polish_one, pj):
            if c < best[0]:
                best = (c, -1, z)
    c, _, z = best
    ok = bool(c < tol and z is not None and interior(pb.state_info(z)))
    if c < tol and z is not None and not ok:
        # sub-tol only at the excluded triangle edge: look for a realization strictly inside
        rr = interior_retry(P, edges, m, z if mode == 'closed' else switch_mode(z, pb.nvec, m, 'open', 'closed'),
                            extra, polish_nfev, tol)
        if rr is not None:
            ok = True
            c, z = rr
            if mode == 'open':
                z = switch_mode(z, pb.nvec, m, 'closed', 'open')
    if return_all:
        return ok, c, z, [r[0] for r in results]
    return ok, c, z


def unpack(z, P, m, mode='closed', nl=0):
    pb = Problem(P, [], m, mode, lines=[0] * nl)
    V, g, _ = pb.split(np.asarray(z, float))
    U = np.array([V[3 * x:3 * x + 3].T for x in range(P)])
    return U, g, V[3 * P:]
