#!/usr/bin/env python3
"""Core exact Z[sqrt(-3)] engine & tiered all-state certifier for Round 5.

Supports:
  - All 22 projective orthonormal bases of E57 (settings 0..21, 3 outcomes each)
  - All 12 four-outcome Titov Hesse POVMs (settings 22..33, 4 outcomes each),
    whose 21 distinct rays are a subset of E57's 57 rays!
  - Precomputed global 57 rays, 57 orthogonal plane bases (as exact integer
    quadratic/bilinear 9-vectors), and 489 global special lines (as exact
    integer 9-vectors) so exact verification in Z[sqrt(-3)] reduces to fast
    9-term integer dot products.
  - Exact Tier 1 (`empty_W`): Farkas single-word dual cuts H_j over Z[sqrt(-3)]
    with -sum_j H_j strictly positive definite (Sylvester).
  - Exact Tier 2 (`clique`): zero-branching (K+1)-word pairwise-incompatible
    clique over all states (using single-word cuts + optional G432 stabilizer
    Voronoi symmetry cuts).
  - Exact Tier 3 (`tree`): disjoint K-partition proof tree (B/F/P nodes) over
    all states, proving min_cover >= K + 1 for ALL shared two-qutrit states
    (pure or mixed, incl. rank-deficient marginals) and ALL arbitrary finite
    complex opposing POVMs.
  - Rigorous Farley CG pricing wrapper fixing Round 4 AUDIT.md minor note
    (`0 < mu <= 1e-9` truncated BEFORE computing `sum(mu)` so `sum(mu_kept)/U`
    has zero truncation gap).
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
if R4 not in sys.path:
    sys.path.insert(0, R4)
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402

SQRT3 = math.sqrt(3.0)
ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
DW9 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0])
SOLVED = {"Solved", "AlmostSolved"}
INFEAS = {"PrimalInfeasible", "AlmostPrimalInfeasible"}


# ---- Exact arithmetic in Z[sqrt(-3)]: (a, b) <-> a + b * sqrt(-3) ----
def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z_mul(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def z_cj(x):
    return (x[0], -x[1])


def z_norm2(x):
    return x[0]*x[0] + 3*x[1]*x[1]


def v_conj(v):
    return (z_cj(v[0]), z_cj(v[1]), z_cj(v[2]))


def v_dot(u, v):
    return z_add(z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])), z_mul(z_cj(u[2]), v[2]))


def v_cross(u, v):
    return (
        z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1])),
        z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2])),
        z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0])),
    )


def v_parallel(u, v):
    return v_cross(u, v) == (ZERO, ZERO, ZERO)


def v_gcd_reduce(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        return tuple((a // g, b // g) for a, b in v)
    return v


def v_to_complex(v):
    c = np.array([a + b * 1j * SQRT3 for a, b in v], dtype=complex)
    return c / np.linalg.norm(c)


def quad_vec9(u):
    """Return 9 ints q such that u^dag H u == sum(q[k]*hi[k]) for hi in Z^9,
    where hi = [h00, h11, h22, x01, y01, x02, y02, x12, y12], H_ij = x_ij + y_ij*sqrt(-3)."""
    p01 = z_mul(z_cj(u[0]), u[1])
    p02 = z_mul(z_cj(u[0]), u[2])
    p12 = z_mul(z_cj(u[1]), u[2])
    return (
        z_norm2(u[0]), z_norm2(u[1]), z_norm2(u[2]),
        2 * p01[0], -6 * p01[1],
        2 * p02[0], -6 * p02[1],
        2 * p12[0], -6 * p12[1],
    )


def bilin_vecs9(u, v):
    """Return (qr, qi) of 9 ints each such that u^dag H v == (qr.hi) + (qi.hi)*sqrt(-3)."""
    d0 = z_mul(z_cj(u[0]), v[0])
    d1 = z_mul(z_cj(u[1]), v[1])
    d2 = z_mul(z_cj(u[2]), v[2])
    a01, b01 = z_mul(z_cj(u[0]), v[1]), z_mul(z_cj(u[1]), v[0])
    a02, b02 = z_mul(z_cj(u[0]), v[2]), z_mul(z_cj(u[2]), v[0])
    a12, b12 = z_mul(z_cj(u[1]), v[2]), z_mul(z_cj(u[2]), v[1])
    # x_ij*(a + b) + y_ij*sqrt(-3)*(a - b)
    # sqrt(-3)*(p + q*sqrt(-3)) = -3*q + p*sqrt(-3)
    qr = (
        d0[0], d1[0], d2[0],
        a01[0] + b01[0], -3 * (a01[1] - b01[1]),
        a02[0] + b02[0], -3 * (a02[1] - b02[1]),
        a12[0] + b12[0], -3 * (a12[1] - b12[1]),
    )
    qi = (
        d0[1], d1[1], d2[1],
        a01[1] + b01[1], a01[0] - b01[0],
        a02[1] + b02[1], a02[0] - b02[0],
        a12[1] + b12[1], a12[0] - b12[0],
    )
    return qr, qi


def dot9(q, h):
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2]
            + q[3]*h[3] + q[4]*h[4] + q[5]*h[5]
            + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane_fast(pinfo, h):
    """pinfo = (qu, qv, qr, qi, gram_f)."""
    qu, qv, qr, qi = pinfo[0], pinfo[1], pinfo[2], pinfo[3]
    a = dot9(qu, h)
    if a < 0:
        return False
    b = dot9(qv, h)
    if b < 0:
        return False
    cr = dot9(qr, h)
    ci = dot9(qi, h)
    return a * b >= cr * cr + 3 * ci * ci


def is_pd_z9(hi):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    if h00 <= 0:
        return False
    n01 = x01*x01 + 3*y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + 3*y02*y02
    n12 = x12*x12 + 3*y12*y12
    pr = x01*x12 - 3*y01*y12
    pi = x01*y12 + y01*x12
    cross_re = pr*x02 + 3*pi*y02
    det = h00*h11*h22 + 2*cross_re - h00*n12 - h11*n02 - h22*n01
    return det > 0


def hi_gcd_reduce(hi):
    g = 0
    for x in hi:
        g = math.gcd(g, abs(x))
    return [x // g for x in hi] if g > 1 else list(hi)


def hi_to_float9(hi):
    return np.array([
        hi[0], hi[1], hi[2],
        hi[3], hi[4] * SQRT3,
        hi[5], hi[6] * SQRT3,
        hi[7], hi[8] * SQRT3,
    ], dtype=float)


def hi_min_eig(hi):
    return float(np.linalg.eigvalsh(E.hmat9(hi_to_float9(hi)))[0])


# ---- Global E57 + Titov 12 Hesse POVMs ----
class GlobalE57:
    def __init__(self):
        z0 = (0, 0)
        units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
        def zm(x, y):
            a, b = x; c, d = y
            return (a*c - b*d, a*d + b*c - b*d)
        def zc(v):
            best = None
            for u in units:
                w = (zm(u, v[0]), zm(u, v[1]), zm(u, v[2]))
                k = 0 if w[0] != z0 else (1 if w[1] != z0 else 2)
                key = (w[k], w)
                if best is None or key > best[0]:
                    best = (key, w)
            return best[1]
        lib = {}
        for v in itertools.product((z0,) + units, repeat=3):
            if v != (z0, z0, z0):
                lib[zc(v)] = True
        self.rays_z = [tuple((2*a - b, b) for a, b in r) for r in lib]
        self.rays_c = [v_to_complex(r) for r in self.rays_z]
        self.Pmat9 = [E.block_matrix9(E.plane_basis_c(r)) for r in self.rays_c]
        assert len(self.rays_z) == 57

        self.bases = [
            (i, j, k)
            for i in range(57)
            for j in range(i + 1, 57) if v_dot(self.rays_z[i], self.rays_z[j]) == ZERO
            for k in range(j + 1, 57)
            if v_dot(self.rays_z[i], self.rays_z[k]) == ZERO and v_dot(self.rays_z[j], self.rays_z[k]) == ZERO
        ]
        assert len(self.bases) == 22

        # Plane bases for all 57 rays
        axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
        self.planes = []
        self.plane_info = []
        for r in self.rays_z:
            cands = [v_gcd_reduce(v_conj(v_cross(r, ax))) for ax in axes]
            u, v = next((u, v) for u, v in itertools.combinations(cands, 2) if not v_parallel(u, v))
            self.planes.append((u, v))
            qu = quad_vec9(u)
            qv = quad_vec9(v)
            qr, qi = bilin_vecs9(u, v)
            # Exact Gram matrix float inverse sqrt for fast shift estimate
            gu = v_dot(u, u)[0]; gv = v_dot(v, v)[0]; gc = v_dot(u, v)
            gram = np.array([[gu, gc[0] + gc[1]*1j*SQRT3],
                             [gc[0] - gc[1]*1j*SQRT3, gv]], dtype=complex)
            self.plane_info.append((qu, qv, qr, qi, gram))

        # Global 489 special lines
        self.lines_z = []
        self.lines_q9 = []
        self.lines_n2 = []
        self.lines_c = []
        self.lines_h9 = []
        self.lines_inc = []  # 57-bit mask of incident rays
        for i in range(57):
            ri = self.rays_z[i]
            for j in range(i + 1, 57):
                u = v_gcd_reduce(v_conj(v_cross(ri, self.rays_z[j])))
                if not any(v_parallel(u, prev) for prev in self.lines_z):
                    self.lines_z.append(u)
                    q9 = quad_vec9(u)
                    self.lines_q9.append(q9)
                    self.lines_n2.append(q9[0] + q9[1] + q9[2])
                    uc = v_to_complex(u)
                    self.lines_c.append(uc)
                    self.lines_h9.append(E.hvec9(np.outer(uc, uc.conj())))
                    bm = 0
                    for k, rk in enumerate(self.rays_z):
                        if v_dot(u, rk) == ZERO:
                            bm |= 1 << k
                    self.lines_inc.append(bm)
        assert len(self.lines_z) == 489

        # Titov's 12 four-outcome Hesse POVMs inside E57!
        # Hesse 12 lines: 3 axes + (1, w^j, w^(b-j)) for b,j in {0,1,2}
        w_roots = ((2, 0), (-1, 1), (-1, -1))  # 2*1, 2*w, 2*w^2
        hesse_lines_z = [
            ((2, 0), ZERO, ZERO),
            (ZERO, (2, 0), ZERO),
            (ZERO, ZERO, (2, 0)),
        ]
        for b in range(3):
            for j in range(3):
                hesse_lines_z.append(((2, 0), w_roots[j], w_roots[(b - j) % 3]))
        sic_z = []
        for i in range(3):
            for j in range(i + 1, 3):
                for k in range(3):
                    vec = [ZERO, ZERO, ZERO]
                    vec[i] = (2, 0)
                    vec[j] = (-w_roots[k][0], -w_roots[k][1])
                    sic_z.append(tuple(vec))
        self.hesse_line_ridx = [self.find_ray(v) for v in hesse_lines_z]
        self.sic_ridx = [self.find_ray(v) for v in sic_z]
        self.titov_povms = []
        for ly in self.hesse_line_ridx:
            ps = [p for p in self.sic_ridx if v_dot(self.rays_z[ly], self.rays_z[p]) == ZERO]
            assert len(ps) == 3
            self.titov_povms.append((ly, ps[0], ps[1], ps[2]))
        assert len(self.titov_povms) == 12
        # Verify exact POVM completeness sum w_a |a><a| = I_3
        for tp in self.titov_povms:
            M = np.zeros((3, 3), dtype=complex)
            for oi, ri in enumerate(tp):
                w = 1.0 if oi == 0 else (2.0 / 3.0)
                rv = self.rays_c[ri]
                M += w * np.outer(rv, rv.conj())
            assert np.max(np.abs(M - np.eye(3))) < 1e-13

        # G432 acting on the 22 bases (and 57 rays)
        self.g432_specs = []
        self.g432_bperms = []
        self.g432_rperms = []
        bmap = {frozenset(b): bi for bi, b in enumerate(self.bases)}
        for perm in itertools.permutations(range(3)):
            for ai, a in enumerate(TWO_ZETA):
                for bi, b in enumerate(TWO_ZETA):
                    diag = ((2, 0), a, b)
                    for cjf in (False, True):
                        rp = tuple(
                            self.find_ray(tuple(z_mul(diag[perm[j]], z_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                            for r in self.rays_z
                        )
                        bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in self.bases)
                        self.g432_specs.append((list(perm), ai, bi, cjf))
                        self.g432_rperms.append(rp)
                        self.g432_bperms.append(bp)
        assert len(set(self.g432_bperms)) == 432

    def find_ray(self, v):
        for k, r in enumerate(self.rays_z):
            if v_parallel(v, r):
                return k
        raise ValueError(f"ray not in E57: {v}")

    def local_lines(self, used_rays):
        """Return global indices of special lines incident to >= 2 rays in used_rays."""
        umask = 0
        for r in used_rays:
            umask |= 1 << r
        out = []
        for gi, inc in enumerate(self.lines_inc):
            if (inc & umask).bit_count() >= 2:
                out.append(gi)
        return out

    def round_H_z9(self, hv, line_gidxs, plane_ridxs, scales=(128, 1024, 8192, 65536, 524288)):
        """Round float Hermitian 9-vector hv to exact Z[sqrt(-3)]^9 nonnegative on
        every line in line_gidxs and PSD on every plane in plane_ridxs, using
        minimal diagonal bump."""
        nrm = float(np.max(np.abs(hv)))
        if nrm < 1e-15:
            return None
        hn = hv / nrm
        for S in scales:
            hi = [
                int(round(S * hn[0])),
                int(round(S * hn[1])),
                int(round(S * hn[2])),
                int(round(S * hn[3])),
                int(round(S * hn[4] / SQRT3)),
                int(round(S * hn[5])),
                int(round(S * hn[6] / SQRT3)),
                int(round(S * hn[7])),
                int(round(S * hn[8] / SQRT3)),
            ]
            bump = 0
            for gi in line_gidxs:
                val = dot9(self.lines_q9[gi], hi)
                if val < 0:
                    n2 = self.lines_n2[gi]
                    need = (-val + n2 - 1) // n2
                    if need > bump:
                        bump = need
            if bump:
                hi[0] += bump; hi[1] += bump; hi[2] += bump
            # Plane PSD check with minimal bump
            for ri in plane_ridxs:
                pi = self.plane_info[ri]
                if not psd_plane_fast(pi, hi):
                    qu, qv, qr, qi, gram = pi
                    a = float(dot9(qu, hi)); b = float(dot9(qv, hi))
                    cr = float(dot9(qr, hi)); ci = float(dot9(qi, hi))
                    H2 = np.array([[a, cr + ci*1j*SQRT3], [cr - ci*1j*SQRT3, b]], dtype=complex)
                    # Solve generalized min eig of (H2, gram): eig(L^-1 H2 L^-dag)
                    L = np.linalg.cholesky(gram)
                    Li = np.linalg.inv(L)
                    me = float(np.linalg.eigvalsh(Li @ H2 @ Li.conj().T)[0])
                    if me < 0:
                        db = max(1, int(math.ceil(-me)))
                        hi[0] += db; hi[1] += db; hi[2] += db
                    while not psd_plane_fast(pi, hi):
                        hi[0] += 1; hi[1] += 1; hi[2] += 1
            # Confirm bump didn't destroy the scale (bump < 0.08 * S)
            # Re-verify lines (bumping +I only increases quad!) and planes
            return hi_gcd_reduce(hi)
        return None


def round_H_with_margin(G57, hv, line_gidxs, plane_ridxs, max_rel_bump=0.04,
                        scales=(64, 256, 2048, 16384, 131072, 1048576)):
    """Round hv to exact Z[sqrt(-3)]^9 trying small scales first so coefficients stay tiny,
    stopping once diagonal bump is <= max_rel_bump * S."""
    nrm = float(np.max(np.abs(hv)))
    if nrm < 1e-15:
        return None
    hn = hv / nrm
    for S in scales:
        hi = [
            int(round(S * hn[0])),
            int(round(S * hn[1])),
            int(round(S * hn[2])),
            int(round(S * hn[3])),
            int(round(S * hn[4] / SQRT3)),
            int(round(S * hn[5])),
            int(round(S * hn[6] / SQRT3)),
            int(round(S * hn[7])),
            int(round(S * hn[8] / SQRT3)),
        ]
        tot_bump = 0
        for gi in line_gidxs:
            val = dot9(G57.lines_q9[gi], hi)
            if val < 0:
                n2 = G57.lines_n2[gi]
                need = (-val + n2 - 1) // n2
                if need > tot_bump:
                    tot_bump = need
        if tot_bump:
            hi[0] += tot_bump; hi[1] += tot_bump; hi[2] += tot_bump
        for ri in plane_ridxs:
            pi = G57.plane_info[ri]
            if not psd_plane_fast(pi, hi):
                qu, qv, qr, qi, gram = pi
                a = float(dot9(qu, hi)); b = float(dot9(qv, hi))
                cr = float(dot9(qr, hi)); ci = float(dot9(qi, hi))
                H2 = np.array([[a, cr + ci*1j*SQRT3], [cr - ci*1j*SQRT3, b]], dtype=complex)
                L = np.linalg.cholesky(gram)
                Li = np.linalg.inv(L)
                me = float(np.linalg.eigvalsh(Li @ H2 @ Li.conj().T)[0])
                db = max(1, int(math.ceil(-me))) if me < 0 else 1
                hi[0] += db; hi[1] += db; hi[2] += db; tot_bump += db
                while not psd_plane_fast(pi, hi):
                    hi[0] += 1; hi[1] += 1; hi[2] += 1; tot_bump += 1
        if tot_bump <= max_rel_bump * S:
            return hi_gcd_reduce(hi)
    return None


def _build_W_socp(G57, word_grays_list):
    """Build Clarabel sparse SOCP for G in cap_w K(w), Tr(G) = 1 (9-dim Hermitian)."""
    d, sd = 9, 4
    tot_blk = sum(len(rs) for rs in word_grays_list)
    nvar = d + sd * tot_blk
    rows, cols, vals, b = [], [], [], []
    r = 0
    for k in range(3):
        rows.append(r); cols.append(k); vals.append(1.0)
    b.append(1.0); r += 1
    wrow0 = r
    blk = 0
    for rs in word_grays_list:
        for gri in rs:
            Bm = G57.Pmat9[gri]
            c0 = d + sd * blk
            nz_i, nz_j = np.nonzero(Bm)
            for i, j in zip(nz_i, nz_j):
                rows.append(r + int(i)); cols.append(c0 + int(j)); vals.append(float(Bm[i, j]))
            blk += 1
        for i in range(d):
            rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
        r += d
    cones = [clarabel.ZeroConeT(r)]
    for bi in range(tot_blk):
        c0 = d + sd * bi
        for j in range(sd):
            rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
        r += sd
        cones.append(clarabel.SecondOrderConeT(sd))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    P = sp.csc_matrix((nvar, nvar))
    return P, A, np.array(b), cones, wrow0, nvar


def combine_cuts_to_pd(cut_his, scales=(256, 4096, 65536, 1048576)):
    """Given exact cuts H_j in Z^9, try to find positive integers c_j > 0 on a
    subset so that M = -sum c_j H_j is strictly PD (exact Sylvester)."""
    nc = len(cut_his)
    if nc == 0:
        return None
    Hf = np.array([hi_to_float9(h) for h in cut_his], dtype=float)
    # Maximize t s.t. -sum c_j H_j - t I >= 0, c_j >= 0, sum c_j = 1
    # Variables: c (nc), t (1), s_psd (6? no, 3x3 Hermitian PSD -> 6x6 real sym PSD via Clarabel PSDTriangleConeT)
    # Even simpler: solve dual feasibility with 3x3 Hermitian PSD encoded as 6x6 real symmetric block [[Re, -Im],[Im, Re]]
    # Actually Clarabel PSDTriangleConeT(6) has 21 entries — tiny!
    nvar = nc + 1
    rows, cols, vals, b = [], [], [], []
    # sum c_j = 1
    for j in range(nc):
        rows.append(0); cols.append(j); vals.append(1.0)
    b.append(1.0)
    r = 1
    cones = [clarabel.ZeroConeT(1)]
    # c_j >= 0  <=> -c_j + s = 0, s >= 0
    for j in range(nc):
        rows.append(r + j); cols.append(j); vals.append(-1.0); b.append(0.0)
    r += nc
    cones.append(clarabel.NonnegativeConeT(nc))
    # M = -sum c_j H_j - t I >= 0 encoded in 6x6 real sym: S = [[Re M, -Im M], [Im M, Re M]] in PSD(6)
    # A x + s = b => s = -A x, so A encodes +sum c_j H_j + t I
    s2 = math.sqrt(2.0)
    tri_idx = []
    for col_i in range(6):
        for row_i in range(col_i + 1):
            tri_idx.append((row_i, col_i))
    def h9_to_6x6_tri(v):
        # v = [h00, h11, h22, r01, i01, r02, i02, r12, i12]
        R = np.array([[v[0], v[3], v[5]], [v[3], v[1], v[7]], [v[5], v[7], v[2]]])
        I = np.array([[0.0, v[4], v[6]], [-v[4], 0.0, v[8]], [-v[6], -v[8], 0.0]])
        B = np.block([[R, -I], [I, R]])
        return np.array([B[ri, ci] * (1.0 if ri == ci else s2) for ri, ci in tri_idx])
    Htri = np.array([h9_to_6x6_tri(Hf[j]) for j in range(nc)])
    Itri = h9_to_6x6_tri([1, 1, 1, 0, 0, 0, 0, 0, 0])
    for ti in range(21):
        for j in range(nc):
            v = Htri[j, ti]
            if v != 0.0:
                rows.append(r + ti); cols.append(j); vals.append(float(v))
        if Itri[ti] != 0.0:
            rows.append(r + ti); cols.append(nc); vals.append(float(Itri[ti]))
        b.append(0.0)
    r += 21
    cones.append(clarabel.PSDTriangleConeT(6))
    q = np.zeros(nvar); q[nc] = -1.0
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q,
                                 sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                                 np.array(b), cones, st).solve()
    if str(sol.status).split(".")[-1] not in SOLVED:
        return None
    tval = float(sol.x[nc])
    if tval <= 1e-9:
        return None
    cf = np.maximum(0.0, np.array(sol.x[:nc]))
    cmax = float(cf.max())
    if cmax <= 0:
        return None
    for S in scales:
        pairs = []
        M = [0] * 9
        for j in range(nc):
            cj = int(round(S * cf[j] / cmax))
            if cj > 0:
                pairs.append((j, cj))
                hj = cut_his[j]
                for k in range(9):
                    M[k] -= cj * hj[k]
        if pairs and is_pd_z9(M):
            g = 0
            for _, cj in pairs:
                g = math.gcd(g, cj)
            if g > 1:
                pairs = [(j, cj // g) for j, cj in pairs]
            return pairs
    return None


def certify_empty_W(G57, settings_grays, MC, max_rounds=45, batch_add=14, init_words=None, time_cap=None):
    """Attempt exact Tier 1 W = empty certificate over Z[sqrt(-3)].
    Returns (cert_dict_or_None, active_word_indices, feasible_G_or_None)."""
    t_start = time.time()
    def rmask_to_grays(rm):
        return [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]

    if init_words is None:
        order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        active = list(order[:min(24, MC.nw)])
    else:
        active = list(init_words)
    aset = set(active)

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    scan_off = 0
    nw = MC.nw
    last_G = None
    for rnd in range(max_rounds):
        if time_cap is not None and time.time() - t_start > time_cap:
            return None, active, last_G
        wgr = [rmask_to_grays(MC.rset_masks[wi]) for wi in active]
        P, A, bvec, cones, wrow0, nvar = _build_W_socp(G57, wgr)
        sol = clarabel.DefaultSolver(P, np.zeros(nvar), A, bvec, cones, st).solve()
        status = str(sol.status).split(".")[-1]
        if status in INFEAS:
            # Extract Farkas dual z!
            z = np.array(sol.z[wrow0:wrow0 + 9 * len(active)]).reshape(len(active), 9)
            cand_w = []
            cand_h = []
            for qi, wi in enumerate(active):
                zq = z[qi]
                if np.linalg.norm(zq) < 1e-7:
                    continue
                hv = zq / DW9
                rs = wgr[qi]
                hi = round_H_with_margin(G57, hv, (), rs, max_rel_bump=0.05)
                if hi is None or hi_min_eig(hi) >= -1e-9:
                    hi2 = round_H_with_margin(G57, -hv, (), rs, max_rel_bump=0.05)
                    if hi2 is not None and hi_min_eig(hi2) < -1e-9:
                        hi = hi2
                if hi is None or hi_min_eig(hi) >= -1e-9:
                    continue
                cand_w.append(list(MC.rep_word(wi)))
                cand_h.append(hi)
            pairs = combine_cuts_to_pd(cand_h)
            if pairs is None and len(cand_h) > 0:
                cand_w, cand_h = [], []
                for qi, wi in enumerate(active):
                    zq = z[qi]
                    if np.linalg.norm(zq) < 1e-9:
                        continue
                    hv = zq / DW9
                    rs = wgr[qi]
                    hi = round_H_with_margin(G57, hv, (), rs, max_rel_bump=0.002,
                                             scales=(4096, 65536, 1048576, 16777216))
                    if hi is None or hi_min_eig(hi) >= -1e-9:
                        hi = round_H_with_margin(G57, -hv, (), rs, max_rel_bump=0.002,
                                                 scales=(4096, 65536, 1048576, 16777216))
                    if hi is not None and hi_min_eig(hi) < -1e-9:
                        cand_w.append(list(MC.rep_word(wi)))
                        cand_h.append(hi)
                pairs = combine_cuts_to_pd(cand_h)
            if pairs is not None:
                cuts_out = []
                M = [0] * 9
                for j, cj in pairs:
                    hs = [cj * x for x in cand_h[j]]
                    w = cand_w[j]
                    for si, oi in enumerate(w):
                        assert psd_plane_fast(G57.plane_info[settings_grays[si][oi]], hs)
                    cuts_out.append([w, hs])
                    for k in range(9):
                        M[k] -= hs[k]
                assert is_pd_z9(M)
                return {"type": "empty_W", "cuts": cuts_out}, active, None
            return None, active, None
        if status not in SOLVED:
            return None, active, last_G
        G = E.hmat9(np.array(sol.x[:9]))
        last_G = G
        cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
        viol = []
        for off in range(nw):
            wi = (scan_off + off) % nw
            if wi not in aset and not cone.in_K(MC.rset_masks[wi]):
                viol.append(wi)
                if len(viol) >= batch_add:
                    scan_off = (wi + 1) % nw
                    break
        if not viol:
            return None, active, G
        for wi in viol:
            active.append(wi)
            aset.add(wi)
    return None, active, last_G


def harvest_W_cuts_z9(G57, settings_grays, MC, active, n_rand=14, seed=2026):
    """Harvest exact Z[sqrt(-3)]^9 single-word cuts bounding W(MC) from active words."""
    wgr = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
    P, A, bvec, cones, wrow0, nvar = _build_W_socp(G57, wgr)

    basis_D = [
        np.diag([1.0, -1.0, 0.0]),
        np.diag([1.0, 0.0, -1.0]),
        np.diag([0.0, 1.0, -1.0]),
        np.diag([2.0, -1.0, -1.0]),
        np.diag([-1.0, 2.0, -1.0]),
        np.diag([-1.0, -1.0, 2.0]),
    ]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        Mr = np.zeros((3, 3), dtype=complex); Mr[i, j] = Mr[j, i] = 1.0
        Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
        basis_D.append(Mr); basis_D.append(Mi)
    dirs = []
    for D in basis_D:
        dirs.append(D); dirs.append(-D)
    rng = np.random.default_rng(seed)
    for _ in range(n_rand):
        M = E.hmat9(rng.normal(size=9))
        M -= np.trace(M) / 3.0 * np.eye(3)
        dirs.append(M)

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    cuts = []
    seen = set()
    for D in dirs:
        q = np.zeros(nvar)
        q[:9] = -(DW9 * E.hvec9(D))
        sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
        if str(sol.status).split(".")[-1] not in SOLVED:
            continue
        z = np.array(sol.z[wrow0:wrow0 + 9 * len(active)]).reshape(len(active), 9)
        for qi, wi in enumerate(active):
            zq = z[qi]
            if np.linalg.norm(zq) < 3e-3:
                continue
            hv = zq / DW9
            rs = wgr[qi]
            hi = round_H_with_margin(G57, hv, (), rs, max_rel_bump=0.03)
            if hi is None or hi_min_eig(hi) >= -1e-9:
                hi = round_H_with_margin(G57, -hv, (), rs, max_rel_bump=0.03)
            if hi is None or hi_min_eig(hi) >= -1e-9:
                continue
            key = tuple(hi)
            if key in seen:
                continue
            seen.add(key)
            w = list(MC.rep_word(wi))
            cuts.append([w, hi])
    return cuts


class AllStateE57Certifier:
    """Fast Clarabel SOCP primal-feasibility + dual rounding engine for E57 / Titov
    over exact Z[sqrt(-3)].

    Given k generator masks (E_1, ..., E_k) (local bitmasks: bits 0..nl-1 are local
    special lines, bits nl..nl+nr-1 are local ray planes), checks whether there exists
    nonzero G in cap_r C(E_r) satisfying Tr(L_j G) >= 0 for all harvested single-word
    cuts L_j (and optional symmetry cuts). If infeasible, rounds Farkas duals to exact
    H_r in C(E_r)* (Z^9) and positive integers c_j > 0 with
      M = -(sum_r H_r + sum_j c_j L_j) strictly PD (exact Sylvester).
    """

    def __init__(self, G57, used_rays, loc_line_gidxs, cuts, sym_cuts=()):
        self.G57 = G57
        self.used_rays = list(used_rays)
        self.nr = len(used_rays)
        self.loc_lines = list(loc_line_gidxs)
        self.nl = len(loc_line_gidxs)
        self.ng = self.nl + self.nr
        self.cuts = list(cuts)          # list of [word, H9]
        self.sym_cuts = list(sym_cuts)  # list of [g_idx, H9] (optional)
        self.all_cut_his = [c[1] for c in self.cuts] + [s[1] for s in self.sym_cuts]
        self.nc = len(self.all_cut_his)
        self._rebuild_cut_f()
        self.Lvec = [G57.lines_h9[gi] for gi in self.loc_lines]
        self.Pmat = [G57.Pmat9[ri] for ri in self.used_rays]
        self.cache = {}       # tuple(sorted(masks)) -> (feas_bool, G_or_None, cert_or_None)
        self.prunes = []      # list of {"masks": [...], "Hs": [...], "cuts": [[ci, c], ...]}
        self.prune_map = {}   # tuple(masks) -> pid
        self.st = clarabel.DefaultSettings()
        self.st.verbose = False
        self.st.max_iter = 180
        self.st.tol_gap_abs = 1e-10
        self.st.tol_gap_rel = 1e-10
        self.st.tol_feas = 1e-10
        self.nsolve = 0

    def _rebuild_cut_f(self):
        if not self.nc:
            self.cut_f = np.zeros((0, 9), dtype=float)
            self.cut_scale = np.ones(0, dtype=float)
            return
        raw = np.array([DW9 * hi_to_float9(h) for h in self.all_cut_his], dtype=float)
        sc = np.maximum(np.linalg.norm(raw, axis=1), 1.0)
        self.cut_scale = sc
        self.cut_f = raw / sc[:, None]

    def add_cut(self, word, hi):
        self.cuts.append([word, hi])
        self.all_cut_his = [c[1] for c in self.cuts] + [s[1] for s in self.sym_cuts]
        self.nc = len(self.all_cut_his)
        self._rebuild_cut_f()
        # Invalidate feasible cache entries that violate the new cut
        cf = DW9 * hi_to_float9(hi)
        to_del = []
        for k, (feas, G, _) in self.cache.items():
            if feas and G is not None and float(np.dot(cf, E.hvec9(G))) < -1e-9:
                to_del.append(k)
        for k in to_del:
            del self.cache[k]

    def _mask_lists(self, mk):
        ls, ps = [], []
        x = mk & ((1 << self.nl) - 1)
        while x:
            lb = x & -x
            ls.append(lb.bit_length() - 1)
            x ^= lb
        x = mk >> self.nl
        while x:
            lb = x & -x
            ps.append(lb.bit_length() - 1)
            x ^= lb
        return ls, ps

    def solve_tuple(self, masks, need_cert=True):
        """Return (feasible, G_or_None, pid_or_None). Caches by sorted tuple."""
        key = tuple(sorted(masks))
        if key in self.cache:
            feas, G, pid = self.cache[key]
            if feas or (not need_cert) or pid is not None:
                return feas, G, pid

        # Quick check: empty mask immediately infeasible with H = -I
        for m in key:
            if m == 0:
                if need_cert:
                    pid = self._register_prune([0], [[-1, -1, -1, 0, 0, 0, 0, 0, 0]], [])
                    self.cache[key] = (False, None, pid)
                    return False, None, pid
                self.cache[key] = (False, None, None)
                return False, None, None

        self.nsolve += 1
        d, sd = 9, 4
        k = len(key)
        bin_ls, bin_ps = [], []
        tot_l = tot_p = 0
        for mk in key:
            ls, ps = self._mask_lists(mk)
            bin_ls.append(ls); bin_ps.append(ps)
            tot_l += len(ls); tot_p += len(ps)

        nvar = d + tot_l + sd * tot_p
        rows, cols, vals, b = [], [], [], []
        r = 0
        # Tr(G) = 1
        for i in range(3):
            rows.append(r); cols.append(i); vals.append(1.0)
        b.append(1.0); r += 1
        brow0 = r
        l_off = d
        p_off = d + tot_l
        for bi in range(k):
            for li in bin_ls[bi]:
                lv = self.Lvec[li]
                for i in range(d):
                    v = lv[i]
                    if v != 0.0:
                        rows.append(r + i); cols.append(l_off); vals.append(float(v))
                l_off += 1
            for pi in bin_ps[bi]:
                Bm = self.Pmat[pi]
                nz_i, nz_j = np.nonzero(Bm)
                for i, j in zip(nz_i, nz_j):
                    rows.append(r + int(i)); cols.append(p_off + int(j)); vals.append(float(Bm[i, j]))
                p_off += sd
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]
        # Nonnegative lambdas + cut inequalities (-cut_f . g + s = 0, s >= 0)
        crow0 = r + tot_l
        for li in range(tot_l):
            rows.append(r + li); cols.append(d + li); vals.append(-1.0); b.append(0.0)
        r += tot_l
        for ci in range(self.nc):
            cf = self.cut_f[ci]
            for i in range(d):
                v = cf[i]
                if v != 0.0:
                    rows.append(r + ci); cols.append(i); vals.append(float(-v))
            b.append(0.0)
        r += self.nc
        if tot_l + self.nc > 0:
            cones.append(clarabel.NonnegativeConeT(tot_l + self.nc))
        p_off = d + tot_l
        for _ in range(tot_p):
            for j in range(sd):
                rows.append(r + j); cols.append(p_off + j); vals.append(-1.0); b.append(0.0)
            r += sd
            p_off += sd
            cones.append(clarabel.SecondOrderConeT(sd))

        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, self.st
        ).solve()
        status = str(sol.status).split(".")[-1]
        if status in SOLVED:
            G = E.hmat9(np.array(sol.x[:9]))
            self.cache[key] = (True, G, None)
            return True, G, None
        if status not in INFEAS:
            # Conservative: treat numerical trouble as feasible
            return True, None, None
        if not need_cert:
            self.cache[key] = (False, None, None)
            return False, None, None

        # Extract exact integer Farkas certificate:
        # In Clarabel Farkas ray: A^T z = 0, b^T z < 0, z in K*
        # ZeroCone row 0 (Tr G = 1) has z[0] < 0;
        # ZeroCone rows brow0.. (sum gen - G = 0): z_b in R^9 -> H_b = z_b / DW9 in C(E_b)*
        # Wait: check sign directly against generators!
        zb = np.array(sol.z[brow0:brow0 + d * k]).reshape(k, d)
        zc = np.array(sol.z[crow0:crow0 + self.nc]) if self.nc else np.zeros(0)
        # Active-bin sign: A^T z = 0 on lambda gives lv . z_b - z_lam = 0 => lv . z_b = z_lam >= 0!
        # On g: z[0]*e_tr - sum z_b - sum z_c * cut_f = 0 => -(sum z_b + sum z_c * cut_f) = -z[0]*e_tr > 0!
        # If solver flipped sign, flip all z.
        if float(sol.z[0]) > 0:
            zb = -zb; zc = -zc
        # Unscale zc back to exact integer cut coordinates (since cut_f was normalized by cut_scale!)
        if self.nc:
            zc_raw = np.maximum(0.0, zc) / self.cut_scale
        else:
            zc_raw = np.zeros(0)
        # Minimize to nonzero bins
        active_bins = [bi for bi in range(k) if np.linalg.norm(zb[bi]) > 1e-8]
        if not active_bins:
            active_bins = [0]
        # Scale relative to -z[0] (the strict PD margin!) so rounding precision tracks PD margin
        margin = max(abs(float(sol.z[0])), 1e-12)
        nrm_all = max(
            max((float(np.max(np.abs(zb[bi] / DW9))) for bi in active_bins), default=0.0),
            margin,
        )
        if nrm_all < 1e-15:
            return True, None, None

        for S in (128, 1024, 8192, 65536, 524288, 4194304, 33554432, 268435456, 2147483648, 17179869184):
            out_masks = []
            out_Hs = []
            M = [0] * 9
            for bi in active_bins:
                hv = (zb[bi] / DW9) / nrm_all
                hi = [
                    int(round(S * hv[0])), int(round(S * hv[1])), int(round(S * hv[2])),
                    int(round(S * hv[3])), int(round(S * hv[4] / SQRT3)),
                    int(round(S * hv[5])), int(round(S * hv[6] / SQRT3)),
                    int(round(S * hv[7])), int(round(S * hv[8] / SQRT3)),
                ]
                lg = [self.loc_lines[li] for li in bin_ls[bi]]
                pr = [self.used_rays[pi] for pi in bin_ps[bi]]
                bump = 0
                for gi in lg:
                    val = dot9(self.G57.lines_q9[gi], hi)
                    if val < 0:
                        n2 = self.G57.lines_n2[gi]
                        need = (-val + n2 - 1) // n2
                        if need > bump:
                            bump = need
                if bump:
                    hi[0] += bump; hi[1] += bump; hi[2] += bump
                for ri in pr:
                    pinfo = self.G57.plane_info[ri]
                    if not psd_plane_fast(pinfo, hi):
                        qu, qv, qr, qi, gram = pinfo
                        a = float(dot9(qu, hi)); b2 = float(dot9(qv, hi))
                        cr = float(dot9(qr, hi)); ci2 = float(dot9(qi, hi))
                        H2 = np.array([[a, cr + ci2*1j*SQRT3], [cr - ci2*1j*SQRT3, b2]], dtype=complex)
                        L = np.linalg.cholesky(gram)
                        Li = np.linalg.inv(L)
                        me = float(np.linalg.eigvalsh(Li @ H2 @ Li.conj().T)[0])
                        db = max(1, int(math.ceil(-me))) if me < 0 else 1
                        hi[0] += db; hi[1] += db; hi[2] += db
                        while not psd_plane_fast(pinfo, hi):
                            hi[0] += 1; hi[1] += 1; hi[2] += 1
                out_masks.append(int(key[bi]))
                out_Hs.append(hi)
                for j in range(9):
                    M[j] -= hi[j]
            cpairs = []
            for ci in range(self.nc):
                if zc_raw[ci] > 0:
                    cc = int(round(S * float(zc_raw[ci]) / nrm_all))
                    if cc > 0:
                        cpairs.append([ci, cc])
                        ch = self.all_cut_his[ci]
                        for j in range(9):
                            M[j] -= cc * ch[j]
            if is_pd_z9(M):
                # Divide entire tuple (all H_r and all cc) by common gcd!
                g = 0
                for hi in out_Hs:
                    for x in hi:
                        g = math.gcd(g, abs(x))
                for _, cc in cpairs:
                    g = math.gcd(g, cc)
                if g > 1:
                    out_Hs = [[x // g for x in hi] for hi in out_Hs]
                    cpairs = [[ci, cc // g] for ci, cc in cpairs]
                pid = self._register_prune(out_masks, out_Hs, cpairs)
                self.cache[key] = (False, None, pid)
                return False, None, pid
        # Rounding failed (margin too tight) -> treat conservatively as feasible
        return True, None, None

    def _register_prune(self, masks, Hs, cpairs):
        pk = tuple(masks)
        if pk in self.prune_map:
            return self.prune_map[pk]
        pid = len(self.prunes)
        self.prunes.append({"masks": masks, "Hs": Hs, "cuts": cpairs})
        self.prune_map[pk] = pid
        return pid

    def check_bins_pruned(self, bins, need_cert=True):
        """Check whether tuple of nonempty bin masks can be pruned:
        first check 1-bin, then 2-bin subsets, then already-registered prunes,
        then full tuple."""
        nb = len(bins)
        # Quick existing prune match (exact bit subset)
        for pid, pr in enumerate(self.prunes):
            pms = pr["masks"]
            if len(pms) == 1:
                pm = pms[0]
                if any((b & ~pm) == 0 for b in bins):
                    return True, pid, None
            elif len(pms) == 2 and nb >= 2:
                p0, p1 = pms
                for r0 in range(nb):
                    if (bins[r0] & ~p0) == 0:
                        for r1 in range(nb):
                            if r1 != r0 and (bins[r1] & ~p1) == 0:
                                return True, pid, None
        # Check singleton bins
        for r in range(nb):
            feas, _, pid = self.solve_tuple((bins[r],), need_cert=need_cert)
            if not feas:
                return True, pid, None
        # Check pairs
        if nb >= 2:
            for r0 in range(nb):
                for r1 in range(r0 + 1, nb):
                    feas, _, pid = self.solve_tuple((bins[r0], bins[r1]), need_cert=need_cert)
                    if not feas:
                        return True, pid, None
        if nb <= 2:
            if nb == 1:
                feas, G, pid = self.solve_tuple((bins[0],), need_cert=need_cert)
                return (not feas), pid, G
            feas, G, pid = self.solve_tuple(bins, need_cert=need_cert)
            return (not feas), pid, G
        # Full tuple (3..K bins)
        feas, G, pid = self.solve_tuple(bins, need_cert=need_cert)
        if not feas:
            return True, pid, None
        return False, None, G


def run_cg_rigorous(MC, cone, init_cols=None, seed_proj=False, filter_seeds=False,
                    stop_lb=None, seconds=60.0, max_iter=150, node_budget=30000,
                    multi_col=4, use_ipm=False, check_singletons=True, mu_cut=1e-9):
    """Exact copy of Round 4 CG with the AUDIT.md #17 minor note eliminated:
    zeroes out entries mu <= mu_cut BEFORE forming `msum = float(mu.sum())`,
    so `msum / U` is a strictly valid Farley lower bound with zero truncation gap."""
    from cover import maximal_masks
    nb = MC.nw
    seeds = list(init_cols or [])
    if seed_proj:
        seeds += MC.proj_masks()
    nseed0 = len(seeds)
    if filter_seeds:
        seeds = [c for c in seeds if cone.feasible(E.col_elig(MC, c))]
    cols = maximal_masks([1 << i for i in range(nb)] + seeds)

    t0 = time.time()
    deadline = t0 + seconds
    best_lb = 0.0
    best_mu_info = None
    val = None
    complete = False
    iters = 0

    for it in range(max_iter):
        if time.time() > deadline:
            break
        iters = it + 1
        val, mu_raw = E.lp_dual_highs(cols, nb, ipm=(use_ipm and it < max_iter - 1))
        # Strict nonneg truncation BEFORE computing sum(mu):
        mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)
        msum = float(mu.sum())
        if check_singletons:
            for wi in np.nonzero(mu > 0.0)[0]:
                if not cone.in_K(MC.rset_masks[int(wi)]):
                    return {
                        "status": "dead", "dead_word_idx": int(wi),
                        "dead_word": list(MC.rep_word(int(wi))),
                        "best_lb": float("inf"), "lp_restricted": None,
                        "complete": True, "iters": iters, "nsolve": cone.nsolve,
                        "time": round(time.time() - t0, 3),
                        "n_seeds": nseed0, "n_seeds_feasible": len(seeds),
                    }
        stop_w = (msum / (stop_lb + 1e-5)) if (stop_lb is not None and msum > stop_lb + 1e-5) else None
        best, bestT, U, nodes, exact, collected = E.price_best_first(
            MC, mu, cone, node_budget=node_budget, deadline=deadline,
            max_collect=max(0, multi_col - 1), stop_w=stop_w,
        )
        if U > 0:
            lb = msum / U
            if lb > best_lb:
                best_lb = lb
                nz = np.nonzero(mu > 0.0)[0]
                best_mu_info = {"sum": round(msum, 9), "U": round(U, 9), "lb": round(lb, 9),
                                "n_supp": int(len(nz))}
        if stop_lb is not None and best_lb > stop_lb:
            return {"status": "stopped_lb", "lp_restricted": float(val), "best_lb": float(best_lb),
                    "complete": False, "iters": iters, "nsolve": cone.nsolve,
                    "time": round(time.time() - t0, 3), "best_mu": best_mu_info,
                    "n_seeds": nseed0, "n_seeds_feasible": len(seeds)}
        if exact and best <= 1.0 + 1e-6:
            complete = True
            break
        added = False
        new_cols = []
        if bestT is not None and best > 1.0 + 1e-6:
            new_cols.append(E.closure_mask(MC, bestT[1]))
        for _, E2 in collected:
            new_cols.append(E.closure_mask(MC, E2))
        cset = set(cols)
        for nc_m in new_cols:
            if nc_m not in cset:
                cols.append(nc_m); cset.add(nc_m); added = True
        if not added:
            break
        cols = maximal_masks(cols)

    return {"status": "complete" if complete else "incomplete",
            "lp_restricted": float(val) if val is not None else None,
            "best_lb": float(best_lb), "complete": complete,
            "iters": iters, "nsolve": cone.nsolve,
            "time": round(time.time() - t0, 3), "best_mu": best_mu_info,
            "n_seeds": nseed0, "n_seeds_feasible": len(seeds)}
