#!/usr/bin/env python3
"""Exact integer (Z) certificate builder for all-real fixed-party configurations
(both projective bases from real2 and multi-outcome POVMs like the reversed real
5x11 game from followup/real-analogue-game.json).

Produces JSON certificates over pure Python integers Z (no radicals, no floats)
verifiable by standalone stdlib `verify_real_exact.py` under system python3 3.9:
  - Upper bound witness (optional): exact 5 projective bases covering all words
    at G = I/3 (for reversed real 5x11: all 1,259,712 words).
  - Exact single-word cuts L_j in Z^6 with L_j PSD on a^perp for all a in w_j.
  - Exact disjoint K-partition proof tree (K = 4 for target T(m) = 4, proving
    min_cover >= 5 over ALL complex shared two-qutrit states, pure or mixed,
    including rank-deficient marginals, and ALL finite complex POVMs!).
    Each prune node supplies H_r in Z^6 (PSD on every plane and >= 0 on every
    line of E_r) and positive integers c_j > 0 such that
      M = -(sum_r H_r + sum_j c_j L_j)
    is strictly positive definite (Sylvester's criterion in exact int).
  - Also supports G = I/3-only exact certificates (where Tr(H_r) < 0 for a
    single pair/tuple or fractional dual weights) as a fast fallback if an
    all-state tree exceeds budget.
"""
import argparse
import itertools
import json
import math
import os
import sys
import time

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402

AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0])


def dot_i(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross_i(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def ray_i(v):
    g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
    assert g > 0
    v = (v[0]//g, v[1]//g, v[2]//g)
    for x in v:
        if x != 0:
            return (-v[0], -v[1], -v[2]) if x < 0 else v
    raise ValueError("zero")


def plane_i(a):
    """Two exact linearly independent integer vectors orthogonal to a."""
    e = min(AXES, key=lambda ax: abs(dot_i(a, ax)))
    u = ray_i(cross_i(a, e))
    v = ray_i(cross_i(a, u))
    assert dot_i(a, u) == 0 and dot_i(a, v) == 0 and cross_i(u, v) != (0, 0, 0)
    return u, v


def quad_i(u, h):
    h00, h11, h22, h01, h02, h12 = h
    return (h00*u[0]*u[0] + h11*u[1]*u[1] + h22*u[2]*u[2]
            + 2*(h01*u[0]*u[1] + h02*u[0]*u[2] + h12*u[1]*u[2]))


def bilin_i(u, v, h):
    h00, h11, h22, h01, h02, h12 = h
    return (h00*u[0]*v[0] + h11*u[1]*v[1] + h22*u[2]*v[2]
            + h01*(u[0]*v[1] + u[1]*v[0])
            + h02*(u[0]*v[2] + u[2]*v[0])
            + h12*(u[1]*v[2] + u[2]*v[1]))


def psd_plane_i(uv, h):
    u, v = uv
    a = quad_i(u, h)
    if a < 0:
        return False
    b = quad_i(v, h)
    if b < 0:
        return False
    c = bilin_i(u, v, h)
    return a * b >= c * c


def is_pd_i(m):
    m00, m11, m22, m01, m02, m12 = m
    if m00 <= 0:
        return False
    if m00 * m11 - m01 * m01 <= 0:
        return False
    det = (m00*m11*m22 + 2*m01*m02*m12
           - m00*m12*m12 - m11*m02*m02 - m22*m01*m01)
    return det > 0


def exact_gens_from_int_rays(int_rays):
    nr = len(int_rays)
    lines = []
    l2i = {}
    for i in range(nr):
        for j in range(i + 1, nr):
            c = cross_i(int_rays[i], int_rays[j])
            if c == (0, 0, 0):
                continue
            rc = ray_i(c)
            if rc not in l2i:
                l2i[rc] = len(lines)
                lines.append(rc)
    line_inc = []
    for lv in lines:
        bm = 0
        for r, rv in enumerate(int_rays):
            if dot_i(lv, rv) == 0:
                bm |= 1 << r
        line_inc.append(bm)
    planes = [plane_i(rv) for rv in int_rays]
    return lines, line_inc, planes


def round_psd_on_planes(h_float, plane_list, scales=(1000, 10000, 100000, 1000000)):
    """Round a 6-vector symmetric matrix to integer Z^6, adding minimal diagonal
    bump k*I so it is strictly PSD on every plane in plane_list."""
    hn = np.asarray(h_float, dtype=float)
    mx = np.max(np.abs(hn))
    if mx < 1e-14:
        return None
    hn = hn / mx
    for sc in scales:
        hi = [int(round(x * sc)) for x in hn]
        # Compute min eigenvalue on each plane to find smallest integer bump
        if all(psd_plane_i(uv, hi) for uv in plane_list):
            return hi
        # Binary search integer diagonal shift d in [1, sc//2]
        lo, hi_b = 1, max(2, sc // 10)
        def ok(d):
            cand = [hi[0] + d, hi[1] + d, hi[2] + d, hi[3], hi[4], hi[5]]
            return all(psd_plane_i(uv, cand) for uv in plane_list)
        if not ok(hi_b):
            continue
        while lo < hi_b:
            mid = (lo + hi_b) // 2
            if ok(mid):
                hi_b = mid
            else:
                lo = mid + 1
        return [hi[0] + lo, hi[1] + lo, hi[2] + lo, hi[3], hi[4], hi[5]]
    return None


def round_psd_on_cone(h_float, line_vecs_i, plane_list, scales=(1000, 10000, 100000, 1000000)):
    """Round h_float to Z^6 nonnegative on all line_vecs_i and PSD on all plane_list."""
    hn = np.asarray(h_float, dtype=float)
    mx = np.max(np.abs(hn))
    if mx < 1e-14:
        return [0, 0, 0, 0, 0, 0]
    hn = hn / mx
    for sc in scales:
        hi = [int(round(x * sc)) for x in hn]
        def ok(d):
            cand = [hi[0] + d, hi[1] + d, hi[2] + d, hi[3], hi[4], hi[5]]
            for lv in line_vecs_i:
                if quad_i(lv, cand) < 0:
                    return False
            for uv in plane_list:
                if not psd_plane_i(uv, cand):
                    return False
            return True
        if ok(0):
            return hi
        lo, hi_b = 1, max(2, sc // 5)
        if not ok(hi_b):
            continue
        while lo < hi_b:
            mid = (lo + hi_b) // 2
            if ok(mid):
                hi_b = mid
            else:
                lo = mid + 1
        return [hi[0] + lo, hi[1] + lo, hi[2] + lo, hi[3], hi[4], hi[5]]
    return None


def build_exact_single_word_cuts(int_rays, settings_ridx, planes, target_words_rsets, cut_dirs):
    """Compute exact integer single-word cuts L_j in Z^6 separating outside of W_R
    by maximizing tr(D G) over W_R and harvesting Clarabel duals, plus margin duals."""
    rvecs = [E.normalize(np.array(v, dtype=complex)) for v in int_rays]
    Pmat = [E.block_matrix6(E.plane_basis_r(v)) for v in rvecs]
    cuts = []
    seen = set()

    def add_cut(w_tuple, hi):
        g = 0
        for x in hi:
            g = math.gcd(g, abs(x))
        if g > 1:
            hi = [x // g for x in hi]
        key = tuple(hi)
        if key in seen or all(x == 0 for x in hi):
            return False
        # Skip trivial globally PSD matrices (they add nothing beyond G >= 0)
        if is_pd_i(hi):
            return False
        # Verify exact PSD on all planes of w_tuple
        for x, o in enumerate(w_tuple):
            if not psd_plane_i(planes[settings_ridx[x][o]], hi):
                return False
        seen.add(key)
        cuts.append({"word": list(w_tuple), "H": hi})
        return True

    def rset_to_word(rm):
        return tuple(next(o for o, r in enumerate(s) if (rm >> r) & 1) for s in settings_ridx)

    # First collect cuts via word_margin_dual at exterior probe points!
    MC_w = E.MinConfig(rvecs, settings_ridx, rset_masks=target_words_rsets, is_complete=False,
                       precomp_gens=([], []))
    # Generate probe points slightly outside W_R in many directions (diag + off-diag + combos)
    probes = []
    for D in cut_dirs:
        # Use a radius that's clearly outside W_R then refine inward
        for rad in (0.18, 0.10, 0.06, 0.04, 0.02, 0.008):
            G = np.eye(3) / 3.0 + rad * D / max(1e-9, np.linalg.norm(D))
            if np.linalg.eigvalsh(G)[0] > 0.02:
                probes.append(G)
    for G in probes:
        cone_g = E.FastCone(MC_w, G=G)
        for wi, rm in enumerate(target_words_rsets):
            if not cone_g.in_K(rm):
                val, H = cone_g.word_margin_dual(rm)
                if val < -1e-5:
                    hv = E.rvec6(H)
                    wt = rset_to_word(rm)
                    pls = [planes[r] for r in range(len(int_rays)) if (rm >> r) & 1]
                    hi = round_psd_on_planes(hv, pls, scales=(500, 5000, 50000))
                    if hi is not None:
                        # Check it still separates G!
                        if float(np.dot(DW6 * np.array(hi), E.rvec6(G))) < 0:
                            add_cut(wt, hi)
    return cuts


def harvest_exact_W_cuts_from_active(int_rays, settings_ridx, planes, active_rsets, max_rounds=4):
    """Solve exact support SOCP on active_rsets in 12+24 directions and extract
    the exact dual multipliers per word, rounding each nonzero word dual to Z^6."""
    rvecs = [E.normalize(np.array(v, dtype=complex)) for v in int_rays]
    Pmat = [E.block_matrix6(E.plane_basis_r(v)) for v in rvecs]
    d, sd = 6, 3

    def rset_to_word(rm):
        return tuple(next(o for o, r in enumerate(s) if (rm >> r) & 1) for s in settings_ridx)

    # Build sparse SOCP matrix once for active_rsets
    wlist = list(active_rsets)
    word_rays = [[r for r in range(len(int_rays)) if (rm >> r) & 1] for rm in wlist]
    tot_blk = sum(len(rs) for rs in word_rays)
    nvar = d + sd * tot_blk
    rows, cols, vals, b = [], [], [], []
    r = 0
    for k in range(3):
        rows.append(r); cols.append(k); vals.append(1.0)
    b.append(1.0); r += 1
    wrow0 = r
    blk = 0
    for rs in word_rays:
        for ri in rs:
            Bm = Pmat[ri]; c0 = d + sd * blk
            for i in range(d):
                for j in range(sd):
                    v = Bm[i, j]
                    if v != 0.0:
                        rows.append(r + i); cols.append(c0 + j); vals.append(v)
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
    bvec = np.array(b)
    P = sp.csc_matrix((nvar, nvar))

    dirs = []
    # Axis + off-diagonal + pairwise + triple combinations in 5-dim traceless real sym space
    basis_D = [
        np.diag([1.0, -1.0, 0.0]),
        np.diag([1.0, 0.0, -1.0]),
        np.diag([0.0, 1.0, -1.0]),
        np.diag([2.0, -1.0, -1.0]),
        np.diag([-1.0, 2.0, -1.0]),
        np.diag([-1.0, -1.0, 2.0]),
        np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], float),
        np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], float),
        np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], float),
    ]
    for D in basis_D:
        dirs.append(D); dirs.append(-D)
    rng = np.random.default_rng(2026)
    for _ in range(12):
        v = rng.normal(size=6)
        M = E.rmat6(v)
        M -= np.trace(M) / 3.0 * np.eye(3)
        dirs.append(M)

    cuts = []
    seen = set()
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    for D in dirs:
        q = np.zeros(nvar)
        q[:d] = -(DW6 * E.rvec6(D))
        sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
        if str(sol.status).split(".")[-1] not in ("Solved", "AlmostSolved"):
            continue
        z = np.array(sol.z[wrow0:wrow0 + d * len(wlist)]).reshape(len(wlist), d)
        for qi, rm in enumerate(wlist):
            zq = z[qi]
            if np.linalg.norm(zq) < 5e-3:
                continue
            hv = zq / DW6
            pls = [planes[ri] for ri in word_rays[qi]]
            # Verify sign (might need +hv)
            hi = round_psd_on_planes(hv, pls, scales=(200, 2000, 20000, 200000))
            if hi is None:
                hi = round_psd_on_planes(-hv, pls, scales=(200, 2000, 20000, 200000))
            if hi is None or is_pd_i(hi):
                continue
            g = 0
            for x in hi:
                g = math.gcd(g, abs(x))
            if g > 1:
                hi = [x // g for x in hi]
            key = tuple(hi)
            if key in seen:
                continue
            # Ensure non-trivial: min eigenvalue < 0
            if np.linalg.eigvalsh(E.rmat6(hi))[0] >= -1e-9:
                continue
            assert all(psd_plane_i(uv, hi) for uv in pls)
            seen.add(key)
            cuts.append({"word": list(rset_to_word(rm)), "H": hi})
    return cuts


class AllStateRealCertifier:
    """Finds & rounds exact integer (Z^6) all-state joint-bin infeasibility certificates:
    given generator masks (E_1, ..., E_k), find H_r in C(E_r)* and c_j > 0 with
    -(sum_r H_r + sum_j c_j L_j) strictly positive definite."""

    def __init__(self, int_rays, lines, line_inc, planes, cuts):
        self.int_rays = int_rays
        self.nr = len(int_rays)
        self.lines = lines
        self.nl = len(lines)
        self.ng = self.nl + self.nr
        self.line_inc = line_inc
        self.planes = planes
        self.cuts = cuts
        self.nc = len(cuts)
        self.Lvec = [E.rvec6(np.outer(v, v) / float(dot_i(v, v))) for v in lines]
        self.Pmat = [E.block_matrix6(E.plane_basis_r(np.array(a, float))) for a in int_rays]
        self.Cmat = np.array([DW6 * np.array(c["H"], float) for c in cuts], dtype=float) if cuts else np.zeros((0, 6))
        # Normalize Cmat rows for numerical conditioning, keeping scale factors!
        self.c_scale = np.array([max(1.0, np.linalg.norm(row)) for row in self.Cmat], dtype=float)
        self.Cmat_n = self.Cmat / self.c_scale[:, None] if self.nc else self.Cmat
        self.feas_cache = {}

    def common_G_feasible(self, E_tuple, return_G=False):
        """Check if there exists real symmetric G >= 0, tr(G) = 1 satisfying all
        exact single-word cuts L_j (tr(L_j G) >= 0) AND G in C(E_r) for all r."""
        key = tuple(sorted(E_tuple))
        if not return_G and key in self.feas_cache:
            return self.feas_cache[key]
        k = len(key)
        d, sd = 6, 3
        bin_Ls, bin_Ps = [], []
        tot_L = tot_P = 0
        nl = self.nl
        lm = (1 << nl) - 1
        for Eb in key:
            if Eb == 0:
                if not return_G:
                    self.feas_cache[key] = False
                return (False, None) if return_G else False
            Ls = []
            x = Eb & lm
            while x:
                lb = x & -x; Ls.append(lb.bit_length() - 1); x ^= lb
            Ps = []
            x = Eb >> nl
            while x:
                lb = x & -x; Ps.append(lb.bit_length() - 1); x ^= lb
            bin_Ls.append(Ls); bin_Ps.append(Ps)
            tot_L += len(Ls); tot_P += len(Ps)
        nvar = d + tot_L + sd * tot_P
        rows, cols, vals, b = [], [], [], []
        r = 0
        # tr G = 1
        for i in range(3):
            rows.append(r); cols.append(i); vals.append(1.0)
        b.append(1.0); r += 1
        # For each bin: sum c L + sum B y - g = 0
        off_L = d
        off_P = d + tot_L
        cur_L = off_L
        cur_P = off_P
        for Ls, Ps in zip(bin_Ls, bin_Ps):
            for li in Ls:
                lv = self.Lvec[li]
                for i in range(d):
                    if lv[i] != 0.0:
                        rows.append(r + i); cols.append(cur_L); vals.append(lv[i])
                cur_L += 1
            for pi in Ps:
                Bm = self.Pmat[pi]
                for i in range(d):
                    for j in range(sd):
                        v = Bm[i, j]
                        if v != 0.0:
                            rows.append(r + i); cols.append(cur_P + j); vals.append(v)
                cur_P += sd
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]
        # Nonnegative: line coeffs >= 0, and single-word cuts Cmat_n @ g >= 0
        nn = 0
        for q in range(tot_L):
            rows.append(r + nn); cols.append(off_L + q); vals.append(-1.0); b.append(0.0); nn += 1
        for ci in range(self.nc):
            row = self.Cmat_n[ci]
            for i in range(d):
                if row[i] != 0.0:
                    rows.append(r + nn); cols.append(i); vals.append(-row[i])
            b.append(0.0); nn += 1
        if nn:
            cones.append(clarabel.NonnegativeConeT(nn))
            r += nn
        # SOC blocks for planes
        for q in range(tot_P):
            c0 = off_P + sd * q
            for j in range(sd):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
            r += sd
            cones.append(clarabel.SecondOrderConeT(sd))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 150
        st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
        ok = str(sol.status).split(".")[-1] in ("Solved", "AlmostSolved")
        if not return_G:
            self.feas_cache[key] = ok
            return ok
        return (True, E.rmat6(np.array(sol.x[:d]))) if ok else (False, None)

    def certify_infeasible(self, E_tuple):
        """Solve maximum-margin dual SDP for E_tuple and round to exact Z^6:
        H_r in C(E_r)*, c_j > 0 integers, -(sum H_r + sum c_j L_j) strictly PD.
        Returns dict {'masks': [...], 'Hs': [...], 'cuts': [[j, c_j], ...]} or None."""
        key = list(E_tuple)
        if any(m == 0 for m in key):
            return {"masks": [0], "Hs": [[-1, -1, -1, 0, 0, 0]], "cuts": []}
        k = len(key)
        d, sd = 6, 3
        nl = self.nl
        lm = (1 << nl) - 1
        bin_Ls, bin_Ps = [], []
        for Eb in key:
            bin_Ls.append([g for g in range(nl) if (Eb >> g) & 1])
            bin_Ps.append([p for p in range(self.nr) if (Eb >> (nl + p)) & 1])

        # Primal-form dual optimization:
        # variables: h_r (6 each, total 6k), c (nc, >=0), t (1, maximize t)
        # constraints:
        #   -sum_r H_r - sum_j c_j L_j - t I >= 0   (3x3 real sym PSD -> PSDTriangleConeT(3)!)
        #   for each r, l in Ls[r]: lv . (DW6 * h_r) >= 0
        #   for each r, p in Ps[r]: Pmat[p]^T (DW6 * h_r) in SOC(3)
        #   c_j >= 0
        #   normalization: sum_r ||DW6*h_r||_1 + sum_j c_j <= 100? Simpler: box |h_r[i]| <= 1, sum c_j <= 100
        # Actually PSDTriangleConeT(3): upper triangle col-major [(0,0), (0,1)*s2, (1,1), (0,2)*s2, (1,2)*s2, (2,2)]
        off_c = 6 * k
        tid = off_c + self.nc
        nvar = tid + 1
        rows, cols, vals, b = [], [], [], []
        r = 0
        cones = []
        nn = 0
        # Line nonnegativity + small margin alpha*t? Just >= 0 and round with big scale!
        # Better: require line >= 0.02*t and plane >= 0.02*t I so rounding to integer needs ZERO bump!
        eps_m = 0.02
        for bi in range(k):
            h0 = 6 * bi
            for li in bin_Ls[bi]:
                dv = DW6 * self.Lvec[li]
                for i in range(6):
                    if dv[i] != 0.0:
                        rows.append(r + nn); cols.append(h0 + i); vals.append(-dv[i])
                rows.append(r + nn); cols.append(tid); vals.append(eps_m)
                b.append(0.0); nn += 1
        # c_j >= 0
        for ci in range(self.nc):
            rows.append(r + nn); cols.append(off_c + ci); vals.append(-1.0); b.append(0.0); nn += 1
        # sum c_j <= 50 and -1 <= h_r[i] <= 1 (using normalized Cmat_n)
        for ci in range(self.nc):
            rows.append(r + nn); cols.append(off_c + ci); vals.append(1.0)
        b.append(50.0); nn += 1
        for bi in range(k):
            h0 = 6 * bi
            for i in range(6):
                rows.append(r + nn); cols.append(h0 + i); vals.append(1.0); b.append(1.0); nn += 1
                rows.append(r + nn); cols.append(h0 + i); vals.append(-1.0); b.append(1.0); nn += 1
        cones.append(clarabel.NonnegativeConeT(nn))
        r += nn
        # Plane SOC(3): for Y = U^T (H_r - eps_m t I) U >= 0, note tr(U^T I U) = 2,
        # in Pmat convention y = (t_y, x1, x2) where t_y = tr(Y) = p + s -> subtract 2*eps_m*t from component 0!
        # Wait: check Pmat col 0 = (u1 u1^T + u2 u2^T)/2 -> dot with I is 1! So subtract eps_m*t from row 0!
        for bi in range(k):
            h0 = 6 * bi
            for pi in bin_Ps[bi]:
                M = self.Pmat[pi].T * DW6[None, :]  # 3 x 6
                for i in range(3):
                    for j in range(6):
                        if M[i, j] != 0.0:
                            rows.append(r + i); cols.append(h0 + j); vals.append(-M[i, j])
                    if i == 0:
                        rows.append(r + i); cols.append(tid); vals.append(eps_m)
                    b.append(0.0)
                r += 3
                cones.append(clarabel.SecondOrderConeT(3))
        # PSDTriangleConeT(3) for M = -sum H_r - sum c_j L_j_n - t I >= 0
        # Note svec of M: idx map into rvec6 [00, 11, 22, 01, 02, 12]:
        s2 = math.sqrt(2.0)
        svec_map = [(0, 1.0, True), (3, s2, False), (1, 1.0, True), (4, s2, False), (5, s2, False), (2, 1.0, True)]
        # Clarabel constraint: A x + s = b with s in PSD => s = -A x => put +H_r + c_j L_j_n + t I in A!
        for si, (ri6, mult, is_diag) in enumerate(svec_map):
            for bi in range(k):
                rows.append(r + si); cols.append(6 * bi + ri6); vals.append(mult)
            for ci in range(self.nc):
                lv = self.cuts[ci]["H"][ri6] / self.c_scale[ci]
                if lv != 0.0:
                    rows.append(r + si); cols.append(off_c + ci); vals.append(mult * lv)
            if is_diag:
                rows.append(r + si); cols.append(tid); vals.append(1.0)
            b.append(0.0)
        r += 6
        cones.append(clarabel.PSDTriangleConeT(3))

        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        q = np.zeros(nvar); q[tid] = -1.0
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st).solve()
        if str(sol.status).split(".")[-1] not in ("Solved", "AlmostSolved"):
            return None
        x = np.array(sol.x)
        tval = float(x[tid])
        if tval <= 1e-7:
            return None
        hs_f = [x[6*bi:6*(bi+1)] for bi in range(k)]
        cs_f = np.maximum(x[off_c:off_c + self.nc], 0.0) / self.c_scale  # unnormalized raw weights on cuts[ci]["H"]

        # Round to exact integers with increasing scale S
        for S in (1000, 10000, 100000, 1000000, 10000000, 100000000):
            # Scale c_j first (positive ints only)
            c_pairs = []
            for ci, cv in enumerate(cs_f):
                ic = int(round(cv * S))
                if ic > 0:
                    c_pairs.append([ci, ic])
            # Scale H_r and add minimal diagonal bump if needed
            Hs = []
            ok_all = True
            for bi in range(k):
                lvi = [self.lines[li] for li in bin_Ls[bi]]
                pls = [self.planes[pi] for pi in bin_Ps[bi]]
                hi = [int(round(v * S)) for v in hs_f[bi]]
                def _ok(cand):
                    for lv in lvi:
                        if quad_i(lv, cand) < 0:
                            return False
                    for uv in pls:
                        if not psd_plane_i(uv, cand):
                            return False
                    return True
                if not _ok(hi):
                    # Try small diagonal bump
                    bumped = None
                    for d_add in (1, 2, 5, 10, 50, 200, 1000, max(1, int(S * tval * 0.2))):
                        cand = [hi[0] + d_add, hi[1] + d_add, hi[2] + d_add, hi[3], hi[4], hi[5]]
                        if _ok(cand):
                            bumped = cand; break
                    if bumped is None:
                        ok_all = False; break
                    hi = bumped
                Hs.append(hi)
            if not ok_all:
                continue
            M = [0] * 6
            for hi in Hs:
                for i in range(6):
                    M[i] -= hi[i]
            for ci, ic in c_pairs:
                ch = self.cuts[ci]["H"]
                for i in range(6):
                    M[i] -= ic * ch[i]
            if is_pd_i(M):
                # Divide out common gcd if any
                g = 0
                for hi in Hs:
                    for v in hi: g = math.gcd(g, abs(v))
                for _, ic in c_pairs:
                    g = math.gcd(g, ic)
                if g > 1:
                    Hs = [[v // g for v in hi] for hi in Hs]
                    c_pairs = [[ci, ic // g] for ci, ic in c_pairs]
                return {"masks": [int(m) for m in key], "Hs": Hs, "cuts": c_pairs}
        return None


def build_reversed_real5x11_cert(out_path, K=4):
    t0 = time.time()
    print(f"=== Building EXACT Z all-state certificate for reversed real 5x11 (proving min >= {K+1}) ===", flush=True)
    rvecs, irays, sridx, swts, a5_vecs, a5_int = E.load_real5x11_reversed()
    lines, line_inc, planes = exact_gens_from_int_rays(irays)
    print(f"  Exact geometry: {len(irays)} rays, {len(lines)} special lines", flush=True)

    # Build W_R active words from REAL9's own active words (incl. size-7 & size-9!) x bob9 x bob10!
    ms9, _ = E.compute_minimal_rayset_masks(sridx[:9])
    MC9 = E.MinConfig(rvecs, sridx[:9], rset_masks=ms9, is_complete=True, precomp_gens=([], []))
    w9 = E.map_W_supports(MC9, check_imag=False)
    act9 = [ms9[wi] for wi in w9["active"]]
    # Include all 24 size-5 + 1 size-3 + all active size-7/size-9 of REAL9 -> ~80 masks x 64 = ~5120 words
    act9_set = set(act9) | {rm for rm in ms9 if rm.bit_count() <= 5}
    sub_5k = [rm | (1 << r9) | (1 << r10) for rm in sorted(act9_set) for r9 in sridx[9] for r10 in sridx[10]]
    all_46k = sub_5k
    MC_all = E.MinConfig(rvecs, sridx, rset_masks=sub_5k, is_complete=False,
                         precomp_gens=([E.normalize(np.array(v, complex)) for v in lines], line_inc))
    w_res = E.map_W_supports(MC_all, check_imag=False)
    print(f"  W_R supports ({time.time()-t0:.1f}s): { {k: round(v, 5) for k, v in w_res['supports'].items()} } active={w_res['n_active']}", flush=True)
    active_rsets = [all_46k[wi] for wi in w_res["active"]]
    cuts = harvest_exact_W_cuts_from_active(irays, sridx, planes, active_rsets)
    # Keep at most 400 sharpest cuts (smallest value at exterior directions / simplest integers)
    if len(cuts) > 260:
        from scipy.optimize import linprog
        cmat = np.array([DW6 * np.array(c["H"], float) for c in cuts])
        cn = cmat / np.maximum(1.0, np.linalg.norm(cmat, axis=1))[:, None]
        keep = set()
        Aeq = np.array([[1.0, 1.0, 1.0, 0.0, 0.0, 0.0]])
        beq = np.array([1.0])
        for dv in ([1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],
                   [1,-1,0,0,0,0],[1,0,-1,0,0,0],[0,1,-1,0,0,0],[0,0,0,1,1,0],[0,0,0,1,-1,0],[0,0,0,1,0,1],[0,0,0,0,1,1]):
            for sg in (1.0, -1.0):
                rl = linprog([sg*x for x in dv], A_ub=-cn, b_ub=np.zeros(len(cuts)), A_eq=Aeq, b_eq=beq, bounds=(-1,1), method="highs")
                if rl.success and rl.ineqlin is not None:
                    du = np.abs(rl.ineqlin.marginals)
                    for ci in np.nonzero(du > 1e-6)[0]:
                        keep.add(int(ci))
        rest = [i for i in range(len(cuts)) if i not in keep]
        rest.sort(key=lambda i: sum(abs(x) for x in cuts[i]["H"]))
        chosen = sorted(keep) + rest[:max(0, 260 - len(keep))]
        cuts = [cuts[i] for i in chosen]
        print(f"  Pruned cuts to {len(cuts)} ({len(keep)} LP-binding)", flush=True)
    print(f"  Harvested {len(cuts)} exact integer single-word cuts in Z^6 ({time.time()-t0:.1f}s)", flush=True)

    # Check how tightly our exact cuts bound W_R!
    cert = AllStateRealCertifier(irays, lines, line_inc, planes, cuts)
    # Check support of polytope {G: tr G = 1, tr(L_j G) >= 0} via HiGHS!
    import highspy
    for nm, dv in [("G00", [1,0,0,0,0,0]), ("G11", [0,1,0,0,0,0]), ("G22", [0,0,1,0,0,0]),
                   ("G01", [0,0,0,1,0,0]), ("G02", [0,0,0,0,1,0]), ("G12", [0,0,0,0,0,1])]:
        from scipy.optimize import linprog
        Aub = -cert.Cmat_n
        bub = np.zeros(cert.nc)
        Aeq = np.array([[1.0, 1.0, 1.0, 0.0, 0.0, 0.0]])
        beq = np.array([1.0])
        rlo = linprog(dv, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=(-1, 1), method="highs")
        rhi = linprog([-x for x in dv], A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=(-1, 1), method="highs")
        print(f"  Outer polytope {nm}: [{rlo.fun:.5f}, {-rhi.fun:.5f}]", flush=True)

    # Load the 5-clique words from real5x11_reversed.json (at G = I/3)
    rev_info = json.loads(open(os.path.join(HERE, "results", "real5x11_reversed.json")).read())
    w5 = [tuple(x["word"]) for x in rev_info["best_mu_words"]]
    def word_elig(wt):
        rm = 0
        for x, o in enumerate(wt):
            rm |= 1 << sridx[x][o]
        em = 0
        for li, inc in enumerate(line_inc):
            if inc & rm:
                em |= 1 << li
        em |= rm << len(lines)
        return em

    # Test pairwise incompatibility of those 5 words OVER ALL OF OUTER POLYTOPE!
    e5 = [word_elig(w) for w in w5]
    incompat_all = 0
    for i in range(5):
        for j in range(i + 1, 5):
            ok, Gf = cert.common_G_feasible((e5[i] & e5[j],), return_G=True)
            print(f"  5-clique pair ({i},{j}) over W_out: {'COMPATIBLE at diag=' + str(np.round(np.diag(Gf), 4).tolist()) if ok else 'INCOMPATIBLE'}", flush=True)
            if not ok:
                incompat_all += 1

    # Also build exact G = I/3 5-clique certificate FIRST (10 pairs)!
    c_at_I = AllStateRealCertifier(irays, lines, line_inc, planes, [])
    pairs_I = []
    for i in range(5):
        for j in range(i + 1, 5):
            Em = e5[i] & e5[j]
            # Find integer H in C(Em)* with Tr(H) < 0 directly via Clarabel
            ok, H_f = E.FastCone(MC_all, G=np.eye(3)).dual_separator(Em)
            assert not ok, f"pair ({i},{j}) unexpectedly feasible at I/3!"
            lvi = [lines[li] for li in range(len(lines)) if (Em >> li) & 1]
            pls = [planes[pi] for pi in range(len(irays)) if (Em >> (len(lines) + pi)) & 1]
            hi = round_psd_on_cone(E.rvec6(H_f), lvi, pls, scales=(1000, 10000, 100000, 1000000))
            assert hi is not None and hi[0] + hi[1] + hi[2] < 0, f"failed to round pair ({i},{j}) at I/3"
            pairs_I.append({"i": i, "j": j, "H": hi, "trace": hi[0] + hi[1] + hi[2]})
    print(f"  EXACT G=I/3 5-clique certified: 10/10 pairs, traces={[p['trace'] for p in pairs_I]}", flush=True)

    # Now attempt ALL-STATE disjoint 4-partition tree!
    # Start with w5 + add more words if a 4-partition of w5 survives over W_out!
    # Pool of candidate words: small9 (|R|<=5) x bob9 x bob10 + dual-5 clique
    pool_words = list(w5)
    pool_set = set(w5)
    def add_pool_rm(rm):
        wt = tuple(next(o for o, r in enumerate(s) if (rm >> r) & 1) for s in sridx)
        if wt not in pool_set:
            pool_set.add(wt); pool_words.append(wt)
    # Include symmetric O(3,Z) images? Note bob[9] and bob[10] swap axes 0<->1 and flip ALL 3 signs (order 8 group)!
    sym_gens = []
    r_int_to_idx = {v: i for i, v in enumerate(irays)}
    for swap01 in (False, True):
        for s0 in (-1, 1):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    # map ray -> ray
                    def map_r(v):
                        u = (v[1], v[0], v[2]) if swap01 else v
                        return ray_i((s0*u[0], s1*u[1], s2*u[2]))
                    sym_gens.append(map_r)
    for w in list(w5):
        rlist = [irays[sridx[x][o]] for x, o in enumerate(w)]
        for mf in sym_gens:
            imgs = {r_int_to_idx[mf(v)] for v in rlist}
            rm = 0
            for ri in imgs: rm |= 1 << ri
            # ensure hits all 11 settings
            if all(any((rm >> r) & 1 for r in s) for s in sridx):
                add_pool_rm(rm)
    print(f"  Symmetry orbit of 5-clique gives {len(pool_words)} candidate words", flush=True)
    # Only skip massive symmetry expansion if cuts already >= 150
    extra_cuts = 0
    seen_cut = {tuple(c["H"]) for c in cuts}
    if len(cuts) < 150:
        for c in list(cuts):
            w = c["word"]
            Hmat = E.rmat6(c["H"])
            rlist = [irays[sridx[x][o]] for x, o in enumerate(w)]
            for swap01 in (False, True):
                Pmat_s = np.array([[0,1,0],[1,0,0],[0,0,1]], int) if swap01 else np.eye(3, dtype=int)
                for s1 in (-1, 1):
                    for s2 in (-1, 1):
                        M = Pmat_s @ np.diag([1, s1, s2])
                        Hp = M @ Hmat.astype(int) @ M.T
                        hi = [int(Hp[0,0]), int(Hp[1,1]), int(Hp[2,2]), int(Hp[0,1]), int(Hp[0,2]), int(Hp[1,2])]
                        key = tuple(hi)
                        if key in seen_cut:
                            continue
                        imgs = {r_int_to_idx[ray_i(tuple(int(x) for x in M @ np.array(v)))] for v in rlist}
                        if all(any(r in imgs for r in s) for s in sridx):
                            wt = tuple(next(o for o, r in enumerate(s) if r in imgs) for s in sridx)
                            if all(psd_plane_i(planes[sridx[x][o]], hi) for x, o in enumerate(wt)):
                                seen_cut.add(key)
                                cuts.append({"word": list(wt), "H": hi})
                                extra_cuts += 1
    if extra_cuts:
        print(f"  Added {extra_cuts} symmetry images of cuts -> total {len(cuts)} exact cuts", flush=True)
        cert = AllStateRealCertifier(irays, lines, line_inc, planes, cuts)

    # First check if a small subset S of pool_words already has NO 4-partition over W_out!
    # Greedy selection: start with w5, find a surviving 4-partition (bin_Es, G), pick a word in pool that kills G's bins (or kills most)!
    all_pool_e = [word_elig(w) for w in pool_words]
    # Add 400 extra words from small9 AND size-7 (avoiding standard basis [0]!) x bob9 x bob10!
    rng = np.random.default_rng(11)
    small9 = [rm for rm in ms9 if rm.bit_count() <= 5]
    med7_9 = [rm for rm in ms9 if rm.bit_count() == 7]  # 192 words avoiding one of e_0^perp, e_1^perp, e_2^perp!
    extra_rms = [rm | (1 << r9) | (1 << r10) for rm in small9 for r9 in sridx[9] for r10 in sridx[10]]
    extra_med = [rm | (1 << r9) | (1 << r10) for rm in med7_9 for r9 in sridx[9] for r10 in sridx[10]]
    rng.shuffle(extra_rms)
    rng.shuffle(extra_med)
    for rm in extra_med[:350] + extra_rms[:150]:
        add_pool_rm(rm)
    all_pool_e = [word_elig(w) for w in pool_words]

    S_idx = list(range(5))
    def find_surviving_part(s_indices, node_cap=4000):
        es = [all_pool_e[i] for i in s_indices]
        nodes = [0]
        def dfs(pos, bins):
            nodes[0] += 1
            if nodes[0] > node_cap:
                return ("cap", bins)
            if pos == len(es):
                ok, G = cert.common_G_feasible(tuple(bins), return_G=True)
                return ("ok", (list(bins), G)) if ok else None
            ew = es[pos]
            # Forced check
            for r, bE in enumerate(bins):
                if (bE & ~ew) == 0:
                    return dfs(pos + 1, bins)
            for r, bE in enumerate(bins):
                nb = bE & ew
                if nb and cert.common_G_feasible((nb,)) and cert.common_G_feasible(tuple(bins[:r] + [nb] + bins[r+1:])):
                    res = dfs(pos + 1, bins[:r] + [nb] + bins[r+1:])
                    if res is not None:
                        return res
            if len(bins) < K:
                res = dfs(pos + 1, bins + [ew])
                if res is not None:
                    return res
            return None
        return dfs(0, []), nodes[0]

    closed_all_state = False
    for step in range(70):
        res, nd = find_surviving_part(S_idx, node_cap=40000)
        if res is None:
            print(f"  ALL-STATE CLOSED with |S| = {len(S_idx)} words! (DFS nodes={nd}, {time.time()-t0:.1f}s)", flush=True)
            closed_all_state = True
            break
        if res[0] == "cap":
            print(f"  |S|={len(S_idx)} hit DFS cap {nd}", flush=True)
            break
        bins, G = res[1]
        # First check if G is actually OUTSIDE W_R (if so, add an exact separating cut instead of a word!)
        cone_G = E.FastCone(MC_all, G=G)
        cut_added = False
        for rm in active_rsets:
            if not cone_G.in_K(rm):
                val, H = cone_G.word_margin_dual(rm)
                if val < -1e-5:
                    pls = [planes[ri] for ri in range(len(irays)) if (rm >> ri) & 1]
                    hi = round_psd_on_planes(E.rvec6(H), pls, scales=(1000, 10000, 100000))
                    if hi is not None and float(np.dot(DW6 * np.array(hi), E.rvec6(G))) < -1e-7:
                        wt = tuple(next(o for o, r in enumerate(s) if (rm >> r) & 1) for s in sridx)
                        if tuple(hi) not in seen_cut:
                            seen_cut.add(tuple(hi))
                            cuts.append({"word": list(wt), "H": hi})
                            cert = AllStateRealCertifier(irays, lines, line_inc, planes, cuts)
                            print(f"  step {step}: tightened W_out with exact cut (total {len(cuts)}), val={val:.5f}", flush=True)
                            cut_added = True
                            break
        if cut_added:
            continue
        # Otherwise pick a word from pool_words that kills ALL 4 bins at G!
        best_wi = None
        best_score = -1
        for pi in range(len(pool_words)):
            if pi in S_idx:
                continue
            ep = all_pool_e[pi]
            # Count how many bins become infeasible at G if ep joins them
            killed = 0
            for bE in bins:
                if not cone_G.feasible(bE & ep):
                    killed += 1
            if killed > best_score:
                best_score = killed; best_wi = pi
                if killed == len(bins):
                    break
        print(f"  step {step}: |S|={len(S_idx)} survived at G_diag={np.round(np.diag(G),4).tolist()} G_off={np.round([G[0,1],G[0,2],G[1,2]],4).tolist()} -> adding pool[{best_wi}] (kills {best_score}/{len(bins)} bins at G)", flush=True)
        S_idx.append(best_wi)

    tree_data = None
    if closed_all_state:
        print("  Extracting exact integer proof tree...", flush=True)
        S_words = [pool_words[i] for i in S_idx]
        S_eligs = [all_pool_e[i] for i in S_idx]
        prunes = []
        prune_map = {}

        def get_prune(bins):
            # Try minimal infeasible subset of bins first (size 1, then 2, then 3, then 4)!
            nb = len(bins)
            for sz in range(1, nb + 1):
                for comb in itertools.combinations(range(nb), sz):
                    sub = tuple(sorted(bins[r] for r in comb))
                    if not cert.common_G_feasible(sub):
                        if sub in prune_map:
                            return prune_map[sub]
                        cobj = cert.certify_infeasible(sub)
                        if cobj is not None:
                            pid = len(prunes)
                            prunes.append(cobj)
                            prune_map[sub] = pid
                            return pid
            return None

        def build_tree(rem_idx, bins):
            pid = get_prune(bins)
            if pid is not None:
                return ["P", pid]
            if not rem_idx:
                raise RuntimeError("Leaf could not be certified in exact Z!")
            # Check forced word
            for wi in rem_idx:
                ew = S_eligs[wi]
                for r, bE in enumerate(bins):
                    if (bE & ~ew) == 0:
                        nr = [x for x in rem_idx if x != wi]
                        return ["F", wi, r, build_tree(nr, bins)]
            # Pick branching word minimizing number of surviving children
            best_w = None; best_cnt = 999
            for wi in rem_idx:
                ew = S_eligs[wi]
                cnt = 0
                for r, bE in enumerate(bins):
                    nb_e = bE & ew
                    if nb_e and cert.common_G_feasible(tuple(bins[:r] + [nb_e] + bins[r+1:])):
                        cnt += 1
                if len(bins) < K:
                    cnt += 1
                if cnt < best_cnt:
                    best_cnt = cnt; best_w = wi
                    if cnt == 0:
                        break
            nr = [x for x in rem_idx if x != best_w]
            ew = S_eligs[best_w]
            subs = []
            for r, bE in enumerate(bins):
                nb_e = bE & ew
                subs.append(build_tree(nr, bins[:r] + [nb_e] + bins[r+1:]))
            if len(bins) < K:
                subs.append(build_tree(nr, bins + [ew]))
            return ["B", best_w, subs]

        try:
            tree = build_tree(list(range(len(S_words))), [])
            # Prune unused cuts to shrink JSON!
            used_c = sorted({ci for p in prunes for ci, _ in p["cuts"]})
            cmap = {old: new for new, old in enumerate(used_c)}
            cuts_used = [cuts[old] for old in used_c]
            for p in prunes:
                p["cuts"] = [[cmap[ci], ic] for ci, ic in p["cuts"]]
            tree_data = {
                "K": K,
                "words": [list(w) for w in S_words],
                "cuts": cuts_used,
                "prunes": prunes,
                "tree": tree,
            }
            print(f"  EXACT ALL-STATE TREE BUILT! |S|={len(S_words)}, used_cuts={len(cuts_used)}, unique_prunes={len(prunes)}, elapsed={time.time()-t0:.1f}s", flush=True)
        except Exception as e:
            print(f"  Exact tree extraction failed: {e}", flush=True)

    payload = {
        "kind": "reversed_real_5x11",
        "source": "followup/real-analogue-game.json",
        "target_K": K,
        "claim": f"min_cover == {K+1} (exact minimum 5) for the 11 reversed real 5x11 settings",
        "at_I_5clique": {
            "words": [list(w) for w in w5],
            "pairs": pairs_I,
        },
        "all_state_proof": tree_data,
    }
    with open(out_path, "w") as f:
        json.dump(payload, f)
    print(f"  Wrote {out_path} ({os.path.getsize(out_path)/1024:.1f} KB)", flush=True)


def build_real2_cert(idx, out_path, K=4, label=None):
    t0 = time.time()
    print(f"=== Building EXACT Z all-state certificate for real2 {idx} (min >= {K+1}) ===", flush=True)
    rays_r, bases_r = E.load_lib("real2")
    used = sorted({r for b in idx for r in bases_r[b]})
    rmap = {r: i for i, r in enumerate(used)}
    irays = []
    for r in used:
        v = rays_r[r].real
        nz = [abs(x) for x in v if abs(x) > 1e-6]
        s = min(nz)
        iv = tuple(int(round(x / s)) for x in v)
        irays.append(ray_i(iv))
    sridx = [tuple(rmap[r] for r in bases_r[b]) for b in idx]
    rvecs = [E.normalize(np.array(v, complex)) for v in irays]
    lines, line_inc, planes = exact_gens_from_int_rays(irays)
    MC = E.MinConfig(rvecs, sridx, precomp_gens=([E.normalize(np.array(v, complex)) for v in lines], line_inc))
    w_res = E.map_W_supports(MC, check_imag=False)
    print(f"  nw={MC.nw}, nr={len(irays)}, nl={len(lines)}, W_R active={w_res['n_active']} supports={ {k: round(v, 5) for k, v in w_res['supports'].items()} }", flush=True)
    active_rsets = [MC.rset_masks[wi] for wi in w_res["active"]]
    cuts = harvest_exact_W_cuts_from_active(irays, sridx, planes, active_rsets)
    print(f"  Harvested {len(cuts)} exact single-word cuts in Z^6", flush=True)
    cert = AllStateRealCertifier(irays, lines, line_inc, planes, cuts)

    # Seed S with dual support at I/3
    cone_I = E.FastCone(MC, G=np.eye(3))
    pm = MC.proj_masks(include_type_iii=(MC.nl <= 140))
    rcg = E.run_cg(MC, cone_I, init_cols=pm, stop_lb=K + 0.5, seconds=30.0, max_iter=120, node_budget=30000, multi_col=6)
    bm = rcg["best_mu"]
    seed_wis = [wi for wi, _ in sorted(bm["supp"], key=lambda t: -t[1])][:8]
    print(f"  CG at I/3: lb={rcg['best_lb']:.4f}, dual_supp={len(bm['supp'])}, taking {len(seed_wis)} seeds", flush=True)

    # Seed pool with dual support + words avoiding e_0^perp, e_1^perp, e_2^perp (NOT covered by std basis [0]!) + smallest
    pool_wis = list(seed_wis)
    seen_w = set(pool_wis)
    # Add diverse words NOT covered by standard basis [0] (missing at least one of x=0, y=0, z=0)
    rng_p = np.random.default_rng(77)
    axis_orth_m = [sum((1 << r) for r, v in enumerate(irays) if v[k] == 0) for k in range(3)]
    nonstd = [wi for wi in range(MC.nw) if any((MC.rset_masks[wi] & am) == 0 for am in axis_orth_m)]
    rng_p.shuffle(nonstd)
    for wi in nonstd[:450]:
        if wi not in seen_w:
            seen_w.add(wi); pool_wis.append(wi)
    small_ord = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    for wi in small_ord[:min(250, MC.nw)]:
        if wi not in seen_w:
            seen_w.add(wi); pool_wis.append(wi)
    # Also try finding a 5-clique in pool at I/3 to use as tighter initial S!
    cl_init = E.find_clique(MC, cone_I, pool_wis[:min(80, len(pool_wis))], K + 1, budget=40000)
    if len(cl_init) >= K + 1:
        print(f"  Found {len(cl_init)}-clique at I/3 for root seeds!", flush=True)
        S_wis = cl_init[:K + 1]
        for wi in S_wis:
            if wi not in seen_w:
                seen_w.add(wi); pool_wis.insert(0, wi)
        S_idx = [pool_wis.index(wi) for wi in S_wis]
    else:
        S_idx = list(range(min(len(seed_wis), K + 2)))
    pool_words = [MC.rep_word(wi) for wi in pool_wis]
    def word_elig(wt):
        rm = 0
        for x, o in enumerate(wt): rm |= 1 << sridx[x][o]
        em = 0
        for li, inc in enumerate(line_inc):
            if inc & rm: em |= 1 << li
        return em | (rm << len(lines))
    pool_e = [word_elig(w) for w in pool_words]
    seen_cut = {tuple(c["H"]) for c in cuts}

    def find_part(s_indices, cap=30000):
        es = [pool_e[i] for i in s_indices]
        nodes = [0]
        def dfs(rem, bins):
            nodes[0] += 1
            if nodes[0] > cap: return ("cap", bins)
            if not rem:
                ok, G = cert.common_G_feasible(tuple(bins), return_G=True)
                return ("ok", (list(bins), G)) if ok else None
            # Forced check
            for wi in rem:
                ew = es[wi]
                for bE in bins:
                    if (bE & ~ew) == 0:
                        return dfs([x for x in rem if x != wi], bins)
            # MRV: pick word with fewest feasible placements in existing bins
            best_wi = None; best_opts = None
            for wi in rem:
                ew = es[wi]
                opts = []
                for r, bE in enumerate(bins):
                    nb = bE & ew
                    if nb and cert.common_G_feasible((nb,)) and cert.common_G_feasible(tuple(bins[:r] + [nb] + bins[r+1:])):
                        opts.append((r, nb))
                if best_opts is None or len(opts) < len(best_opts):
                    best_wi = wi; best_opts = opts
                    if len(opts) == 0 and len(bins) == K:
                        return None
            nr = [x for x in rem if x != best_wi]
            for r, nb in best_opts:
                res = dfs(nr, bins[:r] + [nb] + bins[r+1:])
                if res is not None: return res
            if len(bins) < K:
                res = dfs(nr, bins + [es[best_wi]])
                if res is not None: return res
            return None
        return dfs(list(range(len(es))), []), nodes[0]

    closed = False
    for step in range(45):
        res, nd = find_part(S_idx, cap=30000)
        if res is None:
            print(f"  ALL-STATE CLOSED with |S|={len(S_idx)} words (nodes={nd}, {time.time()-t0:.1f}s)!", flush=True)
            closed = True; break
        if res[0] == "cap":
            print(f"  Hit cap at |S|={len(S_idx)}", flush=True); break
        bins, G = res[1]
        cone_G = E.FastCone(MC, G=G)
        cut_added = False
        for wi in range(MC.nw):
            rm = MC.rset_masks[wi]
            if not cone_G.in_K(rm):
                val, H = cone_G.word_margin_dual(rm)
                if val < -1e-5:
                    pls = [planes[ri] for ri in range(len(irays)) if (rm >> ri) & 1]
                    hi = round_psd_on_planes(E.rvec6(H), pls, scales=(1000, 10000, 100000))
                    if hi is not None and float(np.dot(DW6 * np.array(hi), E.rvec6(G))) < -1e-7 and tuple(hi) not in seen_cut:
                        seen_cut.add(tuple(hi))
                        cuts.append({"word": list(MC.rep_word(wi)), "H": hi})
                        cert = AllStateRealCertifier(irays, lines, line_inc, planes, cuts)
                        print(f"  step {step}: cut added (total {len(cuts)}), val={val:.5f}", flush=True)
                        cut_added = True; break
        if cut_added:
            continue
        best_pi, best_sc = None, -1
        for pi in range(len(pool_words)):
            if pi in S_idx: continue
            ep = pool_e[pi]
            killed = sum(1 for bE in bins if not cone_G.feasible(bE & ep))
            if killed > best_sc:
                best_sc = killed; best_pi = pi
                if killed == len(bins): break
        print(f"  step {step}: |S|={len(S_idx)} add pool[{best_pi}] kills {best_sc}/{len(bins)} at G_diag={np.round(np.diag(G),4).tolist()}", flush=True)
        S_idx.append(best_pi)

    if not closed:
        print(f"  Did not close {idx} over all states.", flush=True)
        return False

    S_words = [pool_words[i] for i in S_idx]
    S_eligs = [pool_e[i] for i in S_idx]
    prunes, prune_map = [], {}

    def get_prune(bins):
        nb = len(bins)
        for sz in range(1, nb + 1):
            for comb in itertools.combinations(range(nb), sz):
                sub = tuple(sorted(bins[r] for r in comb))
                if not cert.common_G_feasible(sub):
                    if sub in prune_map: return prune_map[sub]
                    cobj = cert.certify_infeasible(sub)
                    if cobj is not None:
                        pid = len(prunes); prunes.append(cobj); prune_map[sub] = pid; return pid
        return None

    def build_tree(rem, bins):
        pid = get_prune(bins)
        if pid is not None: return ["P", pid]
        if not rem: raise RuntimeError("Uncertifiable leaf")
        for wi in rem:
            ew = S_eligs[wi]
            for r, bE in enumerate(bins):
                if (bE & ~ew) == 0:
                    return ["F", wi, r, build_tree([x for x in rem if x != wi], bins)]
        best_w, best_cnt = None, 999
        for wi in rem:
            ew = S_eligs[wi]
            cnt = sum(1 for r, bE in enumerate(bins) if (bE & ew) and cert.common_G_feasible(tuple(bins[:r] + [bE & ew] + bins[r+1:])))
            if len(bins) < K: cnt += 1
            if cnt < best_cnt:
                best_cnt = cnt; best_w = wi
                if cnt == 0: break
        nr = [x for x in rem if x != best_w]
        ew = S_eligs[best_w]
        subs = [build_tree(nr, bins[:r] + [bE & ew] + bins[r+1:]) for r, bE in enumerate(bins)]
        if len(bins) < K: subs.append(build_tree(nr, bins + [ew]))
        return ["B", best_w, subs]

    tree = build_tree(list(range(len(S_words))), [])
    used_c = sorted({ci for p in prunes for ci, _ in p["cuts"]})
    cmap = {old: new for new, old in enumerate(used_c)}
    cuts_used = [cuts[old] for old in used_c]
    for p in prunes:
        p["cuts"] = [[cmap[ci], ic] for ci, ic in p["cuts"]]
    payload = {
        "kind": "real2_projective",
        "label": label or f"real2_{'-'.join(map(str, idx))}",
        "idx": list(idx),
        "int_rays": [list(v) for v in irays],
        "settings_ridx": [list(s) for s in sridx],
        "target_K": K,
        "all_state_proof": {
            "K": K,
            "words": [list(w) for w in S_words],
            "cuts": cuts_used,
            "prunes": prunes,
            "tree": tree,
        },
    }
    with open(out_path, "w") as f:
        json.dump(payload, f)
    print(f"  Wrote {out_path} ({os.path.getsize(out_path)/1024:.1f} KB), |S|={len(S_words)}, cuts={len(cuts_used)}, prunes={len(prunes)}, t={time.time()-t0:.1f}s", flush=True)
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["rev5x11", "real9_0", "real9_ext11", "all"], default="all")
    args = ap.parse_args()
    cdir = os.path.join(HERE, "certs")
    os.makedirs(cdir, exist_ok=True)
    if args.mode in ("rev5x11", "all"):
        build_reversed_real5x11_cert(os.path.join(cdir, "cert_rev_real5x11.json"), K=4)
    if args.mode in ("real9_0", "all"):
        build_real2_cert([0, 1, 2, 3, 4, 5, 6, 7, 12, 13], os.path.join(cdir, "cert_real9_plus0.json"), K=4, label="REAL9+[0]")
        build_real2_cert([1, 2, 3, 4, 5, 6, 7, 12, 13], os.path.join(cdir, "cert_real9_k5.json"), K=5, label="REAL9_lb6")
    if args.mode == "real9_ext11":
        # All 11 O(3,Z) orbits of REAL9 + 2 in real2!
        import run_controls_and_real as RCR
        perms = RCR.o3z_basis_perms_real2()
        others = [b for b in range(26) if b not in RCR.REAL9]
        o11 = RCR.orbits_under([RCR.REAL9 + list(c) for c in itertools.combinations(others, 2)], perms)
        for rep, sz in o11:
            extra = [b for b in rep if b not in RCR.REAL9]
            op = os.path.join(cdir, f"cert_real11_{extra[0]}_{extra[1]}.json")
            if os.path.exists(op):
                print(f"  Skipping existing {op}", flush=True)
                continue
            build_real2_cert(list(rep), op, K=4, label=f"REAL9+{extra} (sz={sz})")
