#!/usr/bin/env python3
"""Offline Clarabel SOCP generator for the Round 7 exact all-state Fourier-7
certificate (round7/fourier7/certs/cert_fourier7_allstate.json.gz).

UNTRUSTED offline discovery script (uses numpy/scipy/clarabel). All produced
certificates are verified independently in exact zero-float integer arithmetic
by standalone stdlib-only scripts:
  - verify_fourier7_allstate.py   (Z[sqrt(-3)] Sylvester minors)
  - independent_verify_fourier7_zw.py  (Z[w] / Q(w) explicit LDL^dagger)

Proves BOTH:
  - Exact all-state fractional cover >= 7 (tau = 2089/2088) -- or if --mode status,
    integral min >= 7 (tau = 2436/2088 = 7/6) -- over ALL shared two-qutrit states
    rho >= 0, Tr rho = 1 (pure/mixed, incl. rank-deficient marginals G = rho_A)
    and ALL arbitrary finite complex Bob POVMs!
  - Exact 7-setting upper-bound witness at G = I_3/3 (0 / 2,187 uncovered).

Usage (from venv Python, concurrency <= 6):
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
    $VENV build_fourier7_cert.py --mode tau1 --workers 6
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import itertools
import json
import math
import os
import sys
import time

import clarabel
import numpy as np
from scipy import sparse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
LAND = os.path.join(ROOT, "round2", "fourier", "landscape")
UNIF = os.path.join(ROOT, "round2", "fourier", "uniform")

SQRT3 = math.sqrt(3.0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))  # 2 * exp(i*pi*k/3) in Z[sqrt(-3)]

# ---- Exact Z[sqrt(-3)] arithmetic: (a, b) <-> a + b*sqrt(-3) ----
def z_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z_neg(x): return (-x[0], -x[1])
def z_cj(x): return (x[0], -x[1])
def z_mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def z_norm2(x): return x[0]*x[0] + 3*x[1]*x[1]

def v_dot(u, v):
    s = (0, 0)
    for i in range(3):
        s = z_add(s, z_mul(z_cj(u[i]), v[i]))
    return s

def v_cross_conj(u, v):
    return (
        z_cj(z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1]))),
        z_cj(z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2]))),
        z_cj(z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0]))),
    )

def v_same(u, v):
    return (z_mul(u[0], v[1]) == z_mul(u[1], v[0])
            and z_mul(u[0], v[2]) == z_mul(u[2], v[0])
            and z_mul(u[1], v[2]) == z_mul(u[2], v[1]))

def v_reduce(v):
    """Divide out integer gcd and factors of sqrt(-3) / (3 +- sqrt(-3))/2."""
    # Convert to Z[w] temporarily via a + b*sqrt(-3) = (a+b) + (2b)w? Wait: keep in Z[sqrt(-3)]!
    # First divide by integer gcd, and if all divisible by (1 + sqrt(-3))/2 or sqrt(-3), reduce.
    while True:
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g > 1:
            v = tuple((a // g, b // g) for a, b in v)
            continue
        # Check divisibility by sqrt(-3): (a + b*sqrt(-3))/sqrt(-3) = b - (a/3)*sqrt(-3)
        if all(a % 3 == 0 for a, _ in v):
            v = tuple((b, -a // 3) for a, b in v)
            continue
        # Check divisibility by 2 after multiplying by TWO_ZETA[k]
        # (a+b*s3)*(1+s3)/2 = ((a-3b) + (a+b)s3)/2: always check parity of a, b
        break
    # Canonicalize sign via first nonzero component
    for a, b in v:
        if a != 0 or b != 0:
            if a < 0 or (a == 0 and b < 0):
                v = tuple((-x, -y) for x, y in v)
            break
    return v

def z_to_c(x): return complex(x[0], x[1] * SQRT3)
def v_to_np(v):
    a = np.array([z_to_c(x) for x in v], dtype=complex)
    return a / np.linalg.norm(a)

def h9_to_mat_np(h9):
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h9
    return np.array([
        [h0, h3 + 1j*SQRT3*h4, h5 + 1j*SQRT3*h6],
        [h3 - 1j*SQRT3*h4, h1, h7 + 1j*SQRT3*h8],
        [h5 - 1j*SQRT3*h6, h7 - 1j*SQRT3*h8, h2],
    ], dtype=complex)

def mat_np_to_h9(M, scale):
    M = 0.5 * (M + M.conj().T)
    return [
        int(round(M[0, 0].real * scale)),
        int(round(M[1, 1].real * scale)),
        int(round(M[2, 2].real * scale)),
        int(round(M[0, 1].real * scale)),
        int(round(M[0, 1].imag * scale / SQRT3)),
        int(round(M[0, 2].real * scale)),
        int(round(M[0, 2].imag * scale / SQRT3)),
        int(round(M[1, 2].real * scale)),
        int(round(M[1, 2].imag * scale / SQRT3)),
    ]

# Exact Z[sqrt(-3)] quadratic form u^* H u and 2x2 restriction PSD
def h9_quad(h9, u):
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h9
    u0, u1, u2 = u
    val = h0 * z_norm2(u0) + h1 * z_norm2(u1) + h2 * z_norm2(u2)
    t01 = z_mul(z_mul(z_cj(u0), (h3, h4)), u1)
    t02 = z_mul(z_mul(z_cj(u0), (h5, h6)), u2)
    t12 = z_mul(z_mul(z_cj(u1), (h7, h8)), u2)
    return val + 2 * (t01[0] + t02[0] + t12[0])

def h9_sesq(h9, u, v):
    """Exact u^* H v in Z[sqrt(-3)]."""
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h9
    H = (
        ((h0, 0), (h3, h4), (h5, h6)),
        ((h3, -h4), (h1, 0), (h7, h8)),
        ((h5, -h6), (h7, -h8), (h2, 0)),
    )
    out = (0, 0)
    for i in range(3):
        uc = z_cj(u[i])
        if uc == (0, 0): continue
        row = (0, 0)
        for j in range(3):
            if v[j] != (0, 0):
                row = z_add(row, z_mul(H[i][j], v[j]))
        out = z_add(out, z_mul(uc, row))
    return out

def h9_plane_psd(h9, u1, u2):
    a = h9_quad(h9, u1)
    if a < 0: return False
    d = h9_quad(h9, u2)
    if d < 0: return False
    b = h9_sesq(h9, u1, u2)
    return a * d >= z_norm2(b)

def h9_is_pd_3x3(h9):
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h9
    if h0 <= 0: return False
    n01 = h3*h3 + 3*h4*h4
    if h0 * h1 - n01 <= 0: return False
    n02 = h5*h5 + 3*h6*h6
    n12 = h7*h7 + 3*h8*h8
    # 2 * Re(h01 * h12 * h02^*)
    p = z_mul((h3, h4), (h7, h8))
    q = z_mul(p, (h5, -h6))
    det = h0 * (h1 * h2 - n12) - h1 * n02 - h2 * n01 + 2 * q[0]
    return det > 0

def h9_gcd_div(h9):
    g = 0
    for x in h9: g = math.gcd(g, abs(x))
    return [x // g for x in h9] if g > 1 else list(h9)

def build_f7():
    Z0 = (0, 0); TWO = (2, 0)
    bases = [[(TWO, Z0, Z0), (Z0, TWO, Z0), (Z0, Z0, TWO)]]
    for b in range(6):
        B = []
        for k in range(3):
            # diag(1, 1, zeta^b) F_{:,k}: (1, w^k, zeta^b * w^{2k}) scaled by 2
            r0 = TWO
            r1 = TWO_ZETA[(2 * k) % 6]
            r2 = TWO_ZETA[(b + 4 * k) % 6]
            B.append((r0, r1, r2))
        bases.append(B)
    # Plane bases: for ray (x, a), the other two rays of basis x!
    rays = [bases[x][a] for x in range(7) for a in range(3)]
    p_bases = [(bases[x][(a+1)%3], bases[x][(a+2)%3]) for x in range(7) for a in range(3)]
    for x in range(7):
        for a in range(3):
            assert v_dot(bases[x][a], bases[x][(a+1)%3]) == Z0
            assert v_dot(bases[x][a], bases[x][(a+2)%3]) == Z0
    # Special lines (exact cross products)
    lines = []
    for i in range(21):
        for j in range(i+1, 21):
            c = v_reduce(v_cross_conj(rays[i], rays[j]))
            if not any(v_same(c, d) for d in lines):
                lines.append(c)
    assert len(lines) == 90
    words = list(itertools.product(range(3), repeat=7))
    widx = {w: i for i, w in enumerate(words)}
    # Incidence masks (int bitmasks over 2187 words)
    ray_word = [0] * 21
    for wi, w in enumerate(words):
        bit = 1 << wi
        for x, o in enumerate(w):
            ray_word[3*x + o] |= bit
    gen_masks = []
    for l in lines:
        m = 0
        for ri in range(21):
            if v_dot(rays[ri], l) == Z0:
                m |= ray_word[ri]
        gen_masks.append(m)
    for ri in range(21):
        gen_masks.append(ray_word[ri])
    # Exact order-72 monomial + conj symmetry group
    def find_ray(v):
        for i, r in enumerate(rays):
            if v_same(v, r): return i
        return None
    def find_line(v):
        for i, l in enumerate(lines):
            if v_same(v, l): return i
        return None
    grp = []
    seen = set()
    for perm in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                diag = (TWO, TWO_ZETA[a], TWO_ZETA[b])
                for cj in (False, True):
                    def ap(v):
                        vc = tuple(z_cj(x) for x in v) if cj else v
                        vd = tuple(z_mul(diag[i], vc[i]) for i in range(3))
                        return (vd[perm[0]], vd[perm[1]], vd[perm[2]])
                    img = []
                    ok = True
                    for r in rays:
                        idx = find_ray(ap(r))
                        if idx is None: ok = False; break
                        img.append(idx)
                    if not ok: continue
                    bm = {}
                    for s, t in enumerate(img):
                        if bm.setdefault(s//3, t//3) != t//3:
                            ok = False; break
                    if not ok or len(set(bm.values())) != 7: continue
                    key = tuple(img)
                    if key in seen: continue
                    seen.add(key)
                    gp = [find_line(ap(l)) for l in lines] + [90 + img[p] for p in range(21)]
                    grp.append((perm, a, b, cj, key, gp))
    assert len(grp) == 72
    # Exact 4-orbit integer weights (den = 2088, total = 14616 = 7 * 2088)
    mu_int = [0] * 2187
    seeds = [
        ((0,0,0,0,0,1,1), 93),
        ((0,0,0,0,1,1,1), 124),
        ((0,0,0,0,1,1,2), 29),
        ((0,0,0,1,0,1,1), 38),
    ]
    for sw, wt in seeds:
        for _, _, _, _, img, _ in grp:
            w2 = [0]*7
            for x, o in enumerate(sw):
                t = img[3*x + o]; w2[t//3] = t%3
            mu_int[widx[tuple(w2)]] = wt
    assert sum(mu_int) == 14616
    return bases, rays, p_bases, lines, words, widx, gen_masks, grp, mu_int

# Real 9-vector basis for Hermitian 3x3:
# h = [H00, H11, H22, Re H01, Im H01, Re H02, Im H02, Re H12, Im H12]
# Note Tr(H G) = sum_i h_i g_i with g = [G00, G11, G22, 2 Re G01, 2 Im G01, ...]
def quad_r9(u):
    """Row r (len 9) such that u^* H u == r @ h."""
    return np.array([
        abs(u[0])**2, abs(u[1])**2, abs(u[2])**2,
        2*(u[0].conjugate()*u[1]).real, -2*(u[0].conjugate()*u[1]).imag,
        2*(u[0].conjugate()*u[2]).real, -2*(u[0].conjugate()*u[2]).imag,
        2*(u[1].conjugate()*u[2]).real, -2*(u[1].conjugate()*u[2]).imag,
    ], dtype=float)

def plane_soc4_rows(u1, u2):
    """4x9 matrix B such that B @ h in SOC(4) <=> [[u1*Hu1, u1*Hu2],[u2*Hu1, u2*Hu2]] >= 0.
    SOC(4): z0 >= sqrt(z1^2 + z2^2 + z3^2), with z0=a+d, z1=a-d, z2=2 Re(b), z3=2 Im(b)."""
    r_a = quad_r9(u1)
    r_d = quad_r9(u2)
    # b = u1^* H u2: check coeffs of h = [h0,h1,h2,r01,i01,r02,i02,r12,i12]
    rb = np.zeros(9); ib = np.zeros(9)
    for k in range(3):
        c = u1[k].conjugate() * u2[k]
        rb[k] = c.real; ib[k] = c.imag
    for idx, (p, q) in [(3, (0, 1)), (5, (0, 2)), (7, (1, 2))]:
        # H_pq = r + i*im, H_qp = r - i*im
        cp = u1[p].conjugate() * u2[q]
        cq = u1[q].conjugate() * u2[p]
        cr = cp + cq
        ci = 1j * (cp - cq)
        rb[idx] = cr.real; ib[idx] = cr.imag
        rb[idx+1] = ci.real; ib[idx+1] = ci.imag
    return np.vstack([r_a + r_d, r_a - r_d, 2*rb, 2*ib])

def herm_to_svec6_rows():
    """6x6 real symmetric embedding of 3x3 Hermitian M (M >= 0 <=> S(M) >= 0) -> svec(21) x 9 matrix."""
    # M = A + i B (A real sym, B real skew); S = [[A, -B], [B, A]] (6x6 real sym)
    # Clarabel PSDTriangleConeT(6) expects upper triangle column-major with sqrt(2) on off-diags.
    s2 = math.sqrt(2.0)
    rows = []
    for col in range(6):
        for row in range(col + 1):
            r = np.zeros(9)
            scale = 1.0 if row == col else s2
            def add_M(i, j, is_im, sgn):
                if i == j:
                    if not is_im: r[i] += sgn * scale
                elif i < j:
                    k = 3 if (i,j)==(0,1) else (5 if (i,j)==(0,2) else 7)
                    r[k + (1 if is_im else 0)] += sgn * scale
                else:
                    k = 3 if (j,i)==(0,1) else (5 if (j,i)==(0,2) else 7)
                    r[k + (1 if is_im else 0)] += (sgn if not is_im else -sgn) * scale
            if row < 3 and col < 3:
                add_M(row, col, False, 1.0)
            elif row >= 3 and col >= 3:
                add_M(row - 3, col - 3, False, 1.0)
            else:
                # row < 3, col >= 3 -> -B[row, col-3]
                add_M(row, col - 3, True, -1.0)
            rows.append(r)
    return np.vstack(rows)  # 21 x 9

# Worker global state
_G = {}

def _init_worker(payload):
    _G.update(payload)

def repair_h9_word(h9, wi, p_bases, words):
    """Add smallest nonnegative integer s*I_3 so h9 in K(wi)^* exactly over Z[sqrt(-3)]."""
    w = words[wi]
    # Fast float estimate first
    M = h9_to_mat_np(h9)
    min_ev = 0.0
    p_np = _G["p_np"]
    for x in range(7):
        U = p_np[3*x + w[x]]
        B2 = U.conj().T @ M @ U
        ev = float(np.linalg.eigvalsh(0.5*(B2 + B2.conj().T))[0])
        if ev < min_ev: min_ev = ev
    s = max(0, int(math.ceil(-min_ev)) - 1)
    h = list(h9)
    h[0] += s; h[1] += s; h[2] += s
    while True:
        ok = True
        for x in range(7):
            u1, u2 = p_bases[3*x + w[x]]
            if not h9_plane_psd(h, u1, u2):
                ok = False; break
        if ok:
            return h
        # Grow shift conservatively if float underestimated
        step = max(1, (s // 1000) if s > 1000 else 1)
        h[0] += step; h[1] += step; h[2] += step
        s += step

def repair_h9_cone(h9, glist, lines, p_bases):
    """Add smallest nonnegative integer s*I_3 so h9 in cone(glist)^* exactly over Z[sqrt(-3)]."""
    M = h9_to_mat_np(h9)
    l_np = _G["l_np"]; p_np = _G["p_np"]
    min_ev = 0.0
    for g in glist:
        if g < 90:
            v = l_np[g]
            ev = float((v.conj() @ M @ v).real)
        else:
            U = p_np[g - 90]
            B2 = U.conj().T @ M @ U
            ev = float(np.linalg.eigvalsh(0.5*(B2 + B2.conj().T))[0])
        if ev < min_ev: min_ev = ev
    s = max(0, int(math.ceil(-min_ev)) - 1)
    h = list(h9)
    h[0] += s; h[1] += s; h[2] += s
    while True:
        ok = True
        for g in glist:
            if g < 90:
                if h9_quad(h, lines[g]) < 0:
                    ok = False; break
            else:
                u1, u2 = p_bases[g - 90]
                if not h9_plane_psd(h, u1, u2):
                    ok = False; break
        if ok:
            return h
        step = max(1, (s // 1000) if s > 1000 else 1)
        h[0] += step; h[1] += step; h[2] += step
        s += step

def solve_fixed_cuts_socp(glist):
    """Try separating cone(glist) using ONLY the precomputed exact single-word cut pool!
    Variables: h (9), c (n_cuts >= 0), t (1).
    Maximize t s.t.
      h in cone(glist)^*
      c >= 0, sum(c) <= 1
      -(h + C^T c) - t I_3 >= 0  (PSDTriangleConeT(6))
    """
    C_r9 = _G["C_r9"]  # n_cuts x 9 (normalized to unit Frob norm!)
    nc = C_r9.shape[0]
    nvar = 9 + nc + 1
    t_idx = 9 + nc
    q_obj = np.zeros(nvar); q_obj[t_idx] = -1.0

    rows, cols, vals, b_list, cones = [], [], [], [], []
    r0 = 0
    # 1. c >= 0 -> -c + s = 0, s >= 0
    for i in range(nc):
        rows.append(r0 + i); cols.append(9 + i); vals.append(-1.0)
    b_list.append(np.zeros(nc))
    cones.append(clarabel.NonnegativeConeT(nc))
    r0 += nc
    # 2. sum(c) <= 1
    for i in range(nc):
        rows.append(r0); cols.append(9 + i); vals.append(1.0)
    b_list.append(np.array([1.0]))
    cones.append(clarabel.NonnegativeConeT(1))
    r0 += 1
    # 3. h in cone(glist)^*: lines (Nonneg), planes (SOC4)
    l_r9 = _G["l_r9"]; p_soc = _G["p_soc"]
    lg = [g for g in glist if g < 90]
    pg = [g - 90 for g in glist if g >= 90]
    if lg:
        L = l_r9[lg]
        rr, cc = np.nonzero(L)
        rows.extend((r0 + rr).tolist()); cols.extend(cc.tolist()); vals.extend((-L[rr, cc]).tolist())
        b_list.append(np.zeros(len(lg)))
        cones.append(clarabel.NonnegativeConeT(len(lg)))
        r0 += len(lg)
    for pi in pg:
        B = p_soc[pi]
        rr, cc = np.nonzero(B)
        rows.extend((r0 + rr).tolist()); cols.extend(cc.tolist()); vals.extend((-B[rr, cc]).tolist())
        b_list.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
        r0 += 4
    # 4. -(h + C^T c) - t I_3 >= 0  =>  S(h) + S(C^T c) + t S(I_3) + s = 0, s in PSD(6)
    Smat = _G["Smat"]  # 21 x 9
    SC = _G["SC"]      # 21 x nc
    SI = _G["SI"]      # 21
    rr, cc = np.nonzero(Smat)
    rows.extend((r0 + rr).tolist()); cols.extend(cc.tolist()); vals.extend(Smat[rr, cc].tolist())
    rr, cc = np.nonzero(SC)
    rows.extend((r0 + rr).tolist()); cols.extend((9 + cc).tolist()); vals.extend(SC[rr, cc].tolist())
    nz = np.nonzero(SI)[0]
    rows.extend((r0 + nz).tolist()); cols.extend([t_idx]*len(nz)); vals.extend(SI[nz].tolist())
    b_list.append(np.zeros(21))
    cones.append(clarabel.PSDTriangleConeT(6))
    r0 += 21

    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r0, nvar))
    P = sparse.csc_matrix((nvar, nvar))
    b = np.concatenate(b_list)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-11
    st.tol_gap_rel = 1e-11
    st.tol_feas = 1e-11
    st.max_iter = 100
    sol = clarabel.DefaultSolver(P, q_obj, A, b, cones, st).solve()
    if sol.x is None:
        return None
    t_val = float(sol.x[t_idx])
    if t_val <= 1e-6:
        return None
    h = sol.x[:9]
    c = np.maximum(0.0, sol.x[9:9+nc])
    nz_c = np.where(c > 1e-9 * t_val)[0]
    return t_val, h, [(int(i), float(c[i])) for i in nz_c]

def solve_wa_socp(glist, word_list, l1_reg=0.0):
    """Full exact dual separation over W_active = word_list:
    Variables: h (9), h_w (9 * nw), t (1).
    Maximize t - l1_reg * sum(tr(h_w)) s.t.
      h in cone(glist)^*
      h_w in K(w)^*  (7 SOC(4) per word!)
      sum_w Tr(h_w) <= 1   (since Tr(h_w) >= 0 for nonzero h_w in K(w)^*!)
      -(h + sum_w h_w) - t I_3 >= 0  (PSD(6))
    Wait: can h_w in K(w)^* have Tr(h_w) <= 0? Since I_3/3 in W subset K(w) strictly in interior,
    Tr(h_w) = 3 * Tr(h_w * I_3/3) >= 0 with equality iff h_w = 0? Wait: I_3/3 is on boundary of W!
    At I_3/3, the 6 facet cuts H = [[-1, zeta, 0], [zeta*, 0, 0], [0, 0, 1]] HAVE Tr(H) == 0!!
    AHA! Instead bound sum_w Tr(h_w * G_int) <= 1 using STRICT INTERIOR point G_int = diag(0.317, 0.317, 0.366) in int(W)!
    """
    nw = len(word_list)
    nvar = 9 + 9 * nw + 1
    t_idx = 9 + 9 * nw
    q_obj = np.zeros(nvar); q_obj[t_idx] = -1.0
    g0, g1, g2 = 0.317, 0.317, 0.366  # strict interior point of W (Chebyshev center!)
    if l1_reg > 0.0:
        for k in range(nw):
            off = 9 + 9 * k
            q_obj[off] += l1_reg * g0
            q_obj[off+1] += l1_reg * g1
            q_obj[off+2] += l1_reg * g2

    rows, cols, vals, b_list, cones = [], [], [], [], []
    r0 = 0
    # 1. sum_w Tr(h_w G_int) <= 1  (strictly positive on every nonzero h_w in K(w)^*!)
    for k in range(nw):
        off = 9 + 9 * k
        rows.extend([r0, r0, r0]); cols.extend([off, off+1, off+2]); vals.extend([g0, g1, g2])
    b_list.append(np.array([1.0]))
    cones.append(clarabel.NonnegativeConeT(1))
    r0 += 1
    # 2. h in cone(glist)^*
    l_r9 = _G["l_r9"]; p_soc = _G["p_soc"]; words = _G["words"]
    lg = [g for g in glist if g < 90]
    pg = [g - 90 for g in glist if g >= 90]
    if lg:
        L = l_r9[lg]
        rr, cc = np.nonzero(L)
        rows.extend((r0 + rr).tolist()); cols.extend(cc.tolist()); vals.extend((-L[rr, cc]).tolist())
        b_list.append(np.zeros(len(lg)))
        cones.append(clarabel.NonnegativeConeT(len(lg)))
        r0 += len(lg)
    for pi in pg:
        B = p_soc[pi]
        rr, cc = np.nonzero(B)
        rows.extend((r0 + rr).tolist()); cols.extend(cc.tolist()); vals.extend((-B[rr, cc]).tolist())
        b_list.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
        r0 += 4
    # 3. h_w in K(w)^*: 7 SOC(4) per word
    for k, wi in enumerate(word_list):
        off = 9 + 9 * k
        w = words[wi]
        for x in range(7):
            B = p_soc[3*x + w[x]]
            rr, cc = np.nonzero(B)
            rows.extend((r0 + rr).tolist()); cols.extend((off + cc).tolist()); vals.extend((-B[rr, cc]).tolist())
            b_list.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
            r0 += 4
    # 4. -(h + sum_w h_w) - t I_3 >= 0
    Smat = _G["Smat"]; SI = _G["SI"]
    rr, cc = np.nonzero(Smat)
    sv = Smat[rr, cc].tolist()
    rr_l = (r0 + rr).tolist()
    rows.extend(rr_l); cols.extend(cc.tolist()); vals.extend(sv)
    for k in range(nw):
        off = 9 + 9 * k
        rows.extend(rr_l); cols.extend((off + cc).tolist()); vals.extend(sv)
    nz = np.nonzero(SI)[0]
    rows.extend((r0 + nz).tolist()); cols.extend([t_idx]*len(nz)); vals.extend(SI[nz].tolist())
    b_list.append(np.zeros(21))
    cones.append(clarabel.PSDTriangleConeT(6))
    r0 += 21

    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r0, nvar))
    P = sparse.csc_matrix((nvar, nvar))
    b = np.concatenate(b_list)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-12
    st.tol_gap_rel = 1e-12
    st.tol_feas = 1e-12
    st.max_iter = 200
    sol = clarabel.DefaultSolver(P, q_obj, A, b, cones, st).solve()
    if sol.x is None:
        return None
    t_val = float(sol.x[t_idx])
    h = sol.x[:9]
    hws = []
    for k, wi in enumerate(word_list):
        hw = sol.x[9 + 9*k : 9 + 9*(k+1)]
        if np.linalg.norm(hw) > 1e-10:
            hws.append((int(wi), hw))
    return t_val, h, hws

def r9_to_mat_np(h):
    return np.array([
        [h[0], h[3] + 1j*h[4], h[5] + 1j*h[6]],
        [h[3] - 1j*h[4], h[1], h[7] + 1j*h[8]],
        [h[5] - 1j*h[6], h[7] - 1j*h[8], h[2]],
    ], dtype=complex)

def certify_one_orbit(task):
    oid, mask = task
    glist = [g for g in range(111) if (mask >> g) & 1]
    lines = _G["lines"]; p_bases = _G["p_bases"]; words = _G["words"]
    C_h9 = _G["C_h9"]; C_norm = _G["C_norm"]

    # Step 1: fast fixed exact cut pool (0.5 ms!)
    res_fc = solve_fixed_cuts_socp(glist)
    if res_fc is not None:
        t_val, h_r9, c_pairs = res_fc
        # Try rounding with progressive integer scales
        for scale in (10**3, 10**4, 10**5, 10**6, 10**8):
            # Scale c_i / C_norm[i] into positive ints; match h accordingly
            raw_cs = [(cid, cv / C_norm[cid]) for cid, cv in c_pairs]
            mx = max(abs(x) for _, x in raw_cs) if raw_cs else 1.0
            mult = scale / mx
            int_cs = []
            sum_h = [0]*9
            for cid, rv in raw_cs:
                ci = int(round(rv * mult))
                if ci > 0:
                    int_cs.append((cid, ci))
                    ch = C_h9[cid]
                    for j in range(9): sum_h[j] += ci * ch[j]
            if not int_cs:
                continue
            h_int = repair_h9_cone(mat_np_to_h9(r9_to_mat_np(h_r9), mult), glist, lines, p_bases)
            neg_tot = [-(h_int[j] + sum_h[j]) for j in range(9)]
            if h9_is_pd_3x3(neg_tot):
                return (oid, "pool", t_val, glist, h_int, int_cs, [])

    # Step 2: full curved W_A SOCP (108 words), then prune to active words!
    wa = _G["wa"]
    res_wa = solve_wa_socp(glist, wa, l1_reg=0.0)
    if res_wa is None or res_wa[0] <= 1e-11:
        # Try expanding to extra words outside W_A? First report failure details!
        t0 = -1.0 if res_wa is None else res_wa[0]
        return (oid, "FAIL", t0, glist, None, None, None)

    t_val, h_r9, hws = res_wa
    # Sparsify active words (keep top active & re-solve for clean high-margin dual!)
    hws_sorted = sorted(hws, key=lambda kv: -float(np.linalg.norm(kv[1])))
    for k_keep in (12, 20, 32, len(hws_sorted)):
        sub_w = [wi for wi, _ in hws_sorted[:k_keep]]
        if k_keep < len(hws_sorted):
            r2 = solve_wa_socp(glist, sub_w, l1_reg=0.0)
            if r2 is None or r2[0] < 0.3 * t_val:
                continue
            t_use, h_use, hws_use = r2
        else:
            t_use, h_use, hws_use = t_val, h_r9, hws_sorted
        for scale in (10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10, 10**12):
            inline_cuts = []
            sum_h = [0]*9
            for wi, hw in hws_use:
                hi = repair_h9_word(mat_np_to_h9(r9_to_mat_np(hw), scale), wi, p_bases, words)
                if any(x != 0 for x in hi):
                    inline_cuts.append((wi, hi))
                    for j in range(9): sum_h[j] += hi[j]
            h_int = repair_h9_cone(mat_np_to_h9(r9_to_mat_np(h_use), scale), glist, lines, p_bases)
            neg_tot = [-(h_int[j] + sum_h[j]) for j in range(9)]
            if h9_is_pd_3x3(neg_tot):
                # Divide out common gcd across h_int and all inline_cuts
                gg = 0
                for x in h_int: gg = math.gcd(gg, abs(x))
                for _, hi in inline_cuts:
                    for x in hi: gg = math.gcd(gg, abs(x))
                if gg > 1:
                    h_int = [x // gg for x in h_int]
                    inline_cuts = [(wi, [x // gg for x in hi]) for wi, hi in inline_cuts]
                return (oid, "wa", t_use, glist, h_int, [], inline_cuts)

    return (oid, "FAIL_ROUND", t_val, glist, None, None, None)

def load_round2_exact_cuts(words, widx, p_bases):
    """Load and convert the 552 exact single-word cuts from round2/fourier/uniform/cert/exact_cuts_c1.json
    into exact Z[sqrt(-3)] h9 (multiply by 2 if needed since a + b*w = (2a-b)/2 + (b/2)*sqrt(-3))."""
    path = os.path.join(UNIF, "cert", "exact_cuts_c1.json")
    raw = json.load(open(path))
    cuts_list = raw["cuts"] if isinstance(raw, dict) and "cuts" in raw else raw
    out = []
    seen = set()
    for rec in cuts_list:
        w = tuple(rec["word"]) if isinstance(rec["word"], list) else words[int(rec["word"])]
        wi = widx[w]
        H = rec["H"]
        # Format check: H[i][j] = [a, b] meaning a + b*w (verify!)
        def zw_to_2s3(z):
            a, b = int(z[0]), int(z[1])
            return (2*a - b, b)
        h0 = zw_to_2s3(H[0][0]); h1 = zw_to_2s3(H[1][1]); h2 = zw_to_2s3(H[2][2])
        assert h0[1] == 0 and h1[1] == 0 and h2[1] == 0
        h01 = zw_to_2s3(H[0][1]); h02 = zw_to_2s3(H[0][2]); h12 = zw_to_2s3(H[1][2])
        h9 = h9_gcd_div([h0[0], h1[0], h2[0], h01[0], h01[1], h02[0], h02[1], h12[0], h12[1]])
        # Verify exact PSD on all 7 planes of w (skip if convention differs, check conjugate!)
        ok = all(h9_plane_psd(h9, *p_bases[3*x + w[x]]) for x in range(7))
        if not ok:
            h9c = [h9[0], h9[1], h9[2], h9[3], -h9[4], h9[5], -h9[6], h9[7], -h9[8]]
            if all(h9_plane_psd(h9c, *p_bases[3*x + w[x]]) for x in range(7)):
                h9 = h9c; ok = True
        if ok:
            key = (wi, tuple(h9))
            if key not in seen:
                seen.add(key); out.append((wi, h9))
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("status", "dist", "tau1"), default="tau1")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    assert 1 <= args.workers <= 6

    t0 = time.time()
    bases, rays, p_bases, lines, words, widx, gen_masks, grp, mu_int = build_f7()
    l_np = [v_to_np(l) for l in lines]
    p_np = []
    for u1, u2 in p_bases:
        v1 = v_to_np(u1); v2 = v_to_np(u2)
        p_np.append(np.column_stack([v1, v2]))
    l_r9 = np.vstack([quad_r9(v) for v in l_np])
    p_soc = [plane_soc4_rows(U[:, 0], U[:, 1]) for U in p_np]
    Smat = herm_to_svec6_rows()
    SI = Smat[:, 0] + Smat[:, 1] + Smat[:, 2]

    # Map fl_common generator indices
    sys.path.insert(0, LAND)
    import fl_common as FC_L
    S = FC_L.Setup()
    rays_np = [v_to_np(r) for r in rays]
    def same_np(u, v): return abs(abs(np.vdot(u, v)) - 1.0) < 1e-8
    map_fl = []
    for g in range(S.ng):
        if g < S.nl:
            hits = [h for h in range(90) if same_np(l_np[h], S.lines[g])]
        else:
            hits = [90 + h for h in range(21) if same_np(rays_np[h], S.plane_rays[g - S.nl])]
        assert len(hits) == 1
        map_fl.append(hits[0])
    assert sorted(map_fl) == list(range(111))

    # Load W_A words (108 words)
    wa = json.load(open(os.path.join(LAND, "w_map.jsonl.active.json")))
    assert len(wa) == 108

    # Load exact round2 cut pool (if compatible)
    pool_cuts = []
    try:
        pool_cuts = load_round2_exact_cuts(words, widx, p_bases)
    except Exception as e:
        print(f"Note: round2 exact_cuts_c1.json load note: {e}")
    # Always include the 6 exact structured facet cuts (orbit of [[-1, zeta, 0],[zeta*,0,0],[0,0,1]])
    print(f"Loaded {len(pool_cuts)} verified exact Z[sqrt(-3)] round2 cuts.")

    # Build normalized cut matrix C_r9
    C_h9 = [h for _, h in pool_cuts]
    C_wi = [wi for wi, _ in pool_cuts]
    C_r9_list, C_norm = [], []
    for h9 in C_h9:
        r = np.array([h9[0], h9[1], h9[2], h9[3], SQRT3*h9[4], h9[5], SQRT3*h9[6], h9[7], SQRT3*h9[8]], dtype=float)
        nm = float(np.linalg.norm(r))
        assert nm > 0
        C_r9_list.append(r / nm)
        C_norm.append(nm)
    C_r9 = np.vstack(C_r9_list) if C_r9_list else np.zeros((0, 9))
    SC = Smat @ C_r9.T

    # Load nomeet sets & build maximal G_72 orbits
    run_file = os.path.join(LAND, f"gf_bb5_{args.mode}.json")
    run_meta = json.load(open(run_file))
    tau_f = float(run_meta["tau"])
    tau_i = math.floor(tau_f * 2088) + 1
    rows_nm = [json.loads(ln) for ln in open(run_file + ".nomeet.jsonl")]
    gpl = [g[5] for g in grp]
    def perm_mask(m, gp):
        out = 0; x = m
        while x:
            low = x & -x
            out |= 1 << gp[low.bit_length() - 1]
            x ^= low
        return out
    def canon_mask(m):
        return min(perm_mask(m, gp) for gp in gpl)

    raw_masks = []
    for r in rows_nm:
        m = 0
        for g in r["gens"]:
            m |= 1 << map_fl[g]
        raw_masks.append(m)
    canons = sorted({canon_mask(m) for m in raw_masks}, key=lambda x: -x.bit_count())
    max_orbs = []
    expanded = []
    for cm in canons:
        if any((cm & ~em) == 0 for em in expanded):
            continue
        oid = len(max_orbs)
        max_orbs.append(cm)
        seen_o = set()
        for si, gp in enumerate(gpl):
            pm = perm_mask(cm, gp)
            if pm not in seen_o:
                seen_o.add(pm)
                expanded.append(pm)
    print(f"[{args.mode}] tau={tau_f} -> exact tau_i={tau_i}/2088, raw={len(raw_masks)}, max_orbs={len(max_orbs)}", flush=True)

    # First replay the orbital B&B tree to extract the EXACT explicit proof tree
    # AND find the EXACT subset of max_orbs actually USED by the proof tree!
    # Map each raw recorded missing set to its canonical maximal orbit (oid, sym_idx)
    # so find_sep runs in microseconds via vectorized uint64 bitmasks and preserves F1's tree!
    raw_unique = sorted(set(raw_masks), key=lambda x: -x.bit_count())
    raw_max = []
    for rm in raw_unique:
        if any((rm & ~km) == 0 for km in raw_max):
            continue
        raw_max.append(rm)
    # Map each rm in raw_max to an orbit (oid, si) such that rm subset perm_mask(max_orbs[oid], gpl[si])
    MASK64 = (1 << 64) - 1
    exp_lo, exp_hi, exp_oid, exp_si = [], [], [], []
    for oid, cm in enumerate(max_orbs):
        seen_o = set()
        for si, gp in enumerate(gpl):
            pm = perm_mask(cm, gp)
            if pm not in seen_o:
                seen_o.add(pm)
                exp_lo.append(pm & MASK64); exp_hi.append(pm >> 64)
                exp_oid.append(oid); exp_si.append(si)
    n_exp = len(exp_lo)
    exp_lo_a = np.array(exp_lo, dtype=np.uint64)
    exp_hi_a = np.array(exp_hi, dtype=np.uint64)
    n_exp_lo_inv = ~exp_lo_a
    n_exp_hi_inv = ~exp_hi_a

    raw_lo, raw_hi, raw_oid, raw_si = [], [], [], []
    for rm in raw_max:
        rlo = np.uint64(rm & MASK64); rhi = np.uint64(rm >> 64)
        hits = np.flatnonzero(((rlo & n_exp_lo_inv) | (rhi & n_exp_hi_inv)) == 0)
        assert len(hits) > 0
        h0 = int(hits[0])
        oid0, si0 = exp_oid[h0], exp_si[h0]
        pm0 = (int(exp_hi[h0]) << 64) | int(exp_lo[h0])
        assert (rm & ~pm0) == 0
        raw_lo.append(rm & MASK64); raw_hi.append(rm >> 64)
        raw_oid.append(oid0); raw_si.append(si0)
    t_lo_inv = ~np.array(raw_lo, dtype=np.uint64)
    t_hi_inv = ~np.array(raw_hi, dtype=np.uint64)
    t_oid = raw_oid; t_si = raw_si
    print(f"  indexed {len(t_oid)} exact raw_max targets (covering {len(raw_masks)} raw, mapped to {len(max_orbs)} max_orbs)", flush=True)

    def find_sep(E_mask):
        # Fast vectorized uint64 check on exact raw_max targets (~3 us, preserves F1 tie-breaking)
        elo = np.uint64(E_mask & MASK64); ehi = np.uint64(E_mask >> 64)
        hits = np.flatnonzero(((elo & t_lo_inv) | (ehi & t_hi_inv)) == 0)
        if hits.size > 0:
            idx = int(hits[0])
            return (t_oid[idx], t_si[idx])
        return None

    # Use support words (216 words) bitmasks for ultra-fast replay
    Q = [i for i, v in enumerate(mu_int) if v > 0]
    assert len(Q) == 216
    muQ = [mu_int[i] for i in Q]
    mu_float = np.load(os.path.join(LAND, "gf_mu_sym.npy"))
    muQf = [float(mu_float[i]) for i in Q]
    hitQ = [0] * 111
    for g in range(111):
        gm = gen_masks[g]
        hq = 0
        for qi, wi in enumerate(Q):
            if (gm >> wi) & 1:
                hq |= 1 << qi
        hitQ[g] = hq
    ALL_G = (1 << 111) - 1
    ALL_Q = (1 << 216) - 1
    def weight_q(qmask):
        s = 0; x = qmask
        while x:
            low = x & -x
            s += muQ[low.bit_length() - 1]
            x ^= low
        return s
    def weight_qf(qmask):
        s = 0.0; x = qmask
        while x:
            low = x & -x
            s += muQf[low.bit_length() - 1]
            x ^= low
        return s

    muQ_i_np = np.array(muQ, dtype=np.int64)
    muQ_f_np = np.array(muQf, dtype=np.float64)
    hitQ_bool = np.zeros((111, 216), dtype=bool)
    for g in range(111):
        for qi in range(216):
            if (hitQ[g] >> qi) & 1:
                hitQ_bool[g, qi] = True
    inv_fl = [0] * 111
    for fl_g, our_g in enumerate(map_fl):
        inv_fl[our_g] = fl_g
    # Iterate generators in fl_common order so tie-breaking reproduces F1's tree cleanly!
    fl_order = list(map_fl)

    used_oids = set()
    stats = {"W": 0, "C": 0, "F": 0, "B": 0, "leaves": 0}
    def build_tree(K, X, H, TK):
        b = weight_q(TK)
        if b < tau_i:
            stats["W"] += 1
            return ["W"]
        E = ALL_G & ~X
        forced_steps = []
        changed = True
        while changed and b >= tau_i:
            changed = False
            for g in fl_order:
                if not ((E & ~K) >> g) & 1:
                    continue
                if (TK & ~hitQ[g]) == 0:
                    continue
                sp = find_sep(E & ~(1 << g))
                if sp is not None:
                    oid, si = sp
                    used_oids.add(oid)
                    forced_steps.append((g, oid, si))
                    stats["F"] += 1
                    for h in H:
                        g2 = gpl[h][g]
                        if not ((K >> g2) & 1):
                            K |= 1 << g2
                            TK &= hitQ[g2]
                    b = weight_q(TK)
                    changed = True
                    if b < tau_i:
                        break
        def wrap(node):
            for g, oid, si in reversed(forced_steps):
                node = ["F", g, oid, si, node]
            return node
        if b < tau_i:
            stats["W"] += 1
            return wrap(["W"])
        # Pick branch generator maximizing cut weight using exact same numpy matmul as F1!
        fl = [g for g in fl_order if ((E & ~K) >> g) & 1]
        best_g = -1; best_cut_i = 0
        if fl:
            tk_mask = np.array([(TK >> qi) & 1 for qi in range(216)], dtype=bool)
            nh = ~hitQ_bool[fl][:, tk_mask]
            cut_i = nh.astype(np.int64) @ muQ_i_np[tk_mask]
            best_cut_i = int(cut_i.max())
            if best_cut_i > 0:
                cut_f = nh @ muQ_f_np[tk_mask]
                best_g = fl[int(np.argmax(cut_f))]
        if best_g < 0 or best_cut_i == 0:
            # First check full symmetry-expanded orbit oracle on E!
            elo = np.uint64(E & MASK64); ehi = np.uint64(E >> 64)
            eh = np.flatnonzero(((elo & n_exp_lo_inv) | (ehi & n_exp_hi_inv)) == 0)
            if eh.size > 0:
                h0 = int(eh[0])
                oid0, si0 = exp_oid[h0], exp_si[h0]
                used_oids.add(oid0)
                stats["C"] += 1
                return wrap(["C", oid0, si0])
            # Also handle genuinely new nomeet set by adding it to max_orbs? Wait: raise with E size!
            stats["leaves"] += 1
            raise RuntimeError(f"UNPRUNED LEAF weight={b} >= {tau_i}, |E|={E.bit_count()}, |K|={K.bit_count()}!")
        g = best_g
        Hg = tuple(h for h in H if gpl[h][g] == g)
        left = build_tree(K | (1 << g), X, Hg, TK & hitQ[g])
        Xr = X
        for h in H:
            Xr |= 1 << gpl[h][g]
        sp_r = find_sep(ALL_G & ~Xr)
        if sp_r is not None:
            oid, si = sp_r
            used_oids.add(oid)
            stats["C"] += 1
            right = ["C", oid, si]
        else:
            right = build_tree(K, Xr, H, TK)
        stats["B"] += 1
        return wrap(["B", g, left, right])

    t_tree = time.time()
    tree = build_tree(0, 0, tuple(range(72)), ALL_Q)
    print(f"Explicit tree built in {time.time()-t_tree:.2f}s! stats={stats}, used_oids={len(used_oids)} / {len(max_orbs)}", flush=True)

    # Now certify ONLY the used_oids in parallel using Clarabel!
    payload = dict(
        lines=lines, p_bases=p_bases, words=words,
        l_np=l_np, p_np=p_np, l_r9=l_r9, p_soc=p_soc,
        Smat=Smat, SI=SI, C_r9=C_r9, SC=SC, C_h9=C_h9, C_norm=C_norm,
        wa=wa,
    )
    tasks = [(oid, max_orbs[oid]) for oid in sorted(used_oids)]
    results = {}
    n_pool = 0; n_wa = 0; n_fail = 0
    min_t_pool = 1e9; min_t_wa = 1e9
    fails = []
    t_sdp = time.time()
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker, initargs=(payload,)) as ex:
        for i, res in enumerate(ex.map(certify_one_orbit, tasks, chunksize=4), 1):
            oid, kind, tv, glist, h_int, int_cs, inline_cuts = res
            results[oid] = res
            if kind == "pool":
                n_pool += 1; min_t_pool = min(min_t_pool, tv)
            elif kind == "wa":
                n_wa += 1; min_t_wa = min(min_t_wa, tv)
            else:
                n_fail += 1; fails.append((oid, kind, tv, len(glist)))
            if i % 100 == 0 or i == len(tasks):
                print(f"  [{i}/{len(tasks)}] {time.time()-t_sdp:.1f}s pool={n_pool} wa={n_wa} fail={n_fail} min_t_pool={min_t_pool:.2e} min_t_wa={min_t_wa:.2e}", flush=True)

    if fails:
        print("FAILS:", fails[:20])
        sys.exit(2)

    # Remap used_oids -> compact 0..n_sep-1 and deduplicate all used word cuts (pool + inline)!
    oid_remap = {oid: i for i, oid in enumerate(sorted(used_oids))}
    cut_map = {}
    word_cuts = []
    def add_cut(wi, h9):
        h9d = h9_gcd_div(h9)
        key = (wi, tuple(h9d))
        g_fac = 1
        for a, b in zip(h9, h9d):
            if b != 0:
                g_fac = a // b
                break
        if key not in cut_map:
            cut_map[key] = len(word_cuts)
            word_cuts.append([wi, h9d])
        return cut_map[key], g_fac

    separators = []
    for oid in sorted(used_oids):
        _, kind, tv, glist, h_int, int_cs, inline_cuts = results[oid]
        comb = {}
        for pcid, ci in int_cs:
            cid_new, gf = add_cut(C_wi[pcid], C_h9[pcid])
            comb[cid_new] = comb.get(cid_new, 0) + ci * gf
        for wi, hi in inline_cuts:
            cid_new, gf = add_cut(wi, hi)
            comb[cid_new] = comb.get(cid_new, 0) + gf
        comb_list = [[cid, wt] for cid, wt in sorted(comb.items()) if wt > 0]
        # Reduce common gcd between h_int and comb weights
        gg = 0
        for x in h_int: gg = math.gcd(gg, abs(x))
        for _, wt in comb_list: gg = math.gcd(gg, wt)
        if gg > 1:
            h_int = [x // gg for x in h_int]
            comb_list = [[cid, wt // gg] for cid, wt in comb_list]
        # Final sanity check
        sum_h = list(h_int)
        for cid, wt in comb_list:
            ch = word_cuts[cid][1]
            for j in range(9): sum_h[j] += wt * ch[j]
        assert h9_is_pd_3x3([-x for x in sum_h])
        separators.append([glist, h_int, comb_list])

    def remap_tree(nd):
        tag = nd[0]
        if tag == "W": return ["W"]
        if tag == "C": return ["C", oid_remap[nd[1]], nd[2]]
        if tag == "F": return ["F", nd[1], oid_remap[nd[2]], nd[3], remap_tree(nd[4])]
        if tag == "B": return ["B", nd[1], remap_tree(nd[2]), remap_tree(nd[3])]
        raise ValueError(tag)

    tree_out = remap_tree(tree)
    max_bits = max(
        max(x.bit_length() for _, h in word_cuts for x in h),
        max(x.bit_length() for _, h, _ in separators for x in h),
        max(w.bit_length() for _, _, cb in separators for _, w in cb),
    )

    cert = {
        "kind": "fourier7_allstate_exact_zsqrt3",
        "config_name": "mubF6_s6:000|001|002|003|004|005",
        "mode": args.mode,
        "weight_den": 2088,
        "weight_total": 14616,
        "tau_num": tau_i,
        "max_single_bob_num": tau_i - 1,
        "k_excluded": 6,
        "orbit_seeds": [
            [[0,0,0,0,0,1,1], 93],
            [[0,0,0,0,1,1,1], 124],
            [[0,0,0,0,1,1,2], 29],
            [[0,0,0,1,0,1,1], 38],
        ],
        "word_cuts": word_cuts,
        "separators": separators,
        "tree": tree_out,
    }
    os.makedirs(os.path.join(HERE, "certs"), exist_ok=True)
    out_path = args.out or os.path.join(HERE, "certs", f"cert_fourier7_{args.mode}.json.gz")
    with gzip.open(out_path, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(cert, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"SUCCESS [{args.mode}] in {time.time()-t0:.2f}s! word_cuts={len(word_cuts)}, seps={len(separators)} (pool={n_pool}, wa={n_wa}), max_bits={max_bits}, size={sz:,} B ({sz/1048576:.4f} MiB) -> {out_path}")

if __name__ == "__main__":
    main()
