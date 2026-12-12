#!/usr/bin/env python3
"""Build an exact, self-contained branch-and-bound certificate proving global rigidity
on the COMPLETE 4-parameter Haagerup complex Hadamard torus:
  A(u) = (I, F_0, diag(1, e^{ia_1}, e^{ib_1}) F_0, diag(1, e^{ia_2}, e^{ib_2}) F_0)
  with u = (x_1, y_1, x_2, y_2) in [0, 1]^4,
       a_k = 2*pi * (x_k / 3),   b_k = 2*pi * (y_k - x_k / 3).

By the elementary 5-line 3x3 Haagerup theorem, EVERY quadruple of orthonormal qutrit bases
(B_0, B_1, B_2, B_3) in which B_1, B_2, B_3 are each mutually unbiased with B_0 is
unitarily & relabeling equivalent to some A(u) with u in [0, 1]^4.

Every leaf of the binary partition tree of [0, 1]^4 is one of:
  ["S", gid]                 : exact GL(4, Z) symmetry prune (Phi(g(u)) < Phi(u) on entire box)
  ["H", hid]                 : entire box inside Theorem B ball ||theta||_2 <= 7/100 rad
                               around Hesse point hid in {0: (0,1/3,0,2/3), 1: (0,2/3,0,1/3)} (mod Z^4)
  ["D", [[wi, h0..h8], ...]] : exact integer Hermitian duals H_w (in Z[i]) for active words wi in 0..80
                               such that on planes x=0,1: P_x H_w P_x >= 0;
                               on planes x=2,3: P_{f_{w[x]}^perp} (H'_w - t_x I) >= 0
                               where t_x is the exact Gershgorin bound for box half-widths + trig slack;
                               and M = -sum H_w is strictly PD (Sylvester).

Also verifies dual reuse from parent / neighbor? Fast enough directly on 6 cores!
Outputs: round4/rigidity4/cert_hadamard4.json.gz (compact gzipped JSON, readable by stdlib gzip+json!).
"""
import gzip, itertools, json, math, multiprocessing as mp, os, sys, time
from collections import deque
import numpy as np
import scipy.sparse as sp
import clarabel

OMEGA = np.exp(2j * np.pi / 3)
ROOTS = [1.0 + 0j, OMEGA, OMEGA**2]
F0 = np.array([[ROOTS[(i * j) % 3] for j in range(3)] for i in range(3)], dtype=complex) / np.sqrt(3)
TWO_PI = 2.0 * math.pi
R_BALL = 0.0699  # strictly inside exact certified Theorem B ball 7/100 = 0.0700 rad!
TRIG_SLACK = 1e-9  # generous slack above 1e-13 Taylor truncation error in exact verifier

# Exact GL(4, Z) symmetry group of order 72 on u = (x1, y1, x2, y2) mod 1
def build_G():
    gens = [
        np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]], dtype=int),
        np.array([[-1,0,0,0],[0,-1,0,0],[-1,0,1,0],[0,-1,0,1]], dtype=int),
        -np.eye(4, dtype=int),
        np.array([[-1,3,0,0],[0,1,0,0],[0,0,-1,3],[0,0,0,1]], dtype=int),
        np.array([[1,-3,0,0],[1,-2,0,0],[0,0,1,-3],[0,0,1,-2]], dtype=int),
    ]
    I4 = np.eye(4, dtype=int)
    seen = {tuple(int(x) for x in I4.ravel()): I4}
    q = deque([I4])
    while q:
        M = q.popleft()
        for g in gens:
            N = g @ M
            k = tuple(int(x) for x in N.ravel())
            if k not in seen:
                seen[k] = N; q.append(N)
    # Canonical sorted order
    return [seen[k] for k in sorted(seen.keys())]

G_LIST = build_G()
assert len(G_LIST) == 72
G_NONID = [(i, g) for i, g in enumerate(G_LIST) if not np.array_equal(g, np.eye(4, dtype=int))]

# Exact rational shifts (num, den) for triangle-wave potential Phi(u) = sum w * tri(u_j - p/q)
# Chosen so NO kink hits Hesse (0, 1/3, 0, 2/3) or (0, 2/3, 0, 1/3)
PHI_SPEC = [
    (100, 1,  7, 100),
    (73,  3, 23, 100),
    (19,  0, 13, 100),
    (11,  2, 19, 100),
]

def tri_interval_f(lo, hi):
    """Conservative interval [min, max] + optional affine (slope, const) strictly away from kinks."""
    eps = 1e-11
    m_lo = math.floor(2.0 * lo)
    m_hi = math.floor(2.0 * hi)
    if m_lo == m_hi and (2.0 * lo) > m_lo + eps and (2.0 * hi) < m_lo + 1.0 - eps:
        if m_lo % 2 == 0:
            k = m_lo // 2
            return lo - k, hi - k, (1.0, -float(k))
        else:
            k = (m_lo - 1) // 2
            return (k + 1) - hi, (k + 1) - lo, (-1.0, float(k + 1))
    if hi - lo >= 0.5:
        return 0.0, 0.5, None
    v0 = min(lo % 1.0, 1.0 - (lo % 1.0))
    v1 = min(hi % 1.0, 1.0 - (hi % 1.0))
    vals = [v0, v1]
    for m in range(m_lo + 1, m_hi + 1):
        vals.append(0.0 if m % 2 == 0 else 0.5)
    return min(vals), max(vals), None

def can_sym_prune(lo, hi):
    """Return gid if Phi(g(u)) < Phi(u) strictly on [lo, hi] with safe margin for exact Fraction replay."""
    base = [tri_interval_f(lo[j] - p/q, hi[j] - p/q) for _, j, p, q in PHI_SPEC]
    for gid, g in G_NONID:
        glo = np.zeros(4); ghi = np.zeros(4)
        for r in range(4):
            a = b = 0.0
            for c in range(4):
                v = int(g[r, c])
                if v > 0: a += v * lo[c]; b += v * hi[c]
                elif v < 0: a += v * hi[c]; b += v * lo[c]
            glo[r] = a; ghi[r] = b
        aff = np.zeros(4); cst = 0.0
        for ti, (w, j, p, q) in enumerate(PHI_SPEC):
            s = p / q
            b_mn, b_mx, b_aff = base[ti]
            g_mn, g_mx, g_aff = tri_interval_f(glo[j] - s, ghi[j] - s)
            if b_aff is not None and g_aff is not None:
                aff += w * g_aff[0] * g[j]; aff[j] -= w * b_aff[0]
                cst += w * ((g_aff[1] - g_aff[0] * s) - (b_aff[1] - b_aff[0] * s))
            elif g_aff is not None:
                aff += w * g_aff[0] * g[j]; cst += w * ((g_aff[1] - g_aff[0] * s) - b_mn)
            elif b_aff is not None:
                aff[j] -= w * b_aff[0]; cst += w * (g_mx - (b_aff[1] - b_aff[0] * s))
            else:
                cst += w * (g_mx - b_mn)
        mx = cst + sum(aff[c] * (hi[c] if aff[c] > 0 else lo[c]) for c in range(4))
        if mx < -1e-9:
            return gid
    return None

HESSE_PTS = [np.array([0.0, 1.0/3.0, 0.0, 2.0/3.0]), np.array([0.0, 2.0/3.0, 0.0, 1.0/3.0])]

def find_hesse_prune(lo, hi):
    mid = 0.5 * (lo + hi)
    for hid, hp in enumerate(HESSE_PTS):
        k = np.round(mid - hp)
        d_lo = lo - (hp + k); d_hi = hi - (hp + k)
        mx1 = max(((d_hi[0] if s0 else d_lo[0])/3.0)**2 +
                  ((d_hi[1] if s1 else d_lo[1]) - (d_hi[0] if s0 else d_lo[0])/3.0)**2
                  for s0 in (0, 1) for s1 in (0, 1))
        mx2 = max(((d_hi[2] if s2 else d_lo[2])/3.0)**2 +
                  ((d_hi[3] if s3 else d_lo[3]) - (d_hi[2] if s2 else d_lo[2])/3.0)**2
                  for s2 in (0, 1) for s3 in (0, 1))
        if TWO_PI * math.sqrt(mx1 + mx2) <= R_BALL:
            return (hid, [int(x) for x in k])
    return None

# --- SOCP data ---
def hmat(v):
    H = np.zeros((3,3), complex)
    H[0,0], H[1,1], H[2,2] = v[0], v[1], v[2]
    H[0,1] = v[3]+1j*v[4]; H[1,0] = v[3]-1j*v[4]
    H[0,2] = v[5]+1j*v[6]; H[2,0] = v[5]-1j*v[6]
    H[1,2] = v[7]+1j*v[8]; H[2,1] = v[7]-1j*v[8]
    return H

def plane_basis(v):
    piv = int(np.argmax(np.abs(v)))
    cols = []
    for i in range(3):
        if i == piv: continue
        w = np.zeros(3, complex); w[i] = np.conj(v[piv]); w[piv] = -np.conj(v[i]); cols.append(w)
    u0 = cols[0]/np.linalg.norm(cols[0])
    u1 = cols[1] - np.vdot(u0, cols[1])*u0; u1 /= np.linalg.norm(u1)
    return np.column_stack([u0, u1])

def lin_op(v):
    U = plane_basis(v)
    L = np.zeros((4, 9))
    for k in range(9):
        e = np.zeros(9); e[k] = 1.; Hk = hmat(e)
        p = (U[:,0].conj()@Hk@U[:,0]).real; q = (U[:,1].conj()@Hk@U[:,1]).real; z = U[:,0].conj()@Hk@U[:,1]
        L[:, k] = [p+q, p-q, 2*z.real, 2*z.imag]
    return L

WORDS = list(itertools.product(range(3), repeat=4))
PB_FIXED = [[plane_basis(np.eye(3, dtype=complex)[:, a]) for a in range(3)],
            [plane_basis(F0[:, a]) for a in range(3)]]
L_FIXED = [[lin_op(np.eye(3, dtype=complex)[:, a]) for a in range(3)],
           [lin_op(F0[:, a]) for a in range(3)]]

SV = np.column_stack([
    [np.block([[hmat(np.eye(9)[k]).real, -hmat(np.eye(9)[k]).imag],
               [hmat(np.eye(9)[k]).imag, hmat(np.eye(9)[k]).real]])[i,j]*(1. if i==j else math.sqrt(2.))
     for j in range(6) for i in range(j+1)]
    for k in range(9)
])
SV_II, SV_JJ = np.nonzero(SV)
SV_VV = SV[SV_II, SV_JJ]
ID_SV = SV @ np.array([1.,1.,1.,0.,0.,0.,0.,0.,0.])

def phase_params(lo, hi):
    mid = 0.5 * (lo + hi); hw = 0.5 * (hi - lo)
    a1 = TWO_PI * (mid[0] / 3.0); b1 = TWO_PI * (mid[1] - mid[0] / 3.0)
    a2 = TWO_PI * (mid[2] / 3.0); b2 = TWO_PI * (mid[3] - mid[2] / 3.0)
    # Exact conservative half-widths + TRIG_SLACK
    def ph_hw(hx, hy):
        ha = TWO_PI * (hx / 3.0) + TRIG_SLACK
        hb = TWO_PI * (hy + hx / 3.0) + TRIG_SLACK
        hba = TWO_PI * (hy + 2.0 * hx / 3.0) + TRIG_SLACK
        return (ha, hb, hba)
    return (a1, b1), ph_hw(hw[0], hw[1]), (a2, b2), ph_hw(hw[2], hw[3])

def verify_int_cert_fast(lo, hi, items):
    """Double-check rounded integer Hermitian duals satisfy strict Gershgorin 2-plane PSD and -sum H > 0."""
    (a1, b1), h2, (a2, b2), h3 = phase_params(lo, hi)
    e2 = (np.exp(1j * a1), np.exp(1j * b1), np.exp(1j * (b1 - a1)))
    e3 = (np.exp(1j * a2), np.exp(1j * b2), np.exp(1j * (b2 - a2)))
    tot = np.zeros((3, 3), complex)
    for rec in items:
        wi = rec[0]; hv = rec[1:]
        H = hmat(hv)
        w = WORDS[wi]
        m0 = math.hypot(hv[3], hv[4])
        m1 = math.hypot(hv[5], hv[6])
        m2 = math.hypot(hv[7], hv[8])
        t2 = max(m0*h2[0] + m1*h2[1], m0*h2[0] + m2*h2[2], m1*h2[1] + m2*h2[2])
        t3 = max(m0*h3[0] + m1*h3[1], m0*h3[0] + m2*h3[2], m1*h3[1] + m2*h3[2])
        # Plane 0 and 1
        for x in (0, 1):
            U = PB_FIXED[x][w[x]]
            C = U.conj().T @ H @ U
            if np.min(np.linalg.eigvalsh(C)) < 1e-6:
                return False
        # Plane 2 and 3 (pulled back to fixed F0!)
        for x, ep, tx in ((2, e2, t2), (3, e3, t3)):
            Hp = H.copy()
            Hp[0,1] = H[0,1] * ep[0]; Hp[1,0] = Hp[0,1].conj()
            Hp[0,2] = H[0,2] * ep[1]; Hp[2,0] = Hp[0,2].conj()
            Hp[1,2] = H[1,2] * ep[2]; Hp[2,1] = Hp[1,2].conj()
            U = PB_FIXED[1][w[x]]
            C = U.conj().T @ Hp @ U
            if np.min(np.linalg.eigvalsh(C)) < tx + 1e-5:
                return False
        tot += H
    if np.min(np.linalg.eigvalsh(-tot)) < 0.5:
        return False
    return True

def try_dual_prune(lo, hi, hint_items=None):
    """Try reusing hint_items first, else solve 2-plane Gershgorin robust SOCP and round to small ints."""
    if hint_items is not None and verify_int_cert_fast(lo, hi, hint_items):
        return hint_items
    (a1, b1), h2, (a2, b2), h3 = phase_params(lo, hi)
    # Slightly inflate h2, h3 by 1.0005 so interior rounding succeeds cleanly!
    h2s = tuple(v * 1.0005 for v in h2)
    h3s = tuple(v * 1.0005 for v in h3)
    B2 = np.diag([1.0, np.exp(1j * a1), np.exp(1j * b1)]) @ F0
    B3 = np.diag([1.0, np.exp(1j * a2), np.exp(1j * b2)]) @ F0
    L2 = [lin_op(B2[:, a]) for a in range(3)]
    L3 = [lin_op(B3[:, a]) for a in range(3)]
    nw = 81; stride = 14; nvar = 1 + stride * nw
    ri, cj, vv, bl, cones = [], [], [], [], []
    r = 0
    for wi in range(nw):
        c0 = 1 + stride * wi
        ri.extend([r, r, r]); cj.extend([c0+9, c0+10, c0+11]); vv.extend([1., 1., 1.])
    bl.append(1.0); cones.append(clarabel.NonnegativeConeT(1)); r += 1
    for p in range(21):
        if abs(ID_SV[p]) > 1e-12: ri.append(r+p); cj.append(0); vv.append(ID_SV[p])
    for wi in range(nw):
        c0 = 1 + stride * wi
        ri.extend((r+SV_II).tolist()); cj.extend((c0+SV_JJ).tolist()); vv.extend(SV_VV.tolist())
    bl.extend([0.0]*21); cones.append(clarabel.PSDTriangleConeT(6)); r += 21
    for wi in range(nw):
        c0 = 1 + stride * wi
        m0, m1, m2, t2, t3 = c0+9, c0+10, c0+11, c0+12, c0+13
        for (ia, ha, ib, hb, tv) in (
            (m0, h2s[0], m1, h2s[1], t2), (m0, h2s[0], m2, h2s[2], t2), (m1, h2s[1], m2, h2s[2], t2),
            (m0, h3s[0], m1, h3s[1], t3), (m0, h3s[0], m2, h3s[2], t3), (m1, h3s[1], m2, h3s[2], t3),
        ):
            ri.extend([r, r, r]); cj.extend([ia, ib, tv]); vv.extend([ha, hb, -1.0]); r += 1
    bl.extend([0.0]*(6*nw)); cones.append(clarabel.NonnegativeConeT(6*nw))
    for wi in range(nw):
        c0 = 1 + stride * wi
        for k in range(3):
            ri.extend([r, r+1, r+2]); cj.extend([c0+9+k, c0+3+2*k, c0+4+2*k]); vv.extend([-1., -1., -1.])
            r += 3
    bl.extend([0.0]*(9*nw)); cones.extend([clarabel.SecondOrderConeT(3)]*(3*nw))
    for wi, w in enumerate(WORDS):
        c0 = 1 + stride * wi; t2, t3 = c0+12, c0+13
        for x, Lx in ((0, L_FIXED[0][w[0]]), (1, L_FIXED[1][w[1]]), (2, L2[w[2]]), (3, L3[w[3]])):
            li, lj = np.nonzero(Lx)
            ri.extend((r+li).tolist()); cj.extend((c0+lj).tolist()); vv.extend((-Lx[li,lj]).tolist())
            if x == 2: ri.append(r); cj.append(t2); vv.append(2.0)
            elif x == 3: ri.append(r); cj.append(t3); vv.append(2.0)
            r += 4
    bl.extend([0.0]*(16*nw)); cones.extend([clarabel.SecondOrderConeT(4)]*(4*nw))
    q = np.zeros(nvar); q[0] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-6; st.tol_gap_rel = 1e-6; st.tol_feas = 1e-6; st.max_iter = 80
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q,
                                 sp.csc_matrix((vv, (ri, cj)), shape=(r, nvar)),
                                 np.array(bl), cones, st).solve()
    if sol.x is None:
        return None
    lam = float(sol.x[0])
    if lam < 5e-4:
        return None
    # Extract active words
    xsol = np.array(sol.x)
    active = []
    for wi in range(nw):
        c0 = 1 + stride * wi
        hv = xsol[c0:c0+9]
        if np.linalg.norm(hv) > 1e-5 * max(1.0, lam):
            active.append((wi, hv))
    # Round to smallest integer scale that strictly passes Gershgorin 2-plane PSD and -sum H > 0.5 I!
    e2 = (np.exp(1j * a1), np.exp(1j * b1), np.exp(1j * (b1 - a1)))
    e3 = (np.exp(1j * a2), np.exp(1j * b2), np.exp(1j * (b2 - a2)))
    for scale in (200, 500, 1500, 5000, 20000, 100000):
        items = []
        tot = np.zeros((3,3), complex)
        for wi, hv in active:
            ir = [int(round(float(v) * scale)) for v in hv]
            if not any(ir): continue
            H = hmat(ir); w = WORDS[wi]
            m0 = math.hypot(ir[3], ir[4]); m1 = math.hypot(ir[5], ir[6]); m2 = math.hypot(ir[7], ir[8])
            t2 = max(m0*h2[0]+m1*h2[1], m0*h2[0]+m2*h2[2], m1*h2[1]+m2*h2[2])
            t3 = max(m0*h3[0]+m1*h3[1], m0*h3[0]+m2*h3[2], m1*h3[1]+m2*h3[2])
            deficit = 0.0
            for x in (0, 1):
                U = PB_FIXED[x][w[x]]
                me = float(np.min(np.linalg.eigvalsh(U.conj().T @ H @ U)))
                if me < 1e-4: deficit = max(deficit, -me + 1e-4)
            for x, ep, tx in ((2, e2, t2), (3, e3, t3)):
                Hp = H.copy()
                Hp[0,1] = H[0,1]*ep[0]; Hp[1,0] = Hp[0,1].conj()
                Hp[0,2] = H[0,2]*ep[1]; Hp[2,0] = Hp[0,2].conj()
                Hp[1,2] = H[1,2]*ep[2]; Hp[2,1] = Hp[1,2].conj()
                U = PB_FIXED[1][w[x]]
                me = float(np.min(np.linalg.eigvalsh(U.conj().T @ Hp @ U)))
                if me < tx + 1e-3: deficit = max(deficit, tx - me + 1e-3)
            shift = int(math.ceil(deficit)) if deficit > 0 else 0
            ir[0] += shift; ir[1] += shift; ir[2] += shift
            tot += hmat(ir)
            items.append([wi] + ir)
        if items and float(np.min(np.linalg.eigvalsh(-tot))) >= 1.0:
            if verify_int_cert_fast(lo, hi, items):
                return items
    return None

def pick_split_axis(lo, hi):
    """Split along largest effective radian span (y_k is 3x wider than x_k!)."""
    eff = [(hi[0] - lo[0]) / 3.0, hi[1] - lo[1], (hi[2] - lo[2]) / 3.0, hi[3] - lo[3]]
    return max(range(4), key=lambda i: eff[i])

def solve_subtree(args):
    """Solve one initial box [lo, hi] recursively, returning (tree, stats)."""
    lo_t, hi_t = args
    stats = {"S": 0, "H": 0, "D": 0, "B": 0, "max_depth": 0, "words": 0}
    def rec(lo, hi, depth):
        if depth > stats["max_depth"]:
            stats["max_depth"] = depth
        gid = can_sym_prune(lo, hi)
        if gid is not None:
            stats["S"] += 1
            return ["S", gid]
        hp = find_hesse_prune(lo, hi)
        if hp is not None:
            stats["H"] += 1
            return ["H", hp[0], hp[1]]
        # Only call SOCP once effective radian half-width <= 0.45 rad.
        # If the box midpoint is strictly symmetry-dominated (with decent gap), split
        # directly instead of wasting a heavy dual cert on the 71/72 redundant volume!
        w = hi - lo
        max_eff_hw = 0.5 * TWO_PI * max(w[0]/3.0, w[1], w[2]/3.0, w[3])
        if max_eff_hw <= 0.45:
            mid = 0.5 * (lo + hi)
            # Distance to nearest Hesse point (to avoid splitting along S-wall away from Hesse,
            # while still S-pruning 35/36 of the tight shell near Hesse!)
            dh = min(
                TWO_PI * math.sqrt(
                    (((mid[0]-hp[0]+0.5)%1-0.5)/3.0)**2 +
                    (((mid[1]-hp[1]+0.5)%1-0.5) - ((mid[0]-hp[0]+0.5)%1-0.5)/3.0)**2 +
                    (((mid[2]-hp[2]+0.5)%1-0.5)/3.0)**2 +
                    (((mid[3]-hp[3]+0.5)%1-0.5) - ((mid[2]-hp[2]+0.5)%1-0.5)/3.0)**2
                )
                for hp in HESSE_PTS
            )
            sym_thresh = 0.14 if dh > 0.35 else max(0.012, 0.18 * dh)
            sym_mid = can_sym_prune(mid - 1e-12, mid + 1e-12) if max_eff_hw > sym_thresh else None
            if sym_mid is None:
                items = try_dual_prune(lo, hi)
                if items is not None:
                    stats["D"] += 1
                    stats["words"] += len(items)
                    return ["D", items]
        ax = pick_split_axis(lo, hi)
        mid = 0.5 * (lo[ax] + hi[ax])
        lo2 = lo.copy(); hi1 = hi.copy()
        hi1[ax] = mid; lo2[ax] = mid
        stats["B"] += 1
        left = rec(lo, hi1, depth + 1)
        right = rec(lo2, hi, depth + 1)
        return ["B", ax, left, right]
    tree = rec(np.array(lo_t, float), np.array(hi_t, float), 0)
    return tree, stats

def main():
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    # Pre-split [0, 1]^4 down to a grid of work units (e.g., 2 x 4 x 2 x 4 = 64? Or dyadic tree depth 8 -> 256!)
    # Use recursive pre-splitting by pick_split_axis so the final tree is a SINGLE pure dyadic binary tree!
    leaves = []
    def presplit(lo, hi, depth, target_depth=7):
        gid = can_sym_prune(lo, hi)
        if gid is not None:
            return ("S", gid)
        if depth == target_depth:
            idx = len(leaves)
            leaves.append((tuple(lo), tuple(hi)))
            return ("L", idx)
        ax = pick_split_axis(lo, hi)
        mid = 0.5 * (lo[ax] + hi[ax])
        hi1 = list(hi); lo2 = list(lo)
        hi1[ax] = mid; lo2[ax] = mid
        return ("B", ax, presplit(lo, hi1, depth + 1, target_depth),
                         presplit(lo2, hi, depth + 1, target_depth))

    skel = presplit([0.0]*4, [1.0]*4, 0, target_depth=9)
    print(f"Pre-split depth 9: {len(leaves)} surviving leaf subtrees to solve on {procs} cores...", flush=True)
    results = [None] * len(leaves)
    tot_stats = {"S": 0, "H": 0, "D": 0, "B": 0, "max_depth": 0, "words": 0}
    done = 0
    with mp.Pool(procs) as pool:
        for idx, (sub_tree, st) in enumerate(pool.imap(solve_subtree, leaves, chunksize=1)):
            results[idx] = sub_tree
            for k in ("S", "H", "D", "B", "words"):
                tot_stats[k] += st[k]
            tot_stats["max_depth"] = max(tot_stats["max_depth"], st["max_depth"] + 9)
            done += 1
            if done % 10 == 0 or done == len(leaves):
                print(f"  [{time.time()-t0:6.1f}s] {done}/{len(leaves)} subtrees: "
                      f"S={tot_stats['S']} H={tot_stats['H']} D={tot_stats['D']} B={tot_stats['B']} "
                      f"max_d={tot_stats['max_depth']} avg_w={tot_stats['words']/max(1,tot_stats['D']):.1f}", flush=True)

    def stitch(node):
        if node[0] == "S":
            return ["S", node[1]]
        if node[0] == "L":
            return results[node[1]]
        return ["B", node[1], stitch(node[2]), stitch(node[3])]

    full_tree = stitch(skel)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_hadamard4.json.gz")
    payload = {
        "phi_spec": PHI_SPEC,
        "r_ball": "7/100",
        "trig_slack": "1/1000000000",
        "stats": tot_stats,
        "tree": full_tree,
    }
    with gzip.open(out_path, "wt", encoding="utf-8") as f:
        json.dump(payload, f, separators=(",", ":"))
    sz_mb = os.path.getsize(out_path) / (1024 * 1024)
    print(f"DONE in {time.time()-t0:.1f}s! Saved {out_path} ({sz_mb:.2f} MB). Stats: {tot_stats}", flush=True)

if __name__ == "__main__":
    main()
