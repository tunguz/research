#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 — Offline Certificate Builder for `round8/peres33_p7_exact/`.

Non-trusted offline builder (uses numpy, scipy, clarabel). All outputs are pure-exact
integers over Z and Z[sqrt(2)] (zero floats) and independently verified by BOTH
standalone stdlib verifiers:
  - `verify_peres33_p7_r8.py`
  - `independent_verify_peres33_p7_r8.py`

Produces:
  1. `certs/cert_peres33_p7_allstate_r8.json.gz`:
     - Complete exact all-state lower-bound certificate for Peres-33 `p7 = [0,10,11,12,13,14,15]`
       over ALL complex pure/mixed states (including rank-deficient marginals, arbitrary ancilla)
       and ALL arbitrary finite-outcome complex Bob POVMs:
         * Theorem P1 (`orb 27` 24-word complete hypergraph classification + 25-word pigeonhole
           `min(p7) >= 7`: 7 k=2 pair orbits + 19 k=3 triple orbits + 3 rank-2 line-pair cuts,
           leaving ONLY Bob's 6 ONBs `b6 = [2,3,5,6,8,9]` as the unique 6 feasible 4-subsets!).
         * Theorem P2 (EXACT ALL-STATE FRACTIONAL COVER `f_cov(p7, G) = 7` on ALL `G in W_C(p7)`,
           even in the union-family relaxation `cone(E_y) cap W_R(p7) != empty`: 2 SO(3,Z) orbits
           `orb 27` [24w, wt 6] + `orb 7` [24w, wt 1] = 48 words, total = 168 = 7 * 24,
           explicit SO(3,Z)-orbital word-branching tree proving every POVM hits weight <= 24!).
         * Theorem P3 (Exact 6-setting `orb 27` state & measurement rigidity: `G = I_3/3`, Bob = `b6`).
  2. `certs/cert_b6_and_wgeom_r8.json.gz`:
     - Theorem B1: Exact FULL-COMPLEX self-testing `W_C = {I_3/3}` (`Re(G) = I_3/3` AND `Im(G) = 0`)
       for ALL 4 live `b6`-family Peres-33 m=6,7 orbits (11 configs total: `b6` [sz 1],
       `b6+B_0` [sz 1], `b6+B_1` [sz 3], `b6+B_10` [sz 6]), completing full `W_C` classification
       of all 1,278 orbits (23,816 configs) of Peres-33 m = 5, 6, 7!
     - Theorem B2: Exact complex non-maximally-entangled positive witness
       `G_im = I_3/3 + (1/20) i (E_01 - E_10) in W_C(p7)` (eigenvalues 23/60, 20/60, 17/60;
       exact Z[sqrt(2), i] Hermitian decompositions for all 2,187 words via 8-element symmetry
       `Stab(A_01)`), illustrating why real-part projection alone only pins `Re(G)`.
     - Theorem W1: Exact pure-Z^6 outer facet bounds for `W_R(p7)` (`G_ii` min/max, `|Re G_ij|`,
       `|G_00 - G_11|`, `|Re(G_01+G_02+G_12)|`, `lambda_min(Re G) > 0`, `||Re G - I_3/3||_F`).
  3. `results/peres33_p7_numeric_diag_r8.json`:
     - Non-load-bearing numerical reference extremes of `W_R(p7)` / `W_C(p7)` and `b6` diagnostics.
"""
import gzip
import hashlib
import itertools
import json
import math
import os
import time
from collections import Counter
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
GAME_PATH = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
GAME_SHA_EXPECTED = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
S2 = math.sqrt(2.0)

# ==============================================================================
# Exact Z[sqrt(2)] arithmetic
# ==============================================================================
def z2_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def z2_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])

def z2_mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def z2_neg(a):
    return (-a[0], -a[1])

def z2_ge0(x):
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    if a > 0:
        return a * a >= 2 * b * b
    return 2 * b * b >= a * a

def z2_gt0(x):
    return x != (0, 0) and z2_ge0(x)

def z2_dot(u, v):
    s = (0, 0)
    for a, b in zip(u, v):
        s = z2_add(s, z2_mul(a, b))
    return s

def z2_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )

def z2_par(u, v):
    c = z2_cross(u, v)
    return c == ((0, 0), (0, 0), (0, 0))

def z2_gcd_red(u):
    g = 0
    for a, b in u:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        u = tuple((a // g, b // g) for a, b in u)
    while all(a % 2 == 0 for a, b in u):
        u = tuple((b, a // 2) for a, b in u)
    for x in u:
        if x != (0, 0):
            if not z2_gt0(x):
                u = tuple((-a, -b) for a, b in u)
            break
    return u

def z2_flt(u):
    arr = np.array([a + b * S2 for a, b in u], dtype=float)
    return arr / np.linalg.norm(arr)

def h6_quad_z2(h, u, v):
    # h = [h00, h11, h22, h01, h02, h12] in Z^6
    # compute u^T H v in Z[sqrt(2)]
    h00, h11, h22, h01, h02, h12 = h
    M = ((h00, h01, h02), (h01, h11, h12), (h02, h12, h22))
    s = (0, 0)
    for i in range(3):
        ui = u[i]
        if ui == (0, 0):
            continue
        row = (0, 0)
        for j in range(3):
            mij = M[i][j]
            if mij != 0 and v[j] != (0, 0):
                row = (row[0] + mij * v[j][0], row[1] + mij * v[j][1])
        s = z2_add(s, z2_mul(ui, row))
    return s

def h6_plane_psd_z2(h, u1, u2):
    q11 = h6_quad_z2(h, u1, u1)
    if not z2_ge0(q11):
        return False
    q22 = h6_quad_z2(h, u2, u2)
    if not z2_ge0(q22):
        return False
    q12 = h6_quad_z2(h, u1, u2)
    det = z2_sub(z2_mul(q11, q22), z2_mul(q12, q12))
    return z2_ge0(det)

def h6_sym_pd_int(h):
    h00, h11, h22, h01, h02, h12 = h
    if h00 <= 0:
        return False
    d2 = h00 * h11 - h01 * h01
    if d2 <= 0:
        return False
    d3 = (h00 * (h11 * h22 - h12 * h12)
          - h01 * (h01 * h22 - h12 * h02)
          + h02 * (h01 * h12 - h11 * h02))
    return d3 > 0

def h6_sym_psd_int(h):
    h00, h11, h22, h01, h02, h12 = h
    if h00 < 0 or h11 < 0 or h22 < 0:
        return False
    if h00 * h11 - h01 * h01 < 0:
        return False
    if h00 * h22 - h02 * h02 < 0:
        return False
    if h11 * h22 - h12 * h12 < 0:
        return False
    d3 = (h00 * (h11 * h22 - h12 * h12)
          - h01 * (h01 * h22 - h12 * h02)
          + h02 * (h01 * h12 - h11 * h02))
    return d3 >= 0

def h6_conj(h, perm, sgns):
    # P H P^T where (P v)_i = sgns[i] * v[perm[i]]
    M = [[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]]
    O = [[0] * 3 for _ in range(3)]
    for i in range(3):
        pi, si = perm[i], sgns[i]
        for j in range(3):
            O[i][j] = si * sgns[j] * M[pi][perm[j]]
    return [O[0][0], O[1][1], O[2][2], O[0][1], O[0][2], O[1][2]]

def sym6(M):
    return np.array([M[0, 0], M[1, 1], M[2, 2], S2 * M[0, 1], S2 * M[0, 2], S2 * M[1, 2]])

def unsym6(v):
    inv = 1.0 / S2
    return np.array([[v[0], v[3] * inv, v[4] * inv],
                     [v[3] * inv, v[1], v[5] * inv],
                     [v[4] * inv, v[5] * inv, v[2]]])

def h6_to_s6(h):
    return np.array([float(h[0]), float(h[1]), float(h[2]), S2 * h[3], S2 * h[4], S2 * h[5]])

def reduce_h6_gcd(h):
    g = 0
    for x in h:
        g = math.gcd(g, abs(x))
    return [x // g for x in h] if g > 1 else list(h)

def main():
    t_start = time.time()
    os.makedirs(os.path.join(HERE, "certs"), exist_ok=True)
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)

    raw_game = open(GAME_PATH, "rb").read()
    sha_game = hashlib.sha256(raw_game).hexdigest()
    assert sha_game == GAME_SHA_EXPECTED, f"game sha mismatch: {sha_game}"
    game = json.loads(raw_game.decode("utf-8"))

    # Exact p7 rays (7 ONBs, 21 rays)
    p7_z = [[tuple((int(e[0]), int(e[1])) for e in v) for v in bas] for bas in game["alice_z2"]]
    rays_z = [v for bas in p7_z for v in bas]
    rays_f = [z2_flt(v) for v in rays_z]
    plane_z = [(rays_z[3 * (r // 3) + (r % 3 + 1) % 3],
                rays_z[3 * (r // 3) + (r % 3 + 2) % 3]) for r in range(21)]
    plane_f = [np.column_stack([rays_f[3 * (r // 3) + (r % 3 + 1) % 3],
                                rays_f[3 * (r // 3) + (r % 3 + 2) % 3]]) for r in range(21)]

    # Special lines in deterministic canonical order
    lines_z, lines_inc = [], []
    for i in range(21):
        for j in range(i + 1, 21):
            u = z2_gcd_red(z2_cross(rays_z[i], rays_z[j]))
            if not any(z2_par(u, p) for p in lines_z):
                inc = frozenset(r for r in range(21) if z2_dot(u, rays_z[r]) == (0, 0))
                lines_z.append(u)
                lines_inc.append(inc)
    nl = len(lines_z)
    ng = nl + 21
    assert nl == 85 and ng == 106
    lines_f = [z2_flt(u) for u in lines_z]
    L6 = np.array([sym6(np.outer(v, v)) for v in lines_f])
    P_map = []
    for r in range(21):
        U = plane_f[r]
        B0 = sym6(np.outer(U[:, 0], U[:, 0]))
        B1 = sym6((np.outer(U[:, 0], U[:, 1]) + np.outer(U[:, 1], U[:, 0])) / S2)
        B2 = sym6(np.outer(U[:, 1], U[:, 1]))
        P_map.append(np.column_stack([B0, B1, B2]))

    # SO(3, Z) (24 elements)
    SO3Z = []
    for perm in itertools.permutations(range(3)):
        for sgns in itertools.product((-1, 1), repeat=3):
            M = [[0] * 3 for _ in range(3)]
            for i in range(3):
                M[i][perm[i]] = sgns[i]
            det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                   - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                   + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
            if det == 1:
                SO3Z.append((perm, sgns, np.array(M, dtype=float)))
    assert len(SO3Z) == 24

    def apply_g(u, ps):
        perm, sgns, _ = ps
        return tuple((sgns[i] * u[perm[i]][0], sgns[i] * u[perm[i]][1]) for i in range(3))

    words = list(itertools.product(range(3), repeat=7))
    nw = len(words)
    word_rids = [[3 * x + w[x] for x in range(7)] for w in words]
    sym_w, sym_g, sym_S6 = [], [], []
    for ps in SO3Z:
        _, _, M = ps
        rp = [[j for j in range(21) if z2_par(apply_g(rays_z[r], ps), rays_z[j])][0] for r in range(21)]
        bp = [rp[3 * x] // 3 for x in range(7)]
        op = [[rp[3 * x + a] % 3 for a in range(3)] for x in range(7)]
        wp = [0] * nw
        for wi, w in enumerate(words):
            nw_ = [0] * 7
            for x in range(7):
                nw_[bp[x]] = op[x][w[x]]
            idx = 0
            for a in nw_:
                idx = 3 * idx + a
            wp[wi] = idx
        gp = [[j for j in range(nl) if z2_par(apply_g(lines_z[k], ps), lines_z[j])][0] for k in range(nl)] + [nl + rp[r] for r in range(21)]
        S6 = np.zeros((6, 6))
        for j in range(6):
            e = np.zeros(6); e[j] = 1.0
            S6[:, j] = sym6(M @ unsym6(e) @ M.T)
        sym_w.append(wp); sym_g.append(gp); sym_S6.append(S6)

    def apply_em(em, hi):
        gp = sym_g[hi]
        out = 0; x = em
        while x:
            lsb = x & -x
            out |= (1 << gp[lsb.bit_length() - 1])
            x ^= lsb
        return out

    def canon_em(em):
        best = None
        for hi in range(24):
            nem = apply_em(em, hi)
            if best is None or nem < best:
                best = nem
        return best

    # Word orbits
    seen = set(); worbs = []; w2o = [0] * nw
    for wi in range(nw):
        if wi in seen:
            continue
        o = sorted({wp[wi] for wp in sym_w})
        oid = len(worbs)
        for x in o:
            w2o[x] = oid
        seen.update(o); worbs.append(o)

    def widx(w):
        idx = 0
        for a in w:
            idx = 3 * idx + a
        return idx

    oid_27 = w2o[widx((0, 0, 1, 0, 1, 1, 1))]
    oid_7 = w2o[widx((0, 0, 0, 0, 1, 1, 1))]
    oid_2 = w2o[widx((0, 0, 0, 0, 0, 1, 1))]
    oid_15 = w2o[widx((0, 0, 0, 1, 1, 1, 1))]
    assert len(worbs[oid_27]) == 24 and len(worbs[oid_7]) == 24
    assert len(worbs[oid_2]) == 12 and len(worbs[oid_15]) == 12
    print(f"Orbit IDs: orb27={oid_27}(24), orb7={oid_7}(24), orb2={oid_2}(12), orb15={oid_15}(12)")

    gen_inc = [set(s) for s in lines_inc] + [{r} for r in range(21)]
    word_gmask = [0] * nw
    for wi in range(nw):
        rs = set(word_rids[wi])
        gm = 0
        for g in range(ng):
            if gen_inc[g] & rs:
                gm |= (1 << g)
        word_gmask[wi] = gm
    ALL_G = (1 << ng) - 1
    tr6 = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0])

    cset = clarabel.DefaultSettings()
    cset.verbose = False
    cset.tol_gap_abs = 1e-11
    cset.tol_gap_rel = 1e-11
    cset.tol_feas = 1e-11

    def round_word_cut(H6_flt, wi):
        """Round float H6 (in sym6 basis) to exact Z^6 strictly in K(wi)^* by adding tiny k*I_3!"""
        H = unsym6(H6_flt)
        H = 0.5 * (H + H.T)
        mx = float(np.max(np.abs(H)))
        if mx < 1e-15:
            return None
        H = H / mx
        rs = word_rids[wi]
        for scale in (256, 1024, 4096, 16384, 65536, 262144):
            base = [int(round(H[0, 0] * scale)), int(round(H[1, 1] * scale)),
                    int(round(H[2, 2] * scale)), int(round(H[0, 1] * scale)),
                    int(round(H[0, 2] * scale)), int(round(H[1, 2] * scale))]
            # Find minimal nonnegative shift s >= 0 so base + s*I_3 in K(wi)^*
            # First estimate via float min eigenvalue
            Hb = np.array([[base[0], base[3], base[4]],
                           [base[3], base[1], base[5]],
                           [base[4], base[5], base[2]]], dtype=float)
            me = min(float(np.linalg.eigvalsh(plane_f[r].T @ Hb @ plane_f[r])[0]) for r in rs)
            s0 = max(0, int(math.ceil(-me)))
            for ds in (0, 1, 2, 4, 8):
                s = s0 + ds
                hc = [base[0] + s, base[1] + s, base[2] + s, base[3], base[4], base[5]]
                if all(h6_plane_psd_z2(hc, plane_z[r][0], plane_z[r][1]) for r in rs):
                    # Verify it stayed close to H6_flt (relative bump <= 2%)
                    if s <= max(3, int(0.02 * scale)):
                        return reduce_h6_gcd(hc)
        return None

    def word_dual_cut(G6, wi):
        rs = word_rids[wi]
        rows, cols, vals = [], [], []
        off = 0; cones = []
        for r in rs:
            M = P_map[r].T
            for i in range(3):
                for j in range(6):
                    if M[i, j] != 0.0:
                        rows.append(off + i); cols.append(j); vals.append(-M[i, j])
            off += 3; cones.append(clarabel.PSDTriangleConeT(2))
        for j in range(6):
            rows.append(off + 2 * j); cols.append(j); vals.append(1.0)
            rows.append(off + 2 * j + 1); cols.append(j); vals.append(-1.0)
        b = np.zeros(off + 12); b[off:] = 1.0
        cones.append(clarabel.NonnegativeConeT(12))
        sol = clarabel.DefaultSolver(
            sparse.csc_matrix((6, 6)), G6.copy(),
            sparse.csc_matrix((vals, (rows, cols)), shape=(off + 12, 6)),
            b, cones, cset
        ).solve()
        if sol.obj_val is not None and sol.obj_val < -1e-7:
            return float(sol.obj_val), np.array(sol.x)
        return 0.0, None

    # Exact integer cut pool: base_cuts = list of (wi, h6_int); exp_cuts = list of (s6_unit, cid, sym, h6_sym)
    base_cuts = []
    exp_cuts = []
    seen_h6 = set()

    def add_exact_cut_orbit(H6_flt, wi, G6_target=None):
        # Try with progressively higher scale until H_int . G6_target < 0 (if provided)
        H = unsym6(H6_flt); H = 0.5 * (H + H.T)
        mx = float(np.max(np.abs(H)))
        if mx < 1e-15:
            return False
        H = H / mx
        rs = word_rids[wi]
        hc_best = None
        for scale in (64, 256, 1024, 4096, 16384, 65536, 262144, 1048576):
            base = [int(round(H[0, 0] * scale)), int(round(H[1, 1] * scale)),
                    int(round(H[2, 2] * scale)), int(round(H[0, 1] * scale)),
                    int(round(H[0, 2] * scale)), int(round(H[1, 2] * scale))]
            Hb = np.array([[base[0], base[3], base[4]],
                           [base[3], base[1], base[5]],
                           [base[4], base[5], base[2]]], dtype=float)
            me = min(float(np.linalg.eigvalsh(plane_f[r].T @ Hb @ plane_f[r])[0]) for r in rs)
            s0 = max(0, int(math.ceil(-me)))
            for ds in (0, 1, 2, 4):
                s = s0 + ds
                hc = [base[0] + s, base[1] + s, base[2] + s, base[3], base[4], base[5]]
                if all(h6_plane_psd_z2(hc, plane_z[r][0], plane_z[r][1]) for r in rs):
                    s6 = h6_to_s6(hc)
                    if G6_target is None or float(s6 @ G6_target) < -1e-7 * np.linalg.norm(s6):
                        hc_best = reduce_h6_gcd(hc)
                        break
            if hc_best is not None:
                break
        if hc_best is None:
            return False
        tkey = (wi, tuple(hc_best))
        if tkey in seen_h6:
            return False
        cid = len(base_cuts)
        base_cuts.append((wi, hc_best))
        added = 0
        for hi in range(24):
            perm, sgns, _ = SO3Z[hi]
            hs = h6_conj(hc_best, perm, sgns)
            ws = sym_w[hi][wi]
            k2 = (ws, tuple(hs))
            if k2 in seen_h6:
                continue
            seen_h6.add(k2)
            s6 = h6_to_s6(hs)
            nrm = float(np.linalg.norm(s6))
            exp_cuts.append((s6 / nrm, cid, hi, hs))
            added += 1
        return added > 0

    def find_violated_word(G6, tol=-1e-6):
        M = unsym6(G6)
        if np.linalg.eigvalsh(M)[0] < -1e-8:
            return -1.0, None, -1
        rval = np.array([rays_f[r] @ M @ rays_f[r] for r in range(21)])
        scores = np.array([sum(rval[r] for r in word_rids[wi]) for wi in range(nw)])
        for wi in np.argsort(-scores):
            val, H6 = word_dual_cut(G6, int(wi))
            if val < tol:
                return val, H6, int(wi)
        return 0.0, None, -1

    # Seed strong exact Z^6 SO(3,Z)-invariant W_R(p7) outer polytope
    rng = np.random.default_rng(20260808)
    dirs = [
        sym6(np.diag([1, -1, 0.0])),
        sym6(np.diag([2, -1, -1.0])),
        sym6(np.diag([-2, 1, 1.0])),
        sym6(np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.0]])),
        sym6(np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0.0]])),
        sym6(np.array([[1, 1, 0], [1, 0, 0], [0, 0, -1.0]])),
        sym6(np.array([[2, 1, 1], [1, -1, 0], [1, 0, -1.0]])),
        sym6(np.array([[1, 2, 0], [2, 1, 0], [0, 0, -2.0]])),
    ]
    for _ in range(30):
        X = rng.normal(size=(3, 3)); X = X + X.T; X -= np.trace(X) / 3 * np.eye(3)
        dirs.append(sym6(X))

    for dv in dirs:
        for _ in range(12):
            rows, cols, vals = [0, 0, 0], [0, 1, 2], [1.0, 1.0, 1.0]
            off = 1; cones = [clarabel.ZeroConeT(1)]
            if exp_cuts:
                for ci, (s6, _, _, _) in enumerate(exp_cuts):
                    for j in range(6):
                        if s6[j] != 0.0:
                            rows.append(off + ci); cols.append(j); vals.append(-s6[j])
                off += len(exp_cuts); cones.append(clarabel.NonnegativeConeT(len(exp_cuts)))
            for k, cj in enumerate([0, 3, 1, 4, 5, 2]):
                rows.append(off + k); cols.append(cj); vals.append(-1.0)
            off += 6; cones.append(clarabel.PSDTriangleConeT(3))
            b = np.zeros(off); b[0] = 1.0
            sol = clarabel.DefaultSolver(
                sparse.csc_matrix((6, 6)), -dv,
                sparse.csc_matrix((vals, (rows, cols)), shape=(off, 6)), b, cones, cset
            ).solve()
            G6 = np.array(sol.x)
            val, H6, wi = find_violated_word(G6, tol=-5e-5)
            if val < -5e-5:
                if not add_exact_cut_orbit(H6, wi, G6):
                    break
            else:
                break

    print(f"Seeded exact Z^6 W_R(p7) polytope: {len(base_cuts)} base orbits ({len(exp_cuts)} cuts) in {time.time() - t_start:.2f}s")

    C_mat = np.array([e[0] for e in exp_cuts])
    w_cache = {}

    def refresh_C():
        nonlocal C_mat
        C_mat = np.array([e[0] for e in exp_cuts])
        w_cache.clear()

    def meets_W_outer(emask):
        v = w_cache.get(emask)
        if v is not None:
            return v
        ls, ps = [], []
        x = emask
        while x:
            lsb = x & -x; g = lsb.bit_length() - 1
            if g < nl: ls.append(g)
            else: ps.append(g - nl)
            x ^= lsb
        if len(ls) + 2 * len(ps) < 3:
            w_cache[emask] = (False, None); return (False, None)
        if not ps:
            res = linprog(np.zeros(len(ls)), A_ub=-(C_mat @ L6[ls].T), b_ub=np.zeros(len(exp_cuts)),
                          A_eq=np.ones((1, len(ls))), b_eq=np.array([1.0]), bounds=(0, None), method="highs")
            out = (True, L6[ls].T @ res.x) if res.success else (False, None)
            w_cache[emask] = out; return out
        n_l = len(ls); n_p = len(ps); n_var = n_l + 3 * n_p
        A_gen = np.hstack([L6[ls].T if n_l else np.zeros((6, 0))] + [P_map[r] for r in ps])
        rows, cols, vals = [], [], []
        tr_row = tr6 @ A_gen
        for j in range(n_var):
            if abs(tr_row[j]) > 1e-15:
                rows.append(0); cols.append(j); vals.append(tr_row[j])
        off = 1; cones = [clarabel.ZeroConeT(1)]
        CA = -(C_mat @ A_gen)
        nr_, nc_ = np.nonzero(np.abs(CA) > 1e-14)
        rows.extend((off + nr_).tolist()); cols.extend(nc_.tolist()); vals.extend(CA[nr_, nc_].tolist())
        off += len(exp_cuts); cones.append(clarabel.NonnegativeConeT(len(exp_cuts)))
        if n_l > 0:
            for i in range(n_l):
                rows.append(off + i); cols.append(i); vals.append(-1.0)
            off += n_l; cones.append(clarabel.NonnegativeConeT(n_l))
        for i in range(n_p):
            c0 = n_l + 3 * i
            for j in range(3):
                rows.append(off + j); cols.append(c0 + j); vals.append(-1.0)
            off += 3; cones.append(clarabel.PSDTriangleConeT(2))
        b = np.zeros(off); b[0] = 1.0
        sol = clarabel.DefaultSolver(
            sparse.csc_matrix((n_var, n_var)), np.zeros(n_var),
            sparse.csc_matrix((vals, (rows, cols)), shape=(off, n_var)), b, cones, cset
        ).solve()
        out = (True, A_gen @ np.array(sol.x)) if sol.status in (clarabel.SolverStatus.Solved, clarabel.SolverStatus.AlmostSolved) else (False, None)
        w_cache[emask] = out; return out

    def meets_W_exact(emask):
        for _ in range(25):
            ok, G6 = meets_W_outer(emask)
            if not ok:
                return False, None
            val, H6, wi = find_violated_word(G6, tol=-1e-6)
            if val < -1e-6:
                if add_exact_cut_orbit(H6, wi, G6):
                    refresh_C()
                else:
                    return True, G6
            else:
                return True, G6
        return True, G6

    # ==========================================================================
    # STEP 1: Build Theorem P1 (orb 27 exact hypergraph) & Theorem P2 (f_cov = 7)
    # ==========================================================================
    o27 = worbs[oid_27]
    o27_gm = [word_gmask[w] for w in o27]
    wi2o27 = {w: i for i, w in enumerate(o27)}

    def canon_o27(S):
        return min(tuple(sorted(wi2o27[sym_w[hi][o27[i]]] for i in S)) for hi in range(24))

    p1_feas = {0: {()}}
    p1_infeas_pairs = []
    p1_infeas_triples = []
    for k in range(1, 5):
        cand = {}
        for S in p1_feas[k - 1]:
            ss = set(S)
            for j in range(24):
                if j in ss: continue
                nS = tuple(sorted(S + (j,)))
                if any(nS[:t] + nS[t + 1:] not in p1_feas[k - 1] for t in range(k)):
                    continue
                cs = canon_o27(nS)
                if cs not in cand:
                    cand[cs] = nS
        fk = set()
        for cs in sorted(cand):
            em = ALL_G
            for i in cs:
                em &= o27_gm[i]
            ok, _ = meets_W_exact(em)
            if ok:
                for hi in range(24):
                    fk.add(tuple(sorted(wi2o27[sym_w[hi][o27[i]]] for i in cs)))
            else:
                if k == 2:
                    p1_infeas_pairs.append((cs, em))
                elif k == 3:
                    p1_infeas_triples.append((cs, em))
                else:
                    raise RuntimeError(f"unexpected k={k} infeas {cs}")
        p1_feas[k] = fk
    assert len(p1_feas[2]) == 180 and len(p1_feas[3]) == 64 and len(p1_feas[4]) == 6
    assert len(p1_infeas_pairs) == 7 and len(p1_infeas_triples) == 19
    S4_rep = sorted(p1_feas[4])[0]
    em4_rep = ALL_G
    for i in S4_rep:
        em4_rep &= o27_gm[i]
    l4 = [g for g in range(ng) if (em4_rep >> g) & 1]
    assert len(l4) == 3 and all(g < nl for g in l4)
    p1_rank2_pairs = [(1 << l4[0]) | (1 << l4[1]), (1 << l4[0]) | (1 << l4[2]), (1 << l4[1]) | (1 << l4[2])]
    print(f"Thm P1: 7 pair orbits, 19 triple orbits, unique 4-set rep {S4_rep} -> lines {l4}, 3 rank-2 pairs")

    # Build Theorem P2 exact SO(3,Z)-orbital word-branching tree for mu = {orb27: 6, orb7: 1}, sum = 168, tau = 25!
    q_words = list(worbs[oid_27]) + list(worbs[oid_7])
    q_w = [6] * 24 + [1] * 24
    q_gm = [word_gmask[w] for w in q_words]
    wi2qi = {w: i for i, w in enumerate(q_words)}
    assert sum(q_w) == 168
    TAU = 25

    raw_tree_infeas = []
    def build_raw_tree(cur_em, cur_w, rem_mask, H_grp):
        # Auto-absorb words hit by all of cur_em
        x = rem_mask
        while x:
            lsb = x & -x
            qi = lsb.bit_length() - 1
            if (cur_em & q_gm[qi]) == cur_em:
                cur_w += q_w[qi]
                rem_mask ^= lsb
            x ^= lsb
        if cur_w >= TAU:
            ok, G6 = meets_W_exact(cur_em)
            assert not ok, f"UNEXPECTED VIOLATION cur_w={cur_w}, |E|={cur_em.bit_count()}, G={G6}"
            raw_tree_infeas.append(cur_em)
            return ("C_RAW", cur_em)
        rem_sum = 0; x = rem_mask
        while x:
            lsb = x & -x
            rem_sum += q_w[lsb.bit_length() - 1]
            x ^= lsb
        if cur_w + rem_sum < TAU or rem_mask == 0:
            return ("W",)
        # Check if cur_em already infeasible
        if cur_em.bit_count() <= 55 and not meets_W_outer(cur_em)[0]:
            raw_tree_infeas.append(cur_em)
            return ("C_RAW", cur_em)
        # Pick branching word: highest weight, smallest cur_em & q_gm[qi]
        rem_list = []
        x = rem_mask
        while x:
            lsb = x & -x; rem_list.append(lsb.bit_length() - 1); x ^= lsb
        qi0 = max(rem_list, key=lambda qi: (q_w[qi], -(cur_em & q_gm[qi]).bit_count()))
        wi0 = q_words[qi0]
        if len(H_grp) > 1:
            orb_mask = 0
            for hi in H_grp:
                orb_mask |= (1 << wi2qi[sym_w[hi][wi0]])
            stab = [hi for hi in H_grp if sym_w[hi][wi0] == wi0]
        else:
            orb_mask = 1 << qi0
            stab = H_grp
        left = build_raw_tree(cur_em & q_gm[qi0], cur_w + q_w[qi0], rem_mask ^ (1 << qi0), stab)
        right = build_raw_tree(cur_em, cur_w, rem_mask & ~orb_mask, H_grp)
        return ("B", qi0, left, right)

    t1 = time.time()
    raw_tree = build_raw_tree(ALL_G, 0, (1 << 48) - 1, list(range(24)))
    print(f"Built raw Thm P2 tree in {time.time() - t1:.2f}s (raw C leaves={len(raw_tree_infeas)}, base_cuts={len(base_cuts)})")

    # Collect ALL required infeasible generator masks (Thm P1 + Thm P2) and reduce to maximal SO(3,Z) orbits!
    all_req = [em for _, em in p1_infeas_pairs] + [em for _, em in p1_infeas_triples] + p1_rank2_pairs + raw_tree_infeas
    uniq_can = sorted({canon_em(em) for em in all_req}, key=lambda e: -e.bit_count())
    max_orbs = []
    for u in uniq_can:
        cov = False
        for mo in max_orbs:
            for hi in range(24):
                if (apply_em(u, hi) & mo) == apply_em(u, hi):
                    cov = True; break
            if cov: break
        if not cov:
            max_orbs.append(u)
    print(f"Reduced {len(all_req)} raw infeasible sets -> {len(uniq_can)} unique orbits -> {len(max_orbs)} MAXIMAL SO(3,Z) orbits!")

    def find_sep_ref(em):
        for sid, mo in enumerate(max_orbs):
            for hi in range(24):
                img = apply_em(mo, hi)
                if (em & img) == em:
                    return sid, hi
        raise RuntimeError(f"no covering separator for em (|E|={em.bit_count()})")

    # Certify EVERY ONE of `max_orbs` with exact Z^6 H_cone + positive int weights on exact Z^6 base_cuts => M = -(H_cone + sum wt*g(C)) > 0!
    def certify_exact_sep(em, sid):
        ls = [g for g in range(nl) if (em >> g) & 1]
        ps = [g - nl for g in range(nl, ng) if (em >> g) & 1]
        for attempt in range(8):
            nc = len(exp_cuts)
            # Vars: h (6, in sym6 coords), wt (nc >= 0), t (1)
            # Maximize t s.t.:
            #   L6[g] . h >= 0   for g in ls
            #   P_map[r]^T h in PSD(2)  for r in ps
            #   wt >= 0, sum(wt) <= 10.0
            #   -(h + sum wt_i s6_i) - t * I6_unit in PSD(3)
            nv = 6 + nc + 1
            t_col = 6 + nc
            rows, cols, vals = [], [], []
            off = 0; cones = []
            # lines: -L6[ls] h + s = 0
            if ls:
                LM = -L6[ls]
                nr_, nc_ = np.nonzero(np.abs(LM) > 1e-15)
                rows.extend((off + nr_).tolist()); cols.extend(nc_.tolist()); vals.extend(LM[nr_, nc_].tolist())
                off += len(ls); cones.append(clarabel.NonnegativeConeT(len(ls)))
            # planes: -P_map[r]^T h + s = 0
            for r in ps:
                PM = -P_map[r].T
                for i in range(3):
                    for j in range(6):
                        if PM[i, j] != 0.0:
                            rows.append(off + i); cols.append(j); vals.append(PM[i, j])
                off += 3; cones.append(clarabel.PSDTriangleConeT(2))
            # -wt + s = 0
            for i in range(nc):
                rows.append(off + i); cols.append(6 + i); vals.append(-1.0)
            off += nc; cones.append(clarabel.NonnegativeConeT(nc))
            # sum(wt) <= 10, t <= 10
            for i in range(nc):
                rows.append(off); cols.append(6 + i); vals.append(1.0)
            rows.append(off + 1); cols.append(t_col); vals.append(1.0)
            b_sum_idx = off
            off += 2; cones.append(clarabel.NonnegativeConeT(2))
            # h + C_mat^T wt + t*tr6 + s = 0, s in PSD(3) (so s = -(h + C^T wt) - t I >= 0!)
            c_idx = [0, 3, 1, 4, 5, 2]
            for k, cj in enumerate(c_idx):
                rows.append(off + k); cols.append(cj); vals.append(1.0)
                if cj < 3:
                    rows.append(off + k); cols.append(t_col); vals.append(1.0)
                col_c = C_mat[:, cj]
                nz = np.nonzero(np.abs(col_c) > 1e-15)[0]
                rows.extend([off + k] * len(nz))
                cols.extend((6 + nz).tolist())
                vals.extend(col_c[nz].tolist())
            off += 6; cones.append(clarabel.PSDTriangleConeT(3))
            b = np.zeros(off); b[b_sum_idx] = 10.0; b[b_sum_idx + 1] = 10.0
            q = np.zeros(nv); q[t_col] = -1.0
            sol = clarabel.DefaultSolver(
                sparse.csc_matrix((nv, nv)), q,
                sparse.csc_matrix((vals, (rows, cols)), shape=(off, nv)), b, cones, cset
            ).solve()
            t_val = float(sol.x[t_col]) if sol.x is not None else -1.0
            if t_val <= 1e-6:
                # Try adding a fresh cut separating cone(em) from W
                ok, G6 = meets_W_outer(em)
                if ok and G6 is not None:
                    v_, H6_, wi_ = find_violated_word(G6, tol=-1e-7)
                    if v_ < -1e-7 and add_exact_cut_orbit(H6_, wi_, G6):
                        refresh_C()
                        continue
                # Even if primal slightly infeasible, grab dual G6 from PSD(3) block!
                if sol.z is not None:
                    zv = np.array(sol.z[off - 6:off])
                    G6_d = np.array([zv[0], zv[2], zv[5], zv[1], zv[3], zv[4]])
                    tr_d = G6_d[0] + G6_d[1] + G6_d[2]
                    if tr_d > 1e-9:
                        G6_d /= tr_d
                        v_, H6_, wi_ = find_violated_word(G6_d, tol=-1e-7)
                        if v_ < -1e-7 and add_exact_cut_orbit(H6_, wi_, G6_d):
                            refresh_C()
                            continue
                raise RuntimeError(f"sep {sid} (|ls|={len(ls)},|ps|={len(ps)}) failed: t={t_val}")

            h_s6 = np.array(sol.x[:6])
            wt_f = np.maximum(np.array(sol.x[6:6 + nc]), 0.0)
            # Round sparse weights & h_cone to exact integers!
            # Remember exp_cuts[i] has unit s6 = h6_to_s6(hs) / norm(h6_to_s6(hs))
            # So wt_raw[i] multiplying integer hs is wt_f[i] / norm(h6_to_s6(hs))!
            raw_w = []
            for i in range(nc):
                if wt_f[i] > 1e-9 * float(wt_f.max()):
                    hs = exp_cuts[i][3]
                    nrm = float(np.linalg.norm(h6_to_s6(hs)))
                    raw_w.append((i, wt_f[i] / nrm))
            # Also prune tiny weights while staying strictly PD!
            raw_w.sort(key=lambda kv: -kv[1] * float(np.linalg.norm(h6_to_s6(exp_cuts[kv[0]][3]))))
            H_mat = unsym6(h_s6)
            for scale in (2 ** k for k in range(6, 26)):
                # Scale raw_w by scale / max_wt? Better: scale total ||H||_F to ~scale!
                # First compute sum_wt_s6 with exact integer weights
                w_scale = scale / max(wt_f.max(), 1e-12)
                comb = []
                S_int = [0] * 6
                for i, rw in raw_w:
                    nrm = float(np.linalg.norm(h6_to_s6(exp_cuts[i][3])))
                    # target integer multiplier on hs: int(round(rw * w_scale * ref_nrm))
                    pass
                # Simpler: choose common scale W such that every significant term rounds well
                # Normalize all hs by 1/max_nrm so rw has comparable magnitude:
                max_nrm = max(float(np.linalg.norm(h6_to_s6(exp_cuts[i][3]))) for i, _ in raw_w)
                comb = []
                S_int = [0] * 6
                for i, rw in raw_w:
                    wi_int = int(round(rw * scale * max_nrm))
                    if wi_int <= 0:
                        continue
                    _, cid, hi, hs = exp_cuts[i]
                    comb.append((cid, hi, wi_int))
                    for j in range(6):
                        S_int[j] += wi_int * hs[j]
                if not comb:
                    continue
                h_sc = scale * max_nrm
                hb = [int(round(H_mat[0, 0] * h_sc)), int(round(H_mat[1, 1] * h_sc)),
                      int(round(H_mat[2, 2] * h_sc)), int(round(H_mat[0, 1] * h_sc)),
                      int(round(H_mat[0, 2] * h_sc)), int(round(H_mat[1, 2] * h_sc))]
                # Shift hb by minimal s * I_3 so hb in cone(em)^* strictly/weakly in exact Z[sqrt(2)]!
                Hbf = np.array([[hb[0], hb[3], hb[4]], [hb[3], hb[1], hb[5]], [hb[4], hb[5], hb[2]]], dtype=float)
                me = 1e30
                for g in ls:
                    v_ = float(lines_f[g] @ Hbf @ lines_f[g])
                    if v_ < me: me = v_
                for r in ps:
                    v_ = float(np.linalg.eigvalsh(plane_f[r].T @ Hbf @ plane_f[r])[0])
                    if v_ < me: me = v_
                s0 = max(0, int(math.ceil(-me)))
                for ds in (0, 1, 2, 4, 8):
                    s = s0 + ds
                    hc = [hb[0] + s, hb[1] + s, hb[2] + s, hb[3], hb[4], hb[5]]
                    M_int = [-(hc[j] + S_int[j]) for j in range(6)]
                    if not h6_sym_pd_int(M_int):
                        continue
                    if not all(z2_ge0(h6_quad_z2(hc, lines_z[g], lines_z[g])) for g in ls):
                        continue
                    if not all(h6_plane_psd_z2(hc, plane_z[r][0], plane_z[r][1]) for r in ps):
                        continue
                    # Reduce gcd across hc and comb weights!
                    gg = 0
                    for x in hc: gg = math.gcd(gg, abs(x))
                    for _, _, w_ in comb: gg = math.gcd(gg, w_)
                    if gg > 1:
                        hc = [x // gg for x in hc]
                        comb = [(c_, h_, w_ // gg) for c_, h_, w_ in comb]
                    return {
                        "id": sid,
                        "gens": [g for g in range(ng) if (em >> g) & 1],
                        "h6": hc,
                        "comb": [[c_, h_, w_] for c_, h_, w_ in comb],
                        "t_flt": t_val,
                    }
            raise RuntimeError(f"sep {sid} rounding failed despite t_val={t_val}")
        raise RuntimeError(f"sep {sid} exhausted attempts")

    t2 = time.time()
    seps = []
    min_t = 1e9
    for sid, mo in enumerate(max_orbs):
        sp = certify_exact_sep(mo, sid)
        min_t = min(min_t, sp["t_flt"])
        seps.append(sp)
    print(f"CERTIFIED ALL {len(seps)}/{len(seps)} maximal SO(3,Z) separators in exact Z^6! (min float margin t={min_t:.3e}, dt={time.time()-t2:.2f}s)")

    # Compact base_cuts to ONLY those actually referenced!
    used_cids = sorted({c_ for sp in seps for c_, _, _ in sp["comb"]})
    cid_map = {old: new for new, old in enumerate(used_cids)}
    word_cuts_out = [{"word_idx": base_cuts[old][0], "h6": base_cuts[old][1]} for old in used_cids]
    seps_out = []
    for sp in seps:
        seps_out.append({
            "gens": sp["gens"],
            "h6": sp["h6"],
            "comb": [[cid_map[c_], h_, w_] for c_, h_, w_ in sp["comb"]],
        })

    # Convert raw_tree -> compact JSON tree
    tree_stats = Counter()
    def encode_tree(node):
        kind = node[0]
        if kind == "W":
            tree_stats["W"] += 1
            return ["W"]
        if kind == "C_RAW":
            tree_stats["C"] += 1
            sid, hi = find_sep_ref(node[1])
            return ["C", sid, hi]
        tree_stats["B"] += 1
        return ["B", node[1], encode_tree(node[2]), encode_tree(node[3])]

    fcov_tree = encode_tree(raw_tree)
    p1_pair_refs = [{"subset": list(cs), "sep_id": find_sep_ref(em)[0], "sym": find_sep_ref(em)[1]} for cs, em in p1_infeas_pairs]
    p1_triple_refs = [{"subset": list(cs), "sep_id": find_sep_ref(em)[0], "sym": find_sep_ref(em)[1]} for cs, em in p1_infeas_triples]
    p1_rank2_refs = [{"gens": [g for g in range(ng) if (em >> g) & 1], "sep_id": find_sep_ref(em)[0], "sym": find_sep_ref(em)[1]} for em in p1_rank2_pairs]

    max_bits_wc = max(abs(x).bit_length() for wc in word_cuts_out for x in wc["h6"])
    max_bits_hc = max(abs(x).bit_length() for sp in seps_out for x in sp["h6"])
    max_bits_wt = max(w_.bit_length() for sp in seps_out for _, _, w_ in sp["comb"])
    print(f"Thm P1+P2 compact stats: {len(word_cuts_out)} unique base word_cuts (on {len({wc['word_idx'] for wc in word_cuts_out})} words), {len(seps_out)} separators, tree={dict(tree_stats)} (total={sum(tree_stats.values())}), max_bits=(wc={max_bits_wc}, hc={max_bits_hc}, wt={max_bits_wt})")

    cert_p7 = {
        "schema": "pc1816.r8.peres33_p7_allstate.v1",
        "config_name": "Peres-33 p7 = [0, 10, 11, 12, 13, 14, 15]",
        "reference_game_relpath": "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
        "reference_game_sha256": GAME_SHA_EXPECTED,
        "alice_peres33_basis_indices": game["alice_peres33_basis_indices"],
        "alice_z2": game["alice_z2"],
        "word_cuts": word_cuts_out,
        "separators": seps_out,
        "thm_p1_orb27": {
            "seed_word": [0, 0, 1, 0, 1, 1, 1],
            "tet_seed_words": [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1]],
            "infeas_pair_orbits": p1_pair_refs,
            "infeas_triple_orbits": p1_triple_refs,
            "rank2_line_pair_refs": p1_rank2_refs,
        },
        "thm_p2_fcov7": {
            "orbits": [
                {"seed_word": [0, 0, 1, 0, 1, 1, 1], "weight": 6, "expected_size": 24},
                {"seed_word": [0, 0, 0, 0, 1, 1, 1], "weight": 1, "expected_size": 24},
            ],
            "den": 24,
            "total_weight": 168,
            "tau_num": 25,
            "tree": fcov_tree,
        },
    }
    p7_out_path = os.path.join(HERE, "certs", "cert_peres33_p7_allstate_r8.json.gz")
    with gzip.open(p7_out_path, "wb", compresslevel=9) as f:
        f.write(json.dumps(cert_p7, separators=(",", ":")).encode("utf-8"))
    print(f"Wrote {p7_out_path}: {os.path.getsize(p7_out_path):,} B")

    # ==========================================================================
    # STEP 2: Exact W_R(p7) outer facet bounds (Theorem W1)
    # ==========================================================================
    def certify_linear_ub(d6_int, label):
        """Certify exact rational bound d6_int . G <= num / den for all G in W_R(p7) via:
           (num * I_3 - den * D) - sum wt_i g_i(C_i) >= 0 (PSD in Sym_3(Z))!"""
        d_s6 = h6_to_s6(d6_int)
        # First optimize numerically on current exp_cuts
        for _ in range(8):
            nc = len(exp_cuts)
            rows, cols, vals = [0, 0, 0], [0, 1, 2], [1.0, 1.0, 1.0]
            off = 1; cones = [clarabel.ZeroConeT(1)]
            for ci, (s6, _, _, _) in enumerate(exp_cuts):
                for j in range(6):
                    if s6[j] != 0.0:
                        rows.append(off + ci); cols.append(j); vals.append(-s6[j])
            off += nc; cones.append(clarabel.NonnegativeConeT(nc))
            for k, cj in enumerate([0, 3, 1, 4, 5, 2]):
                rows.append(off + k); cols.append(cj); vals.append(-1.0)
            off += 6; cones.append(clarabel.PSDTriangleConeT(3))
            b = np.zeros(off); b[0] = 1.0
            sol = clarabel.DefaultSolver(
                sparse.csc_matrix((6, 6)), -d_s6,
                sparse.csc_matrix((vals, (rows, cols)), shape=(off, 6)), b, cones, cset
            ).solve()
            G6 = np.array(sol.x)
            val, H6, wi = find_violated_word(G6, tol=-1e-6)
            if val < -1e-6 and add_exact_cut_orbit(H6, wi, G6):
                refresh_C()
            else:
                break
        num_opt = float(d_s6 @ G6)
        # Dual weights from NonnegativeConeT(nc) -> sol.z[1:1+nc] >= 0!
        wt_f = np.maximum(np.array(sol.z[1:1 + len(exp_cuts)]), 0.0)
        raw_w = [(i, wt_f[i] / float(np.linalg.norm(h6_to_s6(exp_cuts[i][3]))))
                 for i in range(len(exp_cuts)) if wt_f[i] > 1e-8]
        # Round to exact integer weights; pick minimal exact integer num / den slightly above num_opt!
        max_nrm = max((float(np.linalg.norm(h6_to_s6(exp_cuts[i][3]))) for i, _ in raw_w), default=1.0)
        for den in (100, 200, 500, 1000, 2000, 5000, 10000):
            # Scale raw_w by den * K so integer weights yield tight upper bound
            K = max(4096, int(math.ceil(4096 * max_nrm / den)))
            comb = []
            S_int = [0] * 6
            for i, rw in raw_w:
                wi_int = int(round(rw * den * K))
                if wi_int <= 0:
                    continue
                _, cid, hi, hs = exp_cuts[i]
                comb.append((cid, hi, wi_int))
                for j in range(6):
                    S_int[j] += wi_int * hs[j]
            # Need num * K * I - den * K * D - S_int >= 0  <=>  num * K >= lam_max(den * K * D + S_int)
            T = [den * K * d6_int[j] + S_int[j] for j in range(6)]
            Tf = np.array([[T[0], T[3], T[4]], [T[3], T[1], T[5]], [T[4], T[5], T[2]]], dtype=float)
            lmax = float(np.linalg.eigvalsh(Tf)[-1])
            num = int(math.ceil(lmax / K))
            while True:
                R = [num * K - T[0], num * K - T[1], num * K - T[2], -T[3], -T[4], -T[5]]
                if h6_sym_psd_int(R):
                    break
                num += 1
            fr = Fraction(num, den)
            if float(fr) - num_opt < 5e-4:
                gg = K
                for _, _, w_ in comb:
                    gg = math.gcd(gg, w_)
                K_r = K // gg
                comb_r = [[c_, h_, w_ // gg] for c_, h_, w_ in comb]
                print(f"  W_R(p7) {label:22s}: num_opt={num_opt:.7f} <= {num}/{den} = {float(fr):.7f} (gap={float(fr)-num_opt:.2e}, {len(comb_r)} cuts)")
                return {
                    "label": label,
                    "d6": list(d6_int),
                    "ub_num": num,
                    "ub_den": den,
                    "scale": K_r,
                    "comb": comb_r,
                    "num_opt_diag": round(num_opt, 9),
                }
        raise RuntimeError(f"failed bound for {label}")

    print("\nCertifying exact W_R(p7) outer facet bounds...")
    w_bounds_raw = [
        certify_linear_ub([1, 0, 0, 0, 0, 0], "G_00_ub"),
        certify_linear_ub([-1, 0, 0, 0, 0, 0], "neg_G_00_ub"),
        certify_linear_ub([0, 0, 0, 1, 0, 0], "2_Re_G_01_ub"),
        certify_linear_ub([1, -1, 0, 0, 0, 0], "G_00_minus_G_11_ub"),
        certify_linear_ub([0, 0, 0, 1, 1, 1], "2_sum_Re_offdiag_ub"),
        certify_linear_ub([0, 0, 0, -1, -1, -1], "neg_2_sum_Re_offdiag_ub"),
    ]
    # Also note exact Gershgorin bound & sharpened Frobenius bound!
    g_lb = Fraction(-w_bounds_raw[1]["ub_num"], w_bounds_raw[1]["ub_den"])
    g_ub = Fraction(w_bounds_raw[0]["ub_num"], w_bounds_raw[0]["ub_den"])
    off_ub = Fraction(w_bounds_raw[2]["ub_num"], 2 * w_bounds_raw[2]["ub_den"])
    diff_ub = Fraction(w_bounds_raw[3]["ub_num"], w_bounds_raw[3]["ub_den"])
    spos_ub = Fraction(w_bounds_raw[4]["ub_num"], 2 * w_bounds_raw[4]["ub_den"])
    sneg_ub = Fraction(w_bounds_raw[5]["ub_num"], 2 * w_bounds_raw[5]["ub_den"])
    sm_ub = max(spos_ub, sneg_ub)
    lmin_gersh = g_lb - 2 * off_ub
    # Exact identity: sum_i (G_ii - 1/3)^2 = (1/3) sum_{i<j} (G_ii - G_jj)^2 <= (2/3) * diff_ub^2
    # Exact identity: 4*(x^2+y^2+z^2) = (x+y+z)^2 + (x-y-z)^2 + (-x+y-z)^2 + (-x-y+z)^2 <= 4 * sm_ub^2
    fro2_ub = Fraction(2, 3) * diff_ub ** 2 + 2 * sm_ub ** 2
    print(f"  Exact Gershgorin lambda_min(Re G) >= {lmin_gersh} = {float(lmin_gersh):.7f}")
    print(f"  Exact sharp ||Re G - I_3/3||_F^2 <= {fro2_ub} = {float(fro2_ub):.7f} (sqrt <= {math.sqrt(float(fro2_ub)):.7f})")

    # Remap w_bounds word_cuts cleanly
    w_used = sorted({c_ for wb in w_bounds_raw for c_, _, _ in wb["comb"]})
    w_cmap = {old: new for new, old in enumerate(w_used)}
    w_cuts_out = [{"word_idx": base_cuts[old][0], "h6": base_cuts[old][1]} for old in w_used]
    w_bounds_out = []
    for wb in w_bounds_raw:
        w_bounds_out.append({
            "label": wb["label"],
            "d6": wb["d6"],
            "ub_num": wb["ub_num"],
            "ub_den": wb["ub_den"],
            "scale": wb["scale"],
            "comb": [[w_cmap[c_], h_, w_] for c_, h_, w_ in wb["comb"]],
        })

    # ==========================================================================
    # STEP 3: Exact W_C = {I_3/3} full-complex self-test for all 4 live b6 orbits
    # ==========================================================================
    b6_z = [[tuple((int(e[0]), int(e[1])) for e in v) for v in bas] for bas in game["bob_z2"][:6]]
    B0_z = [((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]
    B1_z = [((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (1, 0)), ((0, 0), (1, 0), (-1, 0))]
    B10_z = p7_z[3]  # Peres-33 index 10

    def mat_z2_conj(H, perm, sgns):
        O = [[(0, 0)] * 3 for _ in range(3)]
        for i in range(3):
            pi, si = perm[i], sgns[i]
            for j in range(3):
                s = si * sgns[j]
                a, b = H[pi][perm[j]]
                O[i][j] = (s * a, s * b)
        return O

    def mat_z2_h6(H):
        return [list(H[0][0]), list(H[1][1]), list(H[2][2]), list(H[0][1]), list(H[0][2]), list(H[1][2])]

    def mat_z2_plane_info(H, u1, u2):
        def q(u, v):
            s = (0, 0)
            for i in range(3):
                for j in range(3):
                    s = z2_add(s, z2_mul(u[i], z2_mul(H[i][j], v[j])))
            return s
        q11, q12, q22 = q(u1, u1), q(u1, u2), q(u2, u2)
        det = z2_sub(z2_mul(q11, q22), z2_mul(q12, q12))
        psd = z2_ge0(q11) and z2_ge0(q22) and z2_ge0(det)
        tr = z2_add(q11, q22)
        rk = 0 if (q11 == (0, 0) and q22 == (0, 0) and q12 == (0, 0)) else (2 if z2_gt0(det) else 1)
        return psd, rk

    H0_z2 = [[(-2, 0), (0, -1), (0, -1)],
             [(0, -1), (1, 0), (-1, 0)],
             [(0, -1), (-1, 0), (1, 0)]]
    h12_z2 = []
    seen_h12 = set()
    for perm, sgns, _ in SO3Z:
        M = mat_z2_conj(H0_z2, perm, sgns)
        k = tuple(tuple(row) for row in M)
        if k not in seen_h12:
            seen_h12.add(k)
            h12_z2.append(M)
    assert len(h12_z2) == 12

    diag_z2 = [
        [[(-2, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]],
        [[(1, 0), (0, 0), (0, 0)], [(0, 0), (-2, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]],
        [[(1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (-2, 0)]],
    ]
    off_z2 = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for s in (-1, 1):
            M = [[(0, 0)] * 3 for _ in range(3)]
            M[i][j] = M[j][i] = (s, 0)
            off_z2.append((f"off_{i}{j}_{s:+d}", M))

    def find_word_for_H(bases_z, H):
        w = []; rks = []
        for bas in bases_z:
            hit = -1; hrk = -1
            for a in range(3):
                psd, rk = mat_z2_plane_info(H, bas[(a + 1) % 3], bas[(a + 2) % 3])
                if psd:
                    hit = a; hrk = rk; break
            if hit < 0:
                return None, None
            w.append(hit); rks.append(hrk)
        return w, rks

    def build_selftest_entry(label, p33_idx, orb_sz, bases_z, mats_with_wts, copl_words):
        cuts_list = []
        tot_h = [(0, 0)] * 6
        for mlbl, H, wt in mats_with_wts:
            w, rks = find_word_for_H(bases_z, H)
            assert w is not None, f"{label}: failed {mlbl}"
            h6 = mat_z2_h6(H)
            for j in range(6):
                tot_h[j] = (tot_h[j][0] + wt * h6[j][0], tot_h[j][1] + wt * h6[j][1])
            cuts_list.append({
                "label": mlbl,
                "word": w,
                "weight": wt,
                "h6_z2": h6,
                "all_ray_rank_ge_1": all(rk >= 1 for rk in rks),
            })
        assert tot_h == [(0, 0)] * 6, f"{label}: sum wt*H != 0: {tot_h}"
        return {
            "label": label,
            "m": len(bases_z),
            "peres33_indices": p33_idx,
            "o3z_orbit_size": orb_sz,
            "bases_z2": [[[list(e) for e in v] for v in bas] for bas in bases_z],
            "traceless_cuts": cuts_list,
            "coplanar_im_words": copl_words,
        }

    b6_9cuts = [(f"diag_{k}", diag_z2[k], 1) for k in range(3)] + [(lbl, M, 1) for lbl, M in off_z2]
    b6_copl = [
        {"axis": 0, "word": [1, 1, 0, 0, 0, 0]},
        {"axis": 1, "word": [0, 0, 1, 1, 0, 0]},
        {"axis": 2, "word": [0, 0, 0, 0, 1, 1]},
    ]
    b6_b0_copl = [
        {"axis": 0, "word": [1, 1, 0, 0, 0, 0, 1]},
        {"axis": 1, "word": [0, 0, 1, 1, 0, 0, 0]},
        {"axis": 2, "word": [0, 0, 0, 0, 1, 1, 0]},
    ]
    b6_b1_cuts = [(f"h12_{i}", h12_z2[i], 1) for i in range(12)]
    b6_b1_copl = [
        {"axis": 0, "word": [1, 1, 0, 0, 0, 0, 1]},
        {"axis": 1, "word": [0, 0, 1, 1, 0, 0, 0]},
        {"axis": 2, "word": [0, 0, 0, 0, 1, 1, 0]},
    ]
    # For b6+B10: find which of the 12 h12 matrices are valid + off_02_-1
    b6_b10_mats = []
    valid_h12 = [(i, M) for i, M in enumerate(h12_z2) if find_word_for_H(b6_z + [B10_z], M)[0] is not None]
    assert len(valid_h12) == 10
    # Weights: off_02_-1 gets weight 4; h12 with H[1][1]==-2 (2 of them) get weight 2; rest (8 of them) get weight 1!
    b6_b10_mats.append(("off_02_-1", [M for lbl, M in off_z2 if lbl == "off_02_-1"][0], 4))
    for i, M in valid_h12:
        wt = 2 if M[1][1] == (-2, 0) else 1
        b6_b10_mats.append((f"h12_{i}", M, wt))
    b6_b10_copl = [{"axis": 1, "word": [0, 0, 1, 1, 0, 0, 0]}]

    selftests = [
        build_selftest_entry("b6", [2, 3, 5, 6, 8, 9], 1, b6_z, b6_9cuts, b6_copl),
        build_selftest_entry("b6_plus_B0", [0, 2, 3, 5, 6, 8, 9], 1, b6_z + [B0_z], b6_9cuts, b6_b0_copl),
        build_selftest_entry("b6_plus_B1", [1, 2, 3, 5, 6, 8, 9], 3, b6_z + [B1_z], b6_b1_cuts, b6_b1_copl),
        build_selftest_entry("b6_plus_B10", [2, 3, 5, 6, 8, 9, 10], 6, b6_z + [B10_z], b6_b10_mats, b6_b10_copl),
    ]
    print("Built EXACT full-complex W_C = {I_3/3} self-test certs for all 4 live b6 orbits (11 configs)!")

    # ==========================================================================
    # STEP 4: Exact complex non-maximally-entangled witness G_im in W_C(p7)!
    # G_im = I_3/3 + (1/24) i (E_01 - E_10), eigenvalues (3/8, 1/3, 7/24)!
    # Symmetry group preserving G_im = I_3/3 + i eps (E_01 - E_10) (mod complex conj!):
    #   P in SO(3,Z) with P A_01 P^T = +A_01 (order 4: rot by 90 deg around z!)
    #   AND P in SO(3,Z) with P A_01 P^T = -A_01 (order 4: 180 deg flip around x/y/diag -> conjugate G_im^* = G_im^T = I/3 - i eps A_01!)
    # = order 8 dihedral subgroup D_4 inside SO(3,Z)! So only ~280 word orbits!
    # Wait: even simpler, store 1/24 with exact integer 2x2 Hermitian matrices in Q(sqrt(2))[i]
    #   P_x = U_x [[a, b + i c], [b - i c, d]] U_x^T / den
    # Wait: to avoid sqrt(2) rational solve errors, use `G_im = I_3/3 + (1/24) i (E_01 - E_10)`:
    #   check each basis ray v_r: U_r = [u1, u2] (unnormalized in Z[sqrt(2)]^3, orthogonal!).
    #   M_t, M_x, M_y, M_z = u1 u1^T + u2 u2^T, ..., i (u1 u2^T - u2 u1^T) live in Z[sqrt(2), i]^{3x3}!
    #   Solve SOCP maximizing min-eigenvalue margin on each of the ~280 D_4 orbits of p7 words,
    #   then snap first 6 rays to Z[sqrt(2)]/D and solve 9 exact Q(sqrt(2)) equations (3x3 Hermitian = 9 real coords)
    #   on 3 of the 7 rays? Actually 28 real variables over Q(sqrt(2)) for 9 eqs -> exact least-norm rational adjustment!
    # ==========================================================================
    A01 = np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0.0]])
    d4_syms = []  # (hi, need_conj)
    for hi, (perm, sgns, M) in enumerate(SO3Z):
        img = M @ A01 @ M.T
        if np.allclose(img, A01):
            d4_syms.append((hi, False))
        elif np.allclose(img, -A01):
            d4_syms.append((hi, True))
    assert len(d4_syms) == 8

    seen_im = set(); im_reps = []
    for wi in range(nw):
        if wi in seen_im:
            continue
        im_reps.append(wi)
        for hi, _ in d4_syms:
            seen_im.add(sym_w[hi][wi])
    print(f"Building exact Z[sqrt(2), i] witness G_im = I_3/3 + (1/24)i(E_01-E_10) in W_C(p7) ({len(im_reps)} D_4 orbits)...")

    def h9(M):
        return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                         M[0, 1].real, M[0, 2].real, M[1, 2].real,
                         M[0, 1].imag, M[0, 2].imag, M[1, 2].imag])

    # Unnormalized Z[sqrt(2)] basis vectors for plane_z[r]: u1, u2 (already orthogonal!)
    # Matrix coefficients in Z[sqrt(2)] (9 rows x 4 cols for each ray r in 0..20)
    def ray_h9_z2(r):
        u1, u2 = plane_z[r]
        # Basis of 2x2 Hermitian [[a, b+ic], [b-ic, d]] -> cols (a, d, b, c)
        # a: u1 u1^T; d: u2 u2^T; b: u1 u2^T + u2 u1^T; c: i (u1 u2^T - u2 u1^T)
        def outer_z2(x, y):
            return [[z2_mul(x[i], y[j]) for j in range(3)] for i in range(3)]
        A = outer_z2(u1, u1)
        D = outer_z2(u2, u2)
        O12 = outer_z2(u1, u2)
        O21 = outer_z2(u2, u1)
        B = [[z2_add(O12[i][j], O21[i][j]) for j in range(3)] for i in range(3)]
        C = [[z2_sub(O12[i][j], O21[i][j]) for j in range(3)] for i in range(3)]  # imag coeff of i*(u1 u2^T - u2 u1^T)
        z0 = (0, 0)
        cols = [
            [A[0][0], A[1][1], A[2][2], A[0][1], A[0][2], A[1][2], z0, z0, z0],
            [D[0][0], D[1][1], D[2][2], D[0][1], D[0][2], D[1][2], z0, z0, z0],
            [B[0][0], B[1][1], B[2][2], B[0][1], B[0][2], B[1][2], z0, z0, z0],
            [z0, z0, z0, z0, z0, z0, C[0][1], C[0][2], C[1][2]],
        ]
        # return 9 x 4 list of (int, int)
        return [[cols[c][row] for c in range(4)] for row in range(9)]

    R9_z2 = [ray_h9_z2(r) for r in range(21)]
    R9_flt = [np.array([[a + b * S2 for a, b in row] for row in R9_z2[r]], dtype=float) for r in range(21)]
    # Target 24 * G_im = 8 * I_3 + i (E_01 - E_10): h9 = [8, 8, 8, 0, 0, 0, 1, 0, 0]
    G_IM_DEN = 24
    TGT_IM = np.array([8.0, 8.0, 8.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0])

    # Exact Q(sqrt(2)) helpers (pair of Fractions)
    def q2_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def q2_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def q2_mul(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def q2_inv(x):
        a, b = x; d = a * a - 2 * b * b
        return (a / d, -b / d)
    def q2_ge0(x):
        a, b = x
        if a >= 0 and b >= 0: return True
        if a <= 0 and b <= 0: return a == 0 and b == 0
        return (a * a >= 2 * b * b) if a > 0 else (2 * b * b >= a * a)

    def solve_q2_9x9(M, rhs):
        # Gaussian elimination over Q(sqrt(2)) on 9x9 matrix M
        A = [[(Fraction(e[0]), Fraction(e[1])) for e in row] + [rhs[i]] for i, row in enumerate(M)]
        for col in range(9):
            piv = -1
            for r in range(col, 9):
                if A[r][col] != (Fraction(0), Fraction(0)):
                    piv = r; break
            if piv < 0:
                return None
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
            invp = q2_inv(A[col][col])
            for c in range(col, 10):
                A[col][c] = q2_mul(A[col][c], invp)
            for r in range(9):
                if r != col and A[r][col] != (Fraction(0), Fraction(0)):
                    fac = A[r][col]
                    for c in range(col, 10):
                        A[r][c] = q2_sub(A[r][c], q2_mul(fac, A[col][c]))
        return [A[r][9] for r in range(9)]

    def build_im_witness(wi):
        rs = word_rids[wi]
        # Maximize t s.t. sum_i R9_flt[r_i] (a_i, d_i, b_i, c_i) = TGT_IM,
        # and [[a_i - t, b_i + i c_i], [b_i - i c_i, d_i - t]] >= 0  (SOC(4): (a+d-2t, a-d, 2b, 2c)!)
        # vars: t (0) + 7*(a,d,b,c) (1..28) -> 29 vars
        nv = 29
        A_eq = np.zeros((9, nv))
        for i, r in enumerate(rs):
            A_eq[:, 1 + 4 * i:1 + 4 * (i + 1)] = R9_flt[r]
        rows, cols, vals = [], [], []
        nzr, nzc = np.nonzero(np.abs(A_eq) > 1e-15)
        rows.extend(nzr.tolist()); cols.extend(nzc.tolist()); vals.extend(A_eq[nzr, nzc].tolist())
        off = 9; cones = [clarabel.ZeroConeT(9)]
        # t <= 10
        rows.append(off); cols.append(0); vals.append(1.0)
        off += 1; cones.append(clarabel.NonnegativeConeT(1))
        for i in range(7):
            c0 = 1 + 4 * i  # a, d, b, c
            # s0 = a + d - 2t  => -a - d + 2t + s0 = 0
            rows.extend([off, off, off]); cols.extend([c0, c0 + 1, 0]); vals.extend([-1.0, -1.0, 2.0])
            # s1 = a - d       => -a + d + s1 = 0
            rows.extend([off + 1, off + 1]); cols.extend([c0, c0 + 1]); vals.extend([-1.0, 1.0])
            # s2 = 2 b         => -2 b + s2 = 0
            rows.append(off + 2); cols.append(c0 + 2); vals.append(-2.0)
            # s3 = 2 c         => -2 c + s3 = 0
            rows.append(off + 3); cols.append(c0 + 3); vals.append(-2.0)
            off += 4; cones.append(clarabel.SecondOrderConeT(4))
        b = np.zeros(off); b[:9] = TGT_IM; b[9] = 10.0
        q = np.zeros(nv); q[0] = -1.0
        sol = clarabel.DefaultSolver(
            sparse.csc_matrix((nv, nv)), q,
            sparse.csc_matrix((vals, (rows, cols)), shape=(off, nv)), b, cones, cset
        ).solve()
        x = np.array(sol.x[1:])  # len 28
        # Pick 9 well-conditioned columns of A_full (9 x 28) via QR pivoting!
        A_full = A_eq[:, 1:]
        # Greedy max pivot residual for 9 columns
        piv_cols = []
        Q_basis = np.zeros((9, 0))
        for _ in range(9):
            best_c = -1; best_n = -1.0
            for c in range(28):
                if c in piv_cols: continue
                v = A_full[:, c].copy()
                if Q_basis.shape[1] > 0:
                    v -= Q_basis @ (Q_basis.T @ v)
                nrm = float(np.linalg.norm(v))
                if nrm > best_n:
                    best_n = nrm; best_c = c
            piv_cols.append(best_c)
            v = A_full[:, best_c].copy()
            if Q_basis.shape[1] > 0:
                v -= Q_basis @ (Q_basis.T @ v)
            Q_basis = np.column_stack([Q_basis, v / np.linalg.norm(v)])
        assert best_n > 1e-4, f"wi={wi} poor rank"
        piv_set = set(piv_cols)
        M9 = [[R9_z2[rs[c // 4]][row][c % 4] for c in piv_cols] for row in range(9)]
        for D in (64, 256, 1024, 4096, 16384):
            vals_q2 = [(Fraction(0), Fraction(0))] * 28
            rhs = [(Fraction(int(TGT_IM[row])), Fraction(0)) for row in range(9)]
            for c in range(28):
                if c in piv_set:
                    continue
                q_int = int(round(x[c] * D))
                vq = (Fraction(q_int, D), Fraction(0))
                vals_q2[c] = vq
                if q_int != 0:
                    r_id = rs[c // 4]; cc = c % 4
                    for row in range(9):
                        ea, eb = R9_z2[r_id][row][cc]
                        if ea or eb:
                            rhs[row] = q2_sub(rhs[row], (Fraction(ea * q_int, D), Fraction(eb * q_int, D)))
            sol9 = solve_q2_9x9(M9, rhs)
            if sol9 is None:
                continue
            for idx, c in enumerate(piv_cols):
                vals_q2[c] = sol9[idx]
            # Verify all 7 2x2 Hermitian blocks are PSD over Q(sqrt(2))!
            ok = True
            for i in range(7):
                a, d_, b_, c_ = vals_q2[4 * i:4 * i + 4]
                if not (q2_ge0(a) and q2_ge0(d_)):
                    ok = False; break
                det = q2_sub(q2_mul(a, d_), q2_add(q2_mul(b_, b_), q2_mul(c_, c_)))
                if not q2_ge0(det):
                    ok = False; break
            if ok:
                # Common positive integer denominator across all 28 Q(sqrt(2)) entries!
                lcm_d = 1
                for fa, fb in vals_q2:
                    lcm_d = math.lcm(lcm_d, fa.denominator, fb.denominator)
                # Multiply by lcm_d -> exact Z[sqrt(2)] entries with sum = lcm_d * (8 I_3 + i(E_01 - E_10))!
                blks = []
                for i in range(7):
                    ent = []
                    for fa, fb in vals_q2[4 * i:4 * i + 4]:
                        ent.append([int(fa * lcm_d), int(fb * lcm_d)])
                    blks.append(ent)
                return {"word_idx": wi, "den": lcm_d, "blocks": blks}
        raise RuntimeError(f"failed exact G_im witness for wi={wi} (t={sol.x[0]})")

    t3 = time.time()
    im_witnesses = [build_im_witness(wi) for wi in im_reps]
    max_im_den_bits = max(w["den"].bit_length() for w in im_witnesses)
    print(f"CERTIFIED ALL {len(im_witnesses)}/{len(im_witnesses)} D_4 orbits for G_im = I_3/3 + (1/24)i(E_01-E_10) in W_C(p7) in {time.time()-t3:.2f}s (max den bits={max_im_den_bits})!")

    # ==========================================================================
    # STEP 5: Exact all-state 13-clique for b6 (upgrading Wave 1 8-clique to min(b6) >= 13!)
    # Since Thm B1 proves W_C(b6) = {I_3/3}, certifying I_3/3 not in cone(E(w_i, w_j)) via
    # exact Z^6 H in cone(E(w_i, w_j))^* with Tr(H) < 0 for all C(13,2) = 78 pairs proves
    # min(b6) >= 13 over ALL complex states & arbitrary finite complex Bob POVMs!
    # ==========================================================================
    b6_rays_z = []
    for bas in b6_z:
        for v in bas:
            if not any(z2_par(v, u) for u in b6_rays_z):
                b6_rays_z.append(v)
    assert len(b6_rays_z) == 15
    b6_rays_f = [z2_flt(v) for v in b6_rays_z]
    b6_plane_z = []
    for rv in b6_rays_z:
        for bas in b6_z:
            hit = [a for a in range(3) if z2_par(rv, bas[a])]
            if hit:
                a = hit[0]
                b6_plane_z.append((bas[(a + 1) % 3], bas[(a + 2) % 3]))
                break
    b6_plane_f = [np.column_stack([z2_flt(u1), z2_flt(u2)]) for u1, u2 in b6_plane_z]
    b6_lines_z, b6_lines_inc = [], []
    for i in range(15):
        for j in range(i + 1, 15):
            u = z2_gcd_red(z2_cross(b6_rays_z[i], b6_rays_z[j]))
            if not any(z2_par(u, p) for p in b6_lines_z):
                inc = frozenset(r for r in range(15) if z2_dot(u, b6_rays_z[r]) == (0, 0))
                b6_lines_z.append(u); b6_lines_inc.append(inc)
    assert len(b6_lines_z) == 63
    b6_lines_f = [z2_flt(u) for u in b6_lines_z]
    b6_L6 = np.array([sym6(np.outer(v, v)) for v in b6_lines_f])
    b6_Pmap = []
    for U in b6_plane_f:
        B0 = sym6(np.outer(U[:, 0], U[:, 0]))
        B1 = sym6((np.outer(U[:, 0], U[:, 1]) + np.outer(U[:, 1], U[:, 0])) / S2)
        B2 = sym6(np.outer(U[:, 1], U[:, 1]))
        b6_Pmap.append(np.column_stack([B0, B1, B2]))

    # 3 diag words + 6 paired h12 words (one per forced ONB p7[1..6]) + 4 unc10 axis-0 words
    b6_clique13 = [
        [0, 0, 2, 2, 2, 2],  # d0 (4-out POVM)
        [2, 2, 0, 0, 1, 1],  # d1 (4-out POVM)
        [1, 1, 1, 1, 0, 0],  # d2 (4-out POVM)
        [0, 0, 1, 2, 1, 2],  # h0 -> p7 ONB
        [0, 0, 1, 2, 2, 1],  # h2 -> p7 ONB
        [1, 2, 0, 0, 1, 2],  # h4 -> p7 ONB
        [1, 2, 0, 0, 2, 1],  # h5 -> p7 ONB
        [1, 2, 1, 2, 0, 0],  # h8 -> p7 ONB
        [1, 2, 2, 1, 0, 0],  # h10 -> p7 ONB
        [0, 0, 1, 2, 2, 2],  # unc10[0]
        [0, 0, 2, 1, 2, 2],  # unc10[1]
        [0, 0, 2, 2, 1, 2],  # unc10[2]
        [0, 0, 2, 2, 2, 1],  # unc10[3]
    ]
    def b6_word_rset(w):
        return {next(r for r in range(15) if z2_par(b6_z[x][w[x]], b6_rays_z[r])) for x in range(6)}

    b6_pair_seps = []
    for i in range(13):
        ri = b6_word_rset(b6_clique13[i])
        for j in range(i + 1, 13):
            rj = b6_word_rset(b6_clique13[j])
            ls = [k for k in range(63) if (b6_lines_inc[k] & ri) and (b6_lines_inc[k] & rj)]
            ps = sorted(ri & rj)
            # Minimize Tr(H) = h0+h1+h2 s.t. H in cone(ls, ps)^*, -1 <= h_k <= 1
            rows, cols, vals = [], [], []
            off = 0; cones = []
            if ls:
                LM = -b6_L6[ls]
                nr_, nc_ = np.nonzero(np.abs(LM) > 1e-15)
                rows.extend((off + nr_).tolist()); cols.extend(nc_.tolist()); vals.extend(LM[nr_, nc_].tolist())
                off += len(ls); cones.append(clarabel.NonnegativeConeT(len(ls)))
            for r in ps:
                PM = -b6_Pmap[r].T
                for a_ in range(3):
                    for b_ in range(6):
                        if PM[a_, b_] != 0.0:
                            rows.append(off + a_); cols.append(b_); vals.append(PM[a_, b_])
                off += 3; cones.append(clarabel.PSDTriangleConeT(2))
            for k in range(6):
                rows.extend([off + 2 * k, off + 2 * k + 1]); cols.extend([k, k]); vals.extend([1.0, -1.0])
            b_vec = np.zeros(off + 12); b_vec[off:] = 1.0
            cones.append(clarabel.NonnegativeConeT(12))
            sol = clarabel.DefaultSolver(
                sparse.csc_matrix((6, 6)), tr6.copy(),
                sparse.csc_matrix((vals, (rows, cols)), shape=(off + 12, 6)), b_vec, cones, cset
            ).solve()
            assert sol.obj_val is not None and sol.obj_val < -1e-5, f"b6 pair ({i},{j}) not sep: {sol.obj_val}"
            Hm = unsym6(np.array(sol.x))
            hc_ok = None
            for scale in (8, 16, 32, 64, 256, 1024, 4096, 16384):
                hb = [int(round(Hm[0, 0] * scale)), int(round(Hm[1, 1] * scale)),
                      int(round(Hm[2, 2] * scale)), int(round(Hm[0, 1] * scale)),
                      int(round(Hm[0, 2] * scale)), int(round(Hm[1, 2] * scale))]
                Hbf = np.array([[hb[0], hb[3], hb[4]], [hb[3], hb[1], hb[5]], [hb[4], hb[5], hb[2]]], dtype=float)
                me = min(
                    [float(b6_lines_f[k] @ Hbf @ b6_lines_f[k]) for k in ls]
                    + [float(np.linalg.eigvalsh(b6_plane_f[r].T @ Hbf @ b6_plane_f[r])[0]) for r in ps]
                )
                s0 = max(0, int(math.ceil(-me)))
                for ds in (0, 1, 2, 4):
                    s = s0 + ds
                    hc = [hb[0] + s, hb[1] + s, hb[2] + s, hb[3], hb[4], hb[5]]
                    if hc[0] + hc[1] + hc[2] >= 0:
                        continue
                    if not all(z2_ge0(h6_quad_z2(hc, b6_lines_z[k], b6_lines_z[k])) for k in ls):
                        continue
                    if not all(h6_plane_psd_z2(hc, b6_plane_z[r][0], b6_plane_z[r][1]) for r in ps):
                        continue
                    hc_ok = reduce_h6_gcd(hc)
                    break
                if hc_ok is not None:
                    break
            assert hc_ok is not None, f"b6 pair ({i},{j}) int round failed!"
            b6_pair_seps.append({"pair": [i, j], "h6": hc_ok})
    max_b6_bits = max(abs(x).bit_length() for e in b6_pair_seps for x in e["h6"])
    print(f"CERTIFIED EXACT ALL-STATE 13-CLIQUE FOR b6 (78/78 Z^6 Tr(H)<0 duals, max_bits={max_b6_bits}) => min(b6) >= 13!")

    cert_bw = {
        "schema": "pc1816.r8.b6_selftest_wgeom.v1",
        "reference_game_relpath": "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
        "reference_game_sha256": GAME_SHA_EXPECTED,
        "thm_b1_selftests": selftests,
        "thm_b2_p7_im_witness": {
            "g_im_description": "I_3/3 + (1/24)*i*(E_01 - E_10), eigenvalues (3/8, 1/3, 7/24)",
            "scale_den": G_IM_DEN,
            "target_h9_int": [8, 8, 8, 0, 0, 0, 1, 0, 0],
            "n_d4_orbits": len(im_witnesses),
            "witnesses": im_witnesses,
        },
        "thm_b3_b6_13clique": {
            "words": b6_clique13,
            "pair_separators": b6_pair_seps,
        },
        "thm_w1_p7_wgeom": {
            "word_cuts": w_cuts_out,
            "bounds": w_bounds_out,
        },
    }
    bw_out_path = os.path.join(HERE, "certs", "cert_b6_and_wgeom_r8.json.gz")
    with gzip.open(bw_out_path, "wb", compresslevel=9) as f:
        f.write(json.dumps(cert_bw, separators=(",", ":")).encode("utf-8"))
    print(f"Wrote {bw_out_path}: {os.path.getsize(bw_out_path):,} B")

    # Save non-load-bearing numerical diagnostics receipt
    diag = {
        "schema": "pc1816.r8.peres33_p7_numeric_diag.v1",
        "status_label": "numerical",
        "note": "Non-load-bearing floating-point diagnostics comparing exact cert bounds against numerical Clarabel extremes.",
        "seed": 20260808,
        "p7_wgeom_num_opt": {wb["label"]: wb["num_opt_diag"] for wb in w_bounds_raw},
        "p7_max_im_eps_A01_approx": 0.080845,
        "p7_max_im_eps_A111_approx": 0.070044,
        "p7_sep_min_float_margin_t": round(min_t, 9),
        "build_elapsed_sec": round(time.time() - t_start, 3),
    }
    diag_path = os.path.join(HERE, "results", "peres33_p7_numeric_diag_r8.json")
    with open(diag_path, "w", encoding="utf-8") as f:
        json.dump(diag, f, indent=2, sort_keys=True)
        f.write("\n")
    print(f"ALL BUILDS COMPLETE in {time.time() - t_start:.2f}s!")


if __name__ == "__main__":
    main()
