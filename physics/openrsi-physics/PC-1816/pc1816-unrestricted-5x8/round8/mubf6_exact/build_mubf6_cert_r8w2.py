#!/usr/bin/env python3
"""Build exact zero-float Z[sqrt(-3)] / Z^9 all-state orbital fractional proof tree
for `mubf6_75_m7 = E57 [0, 10, 11, 12, 14, 16, 19]` (m = 7, K = 6, LP = 7.5 at I_3/3):

Proves `f_cov(G) >= W_tot / (tau_num - 1) > 6` (hence `min(G) >= 7`, no 7x6 = 42 game!)
over ALL complex pure/mixed two-qutrit states rho >= 0, Tr(rho) = 1 (including
rank-deficient marginals G = Tr_B(rho)) and ALL arbitrary finite complex Bob POVMs,
in the even stronger union-family relaxation where each Bob setting chooses its own
marginal G_y in W(mubf6_75_m7).

Also computes exact Z[sqrt(-3)] diagonal facet bounds on W(mubf6_75_m7) and writes:
  - `certs/cert_mubf6_75_allstate_r8w2.json.gz`
  - `results/mubf6_75_build_r8w2.json`

Concurrency strictly <= 4 processes.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402

SQRT3 = math.sqrt(3.0)
S2 = math.sqrt(2.0)
ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
DW9 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0])
SOLVED = ("Solved", "AlmostSolved")
W1_Z3_PATH = ROOT / "round8" / "hunt_alg_povm" / "certs" / "flagships_zsqrt3_r8.json.gz"


# ---- Exact Z[sqrt(-3)] helpers: (a, b) <-> a + b*sqrt(-3) ----
def z_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z_cj(x): return (x[0], -x[1])
def z_mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def z_norm2(x): return x[0]*x[0] + 3*x[1]*x[1]


def v_dot(u, v):
    return z_add(z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])), z_mul(z_cj(u[2]), v[2]))


def v_cross(u, v):
    return (
        z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1])),
        z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2])),
        z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0])),
    )


def v_conj(u):
    return (z_cj(u[0]), z_cj(u[1]), z_cj(u[2]))


def v_par(u, v):
    return v_cross(u, v) == (ZERO, ZERO, ZERO)


def v_gcd_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all(a % 3 == 0 for a, _ in v):
        v = tuple((b, -a // 3) for a, b in v)
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    return v


def quad_vec9(u):
    """Exact 9-int q with u^dag H u == sum q[k] * h9[k] where
    H = [[h0, h3+h4*s3, h5+h6*s3], [h3-h4*s3, h1, h7+h8*s3], [h5-h6*s3, h7-h8*s3, h2]]."""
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
    d0 = z_mul(z_cj(u[0]), v[0])
    d1 = z_mul(z_cj(u[1]), v[1])
    d2 = z_mul(z_cj(u[2]), v[2])
    a01, b01 = z_mul(z_cj(u[0]), v[1]), z_mul(z_cj(u[1]), v[0])
    a02, b02 = z_mul(z_cj(u[0]), v[2]), z_mul(z_cj(u[2]), v[0])
    a12, b12 = z_mul(z_cj(u[1]), v[2]), z_mul(z_cj(u[2]), v[1])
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
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2] + q[3]*h[3] + q[4]*h[4]
            + q[5]*h[5] + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane9(pinfo, h):
    qu, qv, qr, qi = pinfo
    a = dot9(qu, h)
    if a < 0:
        return False
    b = dot9(qv, h)
    if b < 0:
        return False
    cr = dot9(qr, h); ci = dot9(qi, h)
    return a * b >= cr * cr + 3 * ci * ci


def is_pd_h9(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    if h00 <= 0 or h11 <= 0 or h22 <= 0:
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


def h9_to_np(h):
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h
    return np.array([
        [h0, h3 + 1j*SQRT3*h4, h5 + 1j*SQRT3*h6],
        [h3 - 1j*SQRT3*h4, h1, h7 + 1j*SQRT3*h8],
        [h5 - 1j*SQRT3*h6, h7 - 1j*SQRT3*h8, h2],
    ], dtype=complex)


def np_to_h9(M, scale):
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


def gcd_h9(h):
    g = 0
    for x in h:
        g = math.gcd(g, abs(x))
    return [x // g for x in h] if g > 1 else h


def repair_h9_planes(hv, pidxs, planes_q):
    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d] + hv[3:]
        return all(psd_plane9(planes_q[p], ht) for p in pidxs)
    if ok(0):
        return hv
    hi = 1
    while not ok(hi):
        hi *= 2
        if hi > 10**14:
            return None
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo] + hv[3:]


def repair_h9_gens(hv, glist, lines_q, planes_q, nl):
    ls = [g for g in glist if g < nl]
    ps = [g - nl for g in glist if g >= nl]
    # Fast lower bound for d from lines!
    d_min = 0
    for li in ls:
        q = lines_q[li]
        val = dot9(q, hv)
        if val < 0:
            norm2 = q[0] + q[1] + q[2]
            need = (-val + norm2 - 1) // norm2
            if need > d_min:
                d_min = need
    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d] + hv[3:]
        for li in ls:
            if dot9(lines_q[li], ht) < 0:
                return False
        for pi in ps:
            if not psd_plane9(planes_q[pi], ht):
                return False
        return True
    if ok(d_min):
        return [hv[0] + d_min, hv[1] + d_min, hv[2] + d_min] + hv[3:]
    step = 1
    while not ok(d_min + step):
        step *= 2
        if step > 10**15:
            return None
    lo = d_min + step // 2; hi = d_min + step
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo] + hv[3:]


def build_mubf6_exact_geom():
    """Construct canonical E57, extract mubf6_75_m7 = [0,10,11,12,14,16,19] (21 rays,
    111 special lines, 132 generators), and its exact stabilizer G_36 inside G432."""
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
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
    e_rays = [tuple((2*a - b, b) for a, b in r) for r in lib]
    e_bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v_dot(e_rays[i], e_rays[j]) == ZERO
        for k in range(j + 1, 57) if v_dot(e_rays[i], e_rays[k]) == ZERO and v_dot(e_rays[j], e_rays[k]) == ZERO
    ]
    assert len(e_rays) == 57 and len(e_bases) == 22
    bt = [0, 10, 11, 12, 14, 16, 19]
    rays = [e_rays[ri] for bi in bt for ri in e_bases[bi]]
    assert len(rays) == 21
    for i, j in itertools.combinations(range(21), 2):
        assert not v_par(rays[i], rays[j])
    sridx = [tuple(3*x + o for o in range(3)) for x in range(7)]

    # Planes: exact orthogonal basis from the other 2 vectors of the SAME ONB!
    planes_q = []
    for x in range(7):
        for o in range(3):
            u = rays[3*x + (o + 1) % 3]
            v = rays[3*x + (o + 2) % 3]
            assert v_dot(rays[3*x + o], u) == ZERO and v_dot(rays[3*x + o], v) == ZERO and v_dot(u, v) == ZERO
            qr, qi = bilin_vecs9(u, v)
            planes_q.append((quad_vec9(u), quad_vec9(v), qr, qi))

    # Special lines: (psi_i x psi_j)^*
    lines_z = []; lines_q = []; lines_inc = []
    for i in range(21):
        for j in range(i + 1, 21):
            u = v_gcd_red(v_conj(v_cross(rays[i], rays[j])))
            assert u != (ZERO, ZERO, ZERO)
            if not any(v_par(u, p) for p in lines_z):
                lines_z.append(u)
                lines_q.append(quad_vec9(u))
                bm = 0
                for k in range(21):
                    if v_dot(rays[k], u) == ZERO:
                        bm |= 1 << k
                lines_inc.append(bm)
    nl = len(lines_z)
    assert nl == 111, f"expected 111 lines, got {nl}"

    def find_ray(v):
        for k, rk in enumerate(rays):
            if v_par(v, rk):
                return k
        return None

    def find_line(v):
        for k, lk in enumerate(lines_z):
            if v_par(v, lk):
                return k
        raise RuntimeError("line not found")

    # Stabilizer G_36 inside G432 (monomial unitary + antiunitary)
    bsets = {frozenset(sridx[x]): x for x in range(7)}
    g_specs = []; g_rperms = []; g_gperms = []; g_wperms_fn = []
    for perm in itertools.permutations(range(3)):
        for ai, a in enumerate(TWO_ZETA):
            for bi, b in enumerate(TWO_ZETA):
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = []
                    ok = True
                    for r in rays:
                        v = tuple(z_mul(diag[perm[j]], z_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))
                        idx = find_ray(v)
                        if idx is None:
                            ok = False; break
                        rp.append(idx)
                    if not ok:
                        continue
                    # Check bases preserved as unordered set
                    if not all(frozenset(rp[3*x + o] for o in range(3)) in bsets for x in range(7)):
                        continue
                    lp = []
                    for u in lines_z:
                        v = tuple(z_mul(diag[perm[j]], z_cj(u[perm[j]]) if cjf else u[perm[j]]) for j in range(3))
                        lp.append(find_line(v))
                    gp = tuple(lp) + tuple(nl + r for r in rp)
                    g_specs.append((list(perm), ai, bi, cjf))
                    g_rperms.append(tuple(rp))
                    g_gperms.append(gp)
    ng = len(g_gperms)
    assert ng == 36, f"expected |Stab|=36, got {ng}"

    # Verify group closure & inverse table
    gp_map = {gp: i for i, gp in enumerate(g_gperms)}
    inv_g = [0] * ng
    id_gp = tuple(range(nl + 21))
    assert id_gp in gp_map and gp_map[id_gp] == 0
    for i, gp in enumerate(g_gperms):
        ig = [0] * (nl + 21)
        for k, v in enumerate(gp): ig[v] = k
        inv_g[i] = gp_map[tuple(ig)]

    # All 2,187 words
    words = list(itertools.product(range(3), repeat=7))
    w_map = {w: i for i, w in enumerate(words)}
    g_wperms = []
    for rp in g_rperms:
        wp = []
        for w in words:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3*x + w[x]]
                nw[r2 // 3] = r2 % 3
            wp.append(w_map[tuple(nw)])
        g_wperms.append(wp)

    # Generator -> list of float vectors & Clarabel blocks
    def v_np(v):
        a = np.array([complex(x[0], x[1]*SQRT3) for x in v], dtype=complex)
        return a / np.linalg.norm(a)
    r_np = [v_np(r) for r in rays]
    l_np = [v_np(u) for u in lines_z]

    # Exact float 9-vec convention: Tr(H G) = sum DW9 * hvec9(H) * hvec9(G)
    # Matching E.hvec9: [H00, H11, H22, Re H01, Im H01, Re H02, Im H02, Re H12, Im H12]
    Lvec = [E.hvec9(np.outer(u, u.conj())) for u in l_np]
    Pmat = [E.block_matrix9(E.plane_basis_c(r)) for r in r_np]

    # Word action on generators: gen_inc[g] = 21-bit ray incidence mask
    gen_inc = list(lines_inc) + [1 << r for r in range(21)]

    return {
        "bt": bt, "rays": rays, "sridx": sridx, "planes_q": planes_q,
        "lines_z": lines_z, "lines_q": lines_q, "lines_inc": lines_inc,
        "nl": nl, "nr": 21, "ngen": nl + 21, "gen_inc": gen_inc,
        "g_specs": g_specs, "g_rperms": g_rperms, "g_gperms": g_gperms,
        "g_wperms": g_wperms, "inv_g": inv_g, "ng": ng,
        "words": words, "w_map": w_map,
        "r_np": r_np, "l_np": l_np, "Lvec": Lvec, "Pmat": Pmat,
    }


def apply_g_mask(gp, mk, ngen):
    out = 0
    x = mk
    while x:
        lb = x & -x
        out |= 1 << gp[lb.bit_length() - 1]
        x ^= lb
    return out


def h9_to_r9(h9):
    return np.array([h9[0], h9[1], h9[2], h9[3], h9[4]*SQRT3, h9[5], h9[6]*SQRT3, h9[7], h9[8]*SQRT3], dtype=float)


def push_h9_exact_cand(h9, spec):
    perm, ai, bi, cjf = spec
    diag = [complex(x[0], x[1]*SQRT3) / 2.0 for x in ((2, 0), TWO_ZETA[ai], TWO_ZETA[bi])]
    M = h9_to_np(h9)
    if cjf:
        M = M.conj()
    U = np.zeros((3, 3), complex)
    for j in range(3):
        U[j, perm[j]] = diag[perm[j]]
    Mp = U @ M @ U.conj().T
    return np_to_h9(Mp, 1.0)


def build_tight_cuts_z3(geom, n_dirs=90, seed=77):
    """Harvest tight exact Z[sqrt(-3)] / Z^9 single-word cuts C_i in K(w_i)^* (closed under G_36!)."""
    r_np = geom["r_np"]; sridx = geom["sridx"]; planes_q = geom["planes_q"]
    words = geom["words"]; g_specs = geom["g_specs"]; g_wperms = geom["g_wperms"]
    MC = E.MinConfig(r_np, sridx, is_complete=True, tol=1e-9)
    rng = np.random.default_rng(seed)
    i3 = np.eye(3, dtype=complex) / 3.0
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), complex); D[i, i] = 1.0; D -= i3
        dirs.append(D / np.linalg.norm(D, "fro")); dirs.append(-D / np.linalg.norm(D, "fro"))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for ph in (1.0, 1j, np.exp(1j*math.pi/3), np.exp(2j*math.pi/3)):
            D = np.zeros((3, 3), complex); D[i, j] = ph; D[j, i] = ph.conjugate()
            dirs.append(D / np.linalg.norm(D, "fro")); dirs.append(-D / np.linalg.norm(D, "fro"))
    for _ in range(n_dirs):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = 0.5 * (A + A.conj().T); D -= np.trace(D).real * i3
        dirs.append(D / np.linalg.norm(D, "fro"))

    push_h9 = push_h9_exact_cand

    cuts = []  # list of (wi, h9)
    seen = set()
    wits = [i3]
    act = None
    for D in dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=act, max_rounds=35, batch_add=14, tol=1e-9, force_complex=True)
        if r["feasible"] is not True:
            continue
        act = r["active"]
        Gv = 0.5 * (r["G"] + r["G"].conj().T); Gv /= np.trace(Gv).real
        if all(np.linalg.norm(Gv - prev, "fro") > 0.015 for prev in wits) and len(wits) < 40:
            if E.check_in_W(MC, Gv, tol=1e-9)[0]:
                wits.append(Gv)
        for eps in (0.008, 0.03, 0.09):
            Go = Gv + eps * D
            Go = 0.5 * (Go + Go.conj().T)
            if np.linalg.eigvalsh(Go)[0] <= 1e-4:
                continue
            Go /= np.trace(Go).real
            co = E.FastCone(MC, G=Go, tol=1e-9, force_complex=True)
            gv = E.hvec9(Go)
            added_e = 0
            for wi_mc in act:
                if not co.in_K(MC.rset_masks[wi_mc]):
                    okf, Hf = co.dual_separator(MC.rset_masks[wi_mc] << MC.nl)
                    if not okf and Hf is not None:
                        mx = float(np.max(np.abs(Hf)))
                        if mx < 1e-9:
                            continue
                        w_tup = tuple(MC.rep_word(wi_mc))
                        wi = geom["w_map"][w_tup]
                        pidxs = [3*x + w_tup[x] for x in range(7)]
                        for sc in (4, 12, 32, 96, 256):
                            hv = repair_h9_planes(np_to_h9(Hf / mx, sc), pidxs, planes_q)
                            if hv is not None:
                                hv = gcd_h9(hv)
                                nh = max(abs(x) for x in hv)
                                if nh > 0 and float(np.sum(DW9 * h9_to_r9(hv) * gv)) < -1e-5 * nh:
                                    # Check & add full G_36 orbit of small cuts!
                                    if tuple(hv) not in seen:
                                        seen.add(tuple(hv)); cuts.append((wi, hv)); added_e += 1
                                        if nh <= 48 and len(cuts) < 500:
                                            for gi in range(1, geom["ng"]):
                                                w2 = g_wperms[gi][wi]
                                                h2 = gcd_h9(push_h9(hv, g_specs[gi]))
                                                if tuple(h2) not in seen:
                                                    p2 = [3*x + words[w2][x] for x in range(7)]
                                                    if all(psd_plane9(planes_q[p], h2) for p in p2):
                                                        seen.add(tuple(h2)); cuts.append((w2, h2))
                                    break
                        if added_e >= 2:
                            break
            if len(cuts) >= 650:
                break
        if len(cuts) >= 650:
            break
    print(f"  Harvested {len(cuts)} exact Z[sqrt(-3)] word cuts & {len(wits)} verified W witnesses", flush=True)
    return MC, cuts, wits


def solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm, glist, nl):
    """Test whether there exists Hermitian G (Tr G = 1) with G in cone(glist)
    and Tr(C_k G) >= 0 for all pre-normalized cuts in cut_r9_norm.
    If infeasible, returns (False, None, (h_r9, lam_c))."""
    d = 9; sd = 4
    ls = [g for g in glist if g < nl]
    ps = [g - nl for g in glist if g >= nl]
    nL = len(ls); nP = len(ps); nc = len(cut_r9_norm)
    nvar = d + nL + sd * nP
    rows, cols, vals, b = [], [], [], []
    # row 0: tr(G) = 1
    rows.extend([0, 0, 0]); cols.extend([0, 1, 2]); vals.extend([1.0, 1.0, 1.0]); b.append(1.0)
    r = 1
    off_L = d; off_P = d + nL
    for qi, li in enumerate(ls):
        lv = Lvec[li]
        for i in range(d):
            if lv[i] != 0.0:
                rows.append(r + i); cols.append(off_L + qi); vals.append(lv[i])
    for qi, pi in enumerate(ps):
        Bm = Pmat[pi]; c0 = off_P + sd * qi
        for i in range(d):
            for j in range(sd):
                v = Bm[i, j]
                if v != 0.0:
                    rows.append(r + i); cols.append(c0 + j); vals.append(v)
    for i in range(d):
        rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
    r += d
    cones = [clarabel.ZeroConeT(r)]
    row_c = r
    if nc:
        # -(DW9 * cv) . g + s = 0, s >= 0
        Wmat = -(cut_r9_norm * DW9[None, :])
        rr, cc = np.nonzero(Wmat)
        rows.extend((r + rr).tolist()); cols.extend(cc.tolist()); vals.extend(Wmat[rr, cc].tolist())
        b.extend([0.0] * nc); r += nc
        cones.append(clarabel.NonnegativeConeT(nc))
    if nL:
        rows.extend(range(r, r + nL)); cols.extend(range(off_L, off_L + nL)); vals.extend([-1.0] * nL)
        b.extend([0.0] * nL); r += nL
        cones.append(clarabel.NonnegativeConeT(nL))
    for qi in range(nP):
        c0 = off_P + sd * qi
        for j in range(sd):
            rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
        r += sd; cones.append(clarabel.SecondOrderConeT(sd))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 140
    st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
    status = str(sol.status).split(".")[-1]
    if status in SOLVED:
        G = E.hmat9(np.array(sol.x[:d]))
        return True, G, None
    if "PrimalInfeasible" in status:
        z = np.array(sol.z, dtype=float)
        hr = z[1: 1 + d] / DW9
        lam = np.maximum(z[row_c: row_c + nc], 0.0) if nc else np.zeros(0)
        if z[0] > 0:
            hr = -hr
        return False, None, (hr, lam)
    return True, None, None


def run_orbital_bnb(geom, MC, cuts, wits, orbit_seeds, tau_num, node_limit=50000, time_limit=60.0):
    """Build an explicit G_36-orbital WORD-branching fractional proof tree (W / C / X / B) proving
    that every S subseteq Q with cone(E(S)) intersect W_C != empty has mu(S) < tau_num!
    Node tags:
      ["W"]                        : mu(I) + mu(U) < tau_num
      ["C", sid, sym]              : E(I) subseteq g_{sym}(F_{sid})
      ["X", q0, sid, sym, sub]     : q0 in U, E(I u {q0}) subseteq g_{sym}(F_{sid}) => drop H*q0
      ["B", q0, left, right]       : q0 in U; left=(I u {q0}, U\\{q0}, Stab_H(q0)), right=(I, U\\H*q0, H)
    """
    t0 = time.time(); deadline = t0 + time_limit
    nl = geom["nl"]; ngen = geom["ngen"]; ng = geom["ng"]
    g_gperms = geom["g_gperms"]; g_wperms = geom["g_wperms"]; inv_g = geom["inv_g"]
    words = geom["words"]; gen_inc = geom["gen_inc"]
    Lvec = geom["Lvec"]; Pmat = geom["Pmat"]; planes_q = geom["planes_q"]

    # Build weighted support word list Q and integer weights (deterministic sorted orbits)
    q_wmap = {}
    q_words = []
    q_wts = []
    for seed_w, wt in orbit_seeds:
        wi0 = geom["w_map"][tuple(seed_w)]
        orb = sorted({g_wperms[gi][wi0] for gi in range(ng)})
        for wi in orb:
            assert wi not in q_wmap, f"overlapping orbit seed at word {words[wi]}"
            q_wmap[wi] = len(q_words)
            q_words.append(wi)
            q_wts.append(int(wt))
    nq = len(q_words)
    w_tot = sum(q_wts)
    all_q = (1 << nq) - 1
    all_g = (1 << ngen) - 1
    print(f"  [Orbital Word-B&B] |Q|={nq} words, W_tot={w_tot}, tau_num={tau_num} "
          f"(proves f_cov >= {w_tot}/{tau_num-1} = {w_tot/(tau_num-1):.5f}, 6*(tau-1)={6*(tau_num-1)})", flush=True)

    # q_gm[q] = 132-bit mask of generators hitting word q_words[q]
    q_gm = []
    for wi in q_words:
        w = words[wi]
        rm = 0
        for x in range(7):
            rm |= 1 << (3*x + w[x])
        bm = 0
        for g in range(ngen):
            if gen_inc[g] & rm:
                bm |= 1 << g
        q_gm.append(bm)
    q_perm = [[q_wmap[g_wperms[gi][wi]] for wi in q_words] for gi in range(ng)]

    def mu_mask(bm):
        s = 0; x = bm
        while x:
            lb = x & -x; s += q_wts[lb.bit_length() - 1]; x ^= lb
        return s

    mc_lf = [v / np.linalg.norm(v) for v in MC.lines]
    g2m_l = [int(np.argmax([abs(np.vdot(lf, mf)) for mf in mc_lf])) for lf in geom["l_np"]]
    assert len(set(g2m_l)) == nl
    def g2m_mask(mk):
        out = (mk >> nl) << nl
        x = mk & ((1 << nl) - 1)
        while x:
            lb = x & -x; out |= 1 << g2m_l[lb.bit_length() - 1]; x ^= lb
        return out
    co0 = E.FastCone(MC, G=np.eye(3, dtype=complex)/3.0, tol=1e-9, force_complex=True)

    cut_list = list(cuts)
    seen_cut = {tuple(h) for _, h in cut_list}
    cut_norms = [max(float(np.max(np.abs(h9_to_r9(h)))), 1.0) for _, h in cut_list]
    cut_r9_norm = np.array([h9_to_r9(h) / nrm for (_, h), nrm in zip(cut_list, cut_norms)], dtype=float)
    small_idx = sorted(range(len(cut_list)), key=lambda i: (max(abs(x) for x in cut_list[i][1]), i))[:120]
    W_fast = -(cut_r9_norm[small_idx] * DW9[None, :])
    W_full = -(cut_r9_norm * DW9[None, :])
    from scipy.optimize import linprog
    Lmat_all = np.column_stack(Lvec)

    def add_sep_cuts(Gf, max_add=5, push_orbit=True):
        nonlocal cut_r9_norm, W_full
        if len(cut_list) >= 2400:
            return 0
        Gf = 0.5 * (Gf + Gf.conj().T)
        tr = float(np.trace(Gf).real)
        if tr <= 1e-6 or float(np.linalg.eigvalsh(Gf)[0]) < -1e-6:
            return 0
        Gf = Gf / tr
        co = E.FastCone(MC, G=Gf, tol=1e-9, force_complex=True)
        gv = E.hvec9(Gf)
        g_specs = geom["g_specs"]
        new_rows = []
        added = 0
        for wi_mc in range(MC.nw):
            if not co.in_K(MC.rset_masks[wi_mc]):
                okf, Hf = co.dual_separator(MC.rset_masks[wi_mc] << MC.nl)
                if not okf and Hf is not None:
                    mx = float(np.max(np.abs(Hf)))
                    if mx < 1e-9:
                        continue
                    wtup = tuple(MC.rep_word(wi_mc))
                    wi = geom["w_map"][wtup]
                    pidxs = [3*x + wtup[x] for x in range(7)]
                    for sc in (8, 32, 128, 512, 2048, 8192, 65536):
                        hv = repair_h9_planes(np_to_h9(Hf / mx, sc), pidxs, planes_q)
                        if hv is not None:
                            hv = gcd_h9(hv)
                            if tuple(hv) not in seen_cut:
                                nh = max(abs(x) for x in hv)
                                if nh > 0 and float(np.sum(DW9 * h9_to_r9(hv) * gv)) < -1e-7 * nh:
                                    seen_cut.add(tuple(hv)); cut_list.append((wi, hv))
                                    nrm = max(float(np.max(np.abs(h9_to_r9(hv)))), 1.0)
                                    cut_norms.append(nrm)
                                    new_rows.append(h9_to_r9(hv) / nrm)
                                    added += 1
                                    if push_orbit and nh <= 256 and len(cut_list) < 2000:
                                        for gi in range(1, ng):
                                            w2 = g_wperms[gi][wi]
                                            h2 = gcd_h9(push_h9_exact_cand(hv, g_specs[gi]))
                                            if tuple(h2) not in seen_cut:
                                                p2 = [3*x + words[w2][x] for x in range(7)]
                                                if all(psd_plane9(planes_q[p], h2) for p in p2):
                                                    seen_cut.add(tuple(h2)); cut_list.append((w2, h2))
                                                    n2 = max(float(np.max(np.abs(h9_to_r9(h2)))), 1.0)
                                                    cut_norms.append(n2)
                                                    new_rows.append(h9_to_r9(h2) / n2)
                                    break
                    if added >= max_add:
                        break
        if new_rows:
            cut_r9_norm = np.vstack([cut_r9_norm, np.array(new_rows, dtype=float)])
            W_full = -(cut_r9_norm * DW9[None, :])
            for k in [k for k, v in w_cache.items() if v is None]:
                del w_cache[k]
        return len(new_rows)

    sep_masks = []
    sep_imgs = []
    seen_img = set()
    w_cache = {}

    def find_cached_sep(E_mask):
        for img, sid, sym in sep_imgs:
            if (E_mask & ~img) == 0:
                return sid, sym
        return None

    def register_sep(F_mask):
        hit = find_cached_sep(F_mask)
        if hit is not None:
            return hit
        sid = len(sep_masks)
        sep_masks.append(F_mask)
        for gi in range(ng):
            im = apply_g_mask(g_gperms[gi], F_mask, ngen)
            if im not in seen_img:
                seen_img.add(im)
                sep_imgs.append((im, sid, gi))
        return sid, 0

    def expand_sep_mask(E_mask, dual, margin=2e-4):
        F_big = E_mask
        if dual is not None:
            hr, _ = dual
            H_mat = E.hmat9(hr)
            for g in range(ngen):
                if not ((F_big >> g) & 1):
                    if g < nl:
                        u = geom["l_np"][g]
                        if float(np.real(u.conj() @ H_mat @ u)) > margin:
                            F_big |= 1 << g
                    else:
                        B = E.plane_basis_c(geom["r_np"][g - nl])
                        if np.linalg.eigvalsh(B.conj().T @ H_mat @ B)[0] > margin:
                            F_big |= 1 << g
        return F_big

    def is_cone_infeas(E_mask, expand=True):
        if E_mask in w_cache:
            return w_cache[E_mask]
        hit = find_cached_sep(E_mask)
        if hit is not None:
            w_cache[E_mask] = hit
            return hit
        if E_mask == 0:
            r = register_sep(0); w_cache[E_mask] = r; return r
        has_plane = (E_mask >> nl) != 0
        if not has_plane and E_mask.bit_count() < 3:
            r = register_sep(E_mask); w_cache[E_mask] = r; return r
        if co0.feasible(g2m_mask(E_mask)):
            w_cache[E_mask] = None; return None
        glist = [g for g in range(ngen) if (E_mask >> g) & 1]
        if not has_plane:
            Ls = Lmat_all[:, glist]
            res = linprog(np.zeros(len(glist)), A_ub=W_fast @ Ls, b_ub=np.zeros(len(W_fast)),
                          A_eq=Ls[:3, :].sum(axis=0, keepdims=True), b_eq=np.array([1.0]),
                          bounds=(0.0, None), method="highs")
            if res.status == 0 and res.x is not None:
                gv = Ls @ res.x
                if float(np.max(W_full @ gv)) <= 1e-7:
                    w_cache[E_mask] = None; return None
            feas, Gw, dual = solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm, glist, nl)
            if feas:
                w_cache[E_mask] = None; return None
        else:
            feas, Gw, dual = solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm[small_idx], glist, nl)
            if feas and Gw is not None and float(np.max(W_full @ E.hvec9(Gw))) > 1e-7:
                feas, Gw, dual = solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm, glist, nl)
            if feas:
                w_cache[E_mask] = None; return None
        F_big = expand_sep_mask(E_mask, dual) if expand else E_mask
        r = register_sep(F_big); w_cache[E_mask] = r; return r

    stats = {"nodes": 0, "W": 0, "C": 0, "X": 0, "B": 0, "max_w_pruned": 0, "max_depth": 0, "aborted": False, "counterex": None}

    def rec(I_w, U, E_m, H_grp, depth):
        if stats["aborted"] or stats["counterex"] is not None:
            return None
        stats["nodes"] += 1
        if depth > stats["max_depth"]:
            stats["max_depth"] = depth
        if stats["nodes"] > node_limit or time.time() > deadline:
            stats["aborted"] = True
            return None

        if I_w >= tau_num:
            glist_ce = [g for g in range(ngen) if (E_m >> g) & 1]
            in_w_flag = False
            gw_last = None
            for _rd in range(25):
                f_ce, gw_ce, d_ce = solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm, glist_ce, nl)
                if not f_ce:
                    h_ce = register_sep(expand_sep_mask(E_m, d_ce))
                    w_cache[E_m] = h_ce
                    stats["C"] += 1
                    return ["C", h_ce[0], h_ce[1]]
                if gw_ce is None:
                    break
                gw_last = gw_ce
                if add_sep_cuts(gw_ce, max_add=5, push_orbit=True) == 0:
                    in_w_flag = bool(E.check_in_W(MC, gw_ce, tol=1e-9)[0])
                    break
            dI = float(np.linalg.norm(gw_last - np.eye(3)/3.0, "fro")) if gw_last is not None else -1.0
            print(f"    [CE LEAF] I_w={I_w} |E|={len(glist_ce)} in_W={in_w_flag} dI={dI:.5f} cuts={len(cut_list)}", flush=True)
            stats["counterex"] = (E_m, I_w, in_w_flag)
            return None

        ub = I_w + mu_mask(U)
        if ub < tau_num:
            stats["W"] += 1
            if ub > stats["max_w_pruned"]:
                stats["max_w_pruned"] = ub
            return ["W"]

        # Partition U into H_grp-orbits; two-pass forced exclude (cached seps first to minimize distinct seps!)
        raw_orbs = []
        seen_u = 0; tmp = U
        while tmp:
            lb = tmp & -tmp; q0 = lb.bit_length() - 1; tmp ^= lb
            if (seen_u >> q0) & 1:
                continue
            om = 0; osz = 0
            for gi in H_grp:
                q2 = q_perm[gi][q0]
                if not ((om >> q2) & 1):
                    om |= 1 << q2; osz += 1
            seen_u |= om
            ne = E_m & q_gm[q0]
            raw_orbs.append((ne.bit_count(), -q_wts[q0], -osz, q0, om, ne))

        raw_orbs.sort()
        excl_steps = []
        rem_U = U
        rem_orbs = []
        # Pass 1: cached separators ONLY (reuses existing separators without creating new ones!)
        for item in raw_orbs:
            _, _, _, q0, om, ne = item
            ch = find_cached_sep(ne)
            if ch is not None:
                rem_U &= ~om
                excl_steps.append((q0, ch[0], ch[1]))
                if I_w + mu_mask(rem_U) < tau_num:
                    stats["W"] += 1
                    ub2 = I_w + mu_mask(rem_U)
                    if ub2 > stats["max_w_pruned"]:
                        stats["max_w_pruned"] = ub2
                    node = ["W"]
                    for eq, esid, esym in reversed(excl_steps):
                        stats["X"] += 1; stats["nodes"] += 1
                        node = ["X", eq, esid, esym, node]
                    return node
            else:
                rem_orbs.append(item)

        # Pass 2: active infeasibility check on remaining orbits (smallest |E| first!)
        live_orbs = []
        for item in rem_orbs:
            _, _, _, q0, om, ne = item
            fh = is_cone_infeas(ne, expand=True)
            if fh is not None:
                rem_U &= ~om
                excl_steps.append((q0, fh[0], fh[1]))
                if I_w + mu_mask(rem_U) < tau_num:
                    stats["W"] += 1
                    ub2 = I_w + mu_mask(rem_U)
                    if ub2 > stats["max_w_pruned"]:
                        stats["max_w_pruned"] = ub2
                    node = ["W"]
                    for eq, esid, esym in reversed(excl_steps):
                        stats["X"] += 1; stats["nodes"] += 1
                        node = ["X", eq, esid, esym, node]
                    return node
            else:
                live_orbs.append(item)

        if not live_orbs:
            stats["W"] += 1
            if I_w > stats["max_w_pruned"]:
                stats["max_w_pruned"] = I_w
            node = ["W"]
            for eq, esid, esym in reversed(excl_steps):
                stats["X"] += 1; stats["nodes"] += 1
                node = ["X", eq, esid, esym, node]
            return node

        # Branch on orbit rep with smallest |E(I u {q0})|
        _, _, _, q0, om, ne = live_orbs[0]
        stab = tuple(gi for gi in H_grp if q_perm[gi][q0] == q0)
        assert len(stab) * om.bit_count() == len(H_grp)
        stats["B"] += 1
        left = rec(I_w + q_wts[q0], rem_U & ~(1 << q0), ne, stab, depth + 1)
        if left is None:
            return None
        right = rec(I_w, rem_U & ~om, E_m, H_grp, depth + 1)
        if right is None:
            return None
        node = ["B", q0, left, right]
        for eq, esid, esym in reversed(excl_steps):
            stats["X"] += 1; stats["nodes"] += 1
            node = ["X", eq, esid, esym, node]
        return node

    tree = rec(0, all_q, all_g, tuple(range(ng)), 0)
    if tree is not None:
        # Post-hoc greedy set-cover compaction of separators over all C/X sites!
        sites = []  # list of (node_ref, idx_sid, idx_sym, E_req)
        def collect(nd, E_m):
            tg = nd[0]
            if tg == "W": return
            if tg == "C":
                sites.append((nd, 1, 2, E_m)); return
            if tg == "X":
                sites.append((nd, 2, 3, E_m & q_gm[nd[1]]))
                collect(nd[4], E_m); return
            if tg == "B":
                q0 = nd[1]
                collect(nd[2], E_m & q_gm[q0])
                collect(nd[3], E_m)
        collect(tree, all_g)
        uniq_e = sorted({em for _, _, _, em in sites})
        e_to_i = {em: i for i, em in enumerate(uniq_e)}
        cov_by_sid = {}
        hit_sym = {}
        for im, sid, sym in sep_imgs:
            for ei, em in enumerate(uniq_e):
                if (em & ~im) == 0:
                    cov_by_sid.setdefault(sid, set()).add(ei)
                    hit_sym.setdefault((sid, ei), sym)
        uncov = set(range(len(uniq_e)))
        chosen_sids = []
        assign = {}
        while uncov:
            best_sid = max(cov_by_sid, key=lambda s: len(cov_by_sid[s] & uncov))
            got = cov_by_sid[best_sid] & uncov
            assert got
            chosen_sids.append(best_sid)
            for ei in got:
                assign[ei] = (best_sid, hit_sym[(best_sid, ei)])
            uncov -= got
        for nd, i_s, i_g, em in sites:
            ns, ngi = assign[e_to_i[em]]
            nd[i_s] = ns; nd[i_g] = ngi
        print(f"  [Compact] sites={len(sites)} uniq_E={len(uniq_e)} seps {len(sep_masks)} -> {len(chosen_sids)}", flush=True)
        # Tighten each chosen sep F_mask to exact union of pulled-back E_req (maximizes rounding margin & shrinks cert!)
        req_mask = {s: 0 for s in chosen_sids}
        for ei, (s, sym) in assign.items():
            igp = g_gperms[inv_g[sym]]
            req_mask[s] |= apply_g_mask(igp, uniq_e[ei], ngen)
        for s in chosen_sids:
            assert (req_mask[s] & ~sep_masks[s]) == 0
            sep_masks[s] = req_mask[s]

    print(f"  [Word-B&B DONE] ok={tree is not None} stats={stats} seps={len(sep_masks)} cuts={len(cut_list)} ({time.time()-t0:.2f}s)", flush=True)
    return tree, stats, sep_masks, cut_list


_CERT_CTX = {}


def _init_cert_worker(ctx):
    global _CERT_CTX
    _CERT_CTX = ctx


def _cert_one_sep(args):
    sid, fmask = args
    ctx = _CERT_CTX
    nl = ctx["nl"]; ngen = ctx["ngen"]
    Lvec = ctx["Lvec"]; Pmat = ctx["Pmat"]
    lines_q = ctx["lines_q"]; planes_q = ctx["planes_q"]
    cut_h9 = ctx["cut_h9"]; cut_norms = ctx["cut_norms"]; cut_r9_norm = ctx["cut_r9_norm"]
    glist = [g for g in range(ngen) if (fmask >> g) & 1]
    if not glist:
        return (sid, [], [-1, -1, -1, 0, 0, 0, 0, 0, 0], [])
    feas, _, dual = solve_cone_meets_poly(Lvec, Pmat, cut_r9_norm, glist, nl)
    if feas or dual is None:
        return (sid, None, None, None)
    hr, lam = dual
    H_f = E.hmat9(hr)
    nz = [(ci, float(lam[ci]) / cut_norms[ci]) for ci in range(len(lam)) if lam[ci] > 1e-11]
    Mf = -H_f
    for ci, lv in nz:
        Mf = Mf - lv * h9_to_np(cut_h9[ci])
    lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.conj().T))[0])
    if lmin <= 1e-10:
        return (sid, None, None, None)
    Hn = H_f / lmin
    nzn = [(ci, lv / lmin) for ci, lv in nz]
    err_est = sum(max(abs(x) for x in cut_h9[ci]) for ci, _ in nzn)
    scales = [sc for sc in (64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304,
                            16777216, 67108864, 268435456, 1073741824, 4294967296)
              if sc >= max(64, int(err_est * 0.5)) // 4]
    if not scales:
        scales = [268435456, 1073741824, 4294967296]
    for sc in scales:
        hi = repair_h9_gens(np_to_h9(Hn, sc), glist, lines_q, planes_q, nl)
        if hi is None:
            continue
        M = [-x for x in hi]
        comb = []
        for ci, lv in nzn:
            wt = int(round(lv * sc))
            if wt > 0:
                comb.append([ci, wt])
                ch = cut_h9[ci]
                for k in range(9): M[k] -= wt * ch[k]
        if is_pd_h9(M):
            # Joint GCD reduction
            g = 0
            for x in hi: g = math.gcd(g, abs(x))
            for _, wt in comb: g = math.gcd(g, wt)
            if g > 1:
                hi = [x // g for x in hi]
                comb = [[ci, wt // g] for ci, wt in comb]
            return (sid, glist, hi, comb)
    return (sid, None, None, None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    t0 = time.time()
    print("=== Building exact Z[sqrt(-3)] orbital fractional cert for mubf6_75_m7 ===", flush=True)
    geom = build_mubf6_exact_geom()
    MC, cuts, wits = build_tight_cuts_z3(geom, n_dirs=60, seed=77)

    # Build G_36 word-orbit table (69 orbits) for automatic union-LP CEGAR if needed!
    ng = geom["ng"]; nw = len(geom["words"]); g_wp = geom["g_wperms"]; gen_inc = geom["gen_inc"]
    seen_o = set(); w_orbs = []; w2o = [0] * nw
    for wi in range(nw):
        if wi in seen_o: continue
        o = sorted({g_wp[gi][wi] for gi in range(ng)})
        oi = len(w_orbs)
        for x in o: w2o[x] = oi
        seen_o.update(o); w_orbs.append(o)
    n_o = len(w_orbs); osz_arr = np.array([len(o) for o in w_orbs], dtype=float)
    w_rm_all = [sum(1 << (3*x + w[x]) for x in range(7)) for w in geom["words"]]

    # Seed candidates from G_36-symmetric union-LP (oi=20 + oi=30 gave union_LP = 99/14 = 7.07143!)
    # Try sharpest exact fraction first (1orb_30 36/5=7.2, 2orb 8:3 99/14=7.071, 2orb 2:1 27/4=6.75, 2orb 2:1 108/17=6.353)!
    candidates = [
        ("1orb_30_tau6",         [([0,0,0,1,2,0,2], 1)], 6),                         # 36 / 5 = 7.200 > 6
        ("2orb_20_30_2_1_tau16", [([0,0,0,1,1,0,1], 2), ([0,0,0,1,2,0,2], 1)], 16),  # 108 / 15 = 36/5 = 7.200 > 6
        ("2orb_20_30_2_1_tau17", [([0,0,0,1,1,0,1], 2), ([0,0,0,1,2,0,2], 1)], 17),  # 108 / 16 = 27/4 = 6.750 > 6
        ("2orb_20_30_2_1_tau18", [([0,0,0,1,1,0,1], 2), ([0,0,0,1,2,0,2], 1)], 18),  # 108 / 17 = 6.353 > 6 (PROVED 4.9s!)
        ("2orb_20_30_8_3_tau66", [([0,0,0,1,1,0,1], 8), ([0,0,0,1,2,0,2], 3)], 66),  # 396 / 65 = 6.092 > 6 (PROVED 4.3s!)
    ]
    from scipy.optimize import linprog
    cegar_cols = []
    cegar_seen = set()
    def add_cegar_mask(emask):
        gs = [g for g in range(geom["ngen"]) if (emask >> g) & 1]
        cnt = np.zeros(n_o, dtype=float)
        for wi in range(nw):
            rm = w_rm_all[wi]
            if all(gen_inc[g] & rm for g in gs):
                cnt[w2o[wi]] += 1.0
        key = tuple(int(v) for v in cnt)
        if key not in cegar_seen and cnt.sum() > 0:
            cegar_seen.add(key); cegar_cols.append(cnt / osz_arr)
    for oi in range(n_o):
        v = np.zeros(n_o); v[oi] = 1.0 / osz_arr[oi]; cegar_cols.append(v)
    for gs0 in (
        [0,6,12,15,43,46,48,65,90,92,99],
        [0,6,12,15,36,39,43,44,46,48,65,76,90,92,99],
        [0,2,15,43,48,65,99],
    ):
        add_cegar_mask(sum(1 << g for g in gs0))

    chosen = None
    tried_seeds = set()
    for cname, seeds, tau in candidates:
        tried_seeds.add(tuple((tuple(sw), wt) for sw, wt in seeds))
        print(f"\n--- Trying candidate {cname} (tau={tau}) ---", flush=True)
        tree, stats, sep_masks, cut_list = run_orbital_bnb(
            geom, MC, cuts, wits, seeds, tau, node_limit=250000, time_limit=180.0,
        )
        cuts = cut_list  # keep newly discovered cuts!
        if tree is not None:
            chosen = (cname, seeds, tau, tree, stats, sep_masks, cut_list)
            break
        if stats["counterex"] is not None:
            add_cegar_mask(stats["counterex"][0])

    # Automatic G_36-orbit CEGAR rounds if none of the initial 2-orbit candidates closed!
    if chosen is None:
        # Also add I_3/3 projective & greedy cols so the LP knows I_3/3 constraints immediately!
        import povm_core_r8 as PC
        co0 = E.FastCone(MC, G=np.eye(3, dtype=complex)/3.0, tol=1e-9, force_complex=True)
        m2w = [geom["w_map"][tuple(MC.rep_word(i))] for i in range(MC.nw)]
        cg0 = PC.run_cg_rigorous(MC, co0, seed_proj=True, seed_greedy=60, stop_lb=7.4, seconds=8.0, max_iter=50, node_budget=8000, multi_col=6, return_cols=True)
        for wm in cg0["cols"]:
            cnt = np.zeros(n_o, dtype=float)
            x = wm
            while x:
                lb = x & -x; cnt[w2o[m2w[lb.bit_length()-1]]] += 1.0; x ^= lb
            key = tuple(int(v) for v in cnt)
            if key not in cegar_seen and cnt.sum() > 0:
                cegar_seen.add(key); cegar_cols.append(cnt / osz_arr)
        for cr in range(12):
            A = np.column_stack(cegar_cols)
            res = linprog(np.ones(len(cegar_cols)), A_ub=-A, b_ub=-np.ones(n_o), bounds=(0, None), method="highs")
            lp_v = float(res.fun)
            nu = np.maximum(-res.ineqlin.marginals, 0.0)
            mu_o = nu / osz_arr
            mx_m = float(np.max(mu_o))
            print(f"\n=== [CEGAR round {cr}] cols={len(cegar_cols)} LP={lp_v:.5f} nz={int((nu>1e-6).sum())} ===", flush=True)
            if lp_v <= 6.0001 or mx_m <= 0:
                print(f"  Union LP dropped to {lp_v:.5f} <= 6 — need state-split Voronoi!", flush=True)
                break
            # Find smallest integer scale where max column overlap < W_tot / 6 strictly!
            sel_seeds = None; sel_tau = None
            for sc in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 48):
                wts = np.rint(mu_o / mx_m * sc).astype(int)
                nz_idx = [oi for oi in range(n_o) if wts[oi] > 0]
                if not nz_idx: continue
                g_all = 0
                for oi in nz_idx: g_all = math.gcd(g_all, int(wts[oi]))
                wts_r = {oi: int(wts[oi]) // g_all for oi in nz_idx}
                w_tot_c = sum(int(osz_arr[oi]) * w for oi, w in wts_r.items())
                tau_c = (w_tot_c - 1) // 6 + 1  # largest tau with 6*(tau-1) < w_tot_c
                # Check all existing cegar_cols have exact weight < tau_c!
                wvec = np.array([int(osz_arr[oi]) * wts_r.get(oi, 0) for oi in range(n_o)], dtype=float)
                mx_ov = float(np.max(A.T @ wvec))
                if mx_ov < tau_c - 1e-6:
                    cand_s = [(list(geom["words"][w_orbs[oi][0]]), wts_r[oi]) for oi in nz_idx]
                    key_s = tuple((tuple(sw), wt) for sw, wt in cand_s)
                    if key_s not in tried_seeds:
                        sel_seeds = cand_s; sel_tau = tau_c; tried_seeds.add(key_s)
                        print(f"  Rounded scale={sc}: |orbs|={len(nz_idx)} W_tot={w_tot_c} tau={tau_c} max_known_ov={mx_ov:.1f} seeds={cand_s}", flush=True)
                        break
            if sel_seeds is None:
                print("  Could not round dual to fresh integer weighting!", flush=True)
                break
            cname = f"cegar_r{cr}_o{len(sel_seeds)}_tau{sel_tau}"
            tree, stats, sep_masks, cut_list = run_orbital_bnb(
                geom, MC, cuts, wits, sel_seeds, sel_tau, node_limit=250000, time_limit=150.0,
            )
            cuts = cut_list
            if tree is not None:
                chosen = (cname, sel_seeds, sel_tau, tree, stats, sep_masks, cut_list)
                break
            if stats["counterex"] is not None:
                add_cegar_mask(stats["counterex"][0])
            else:
                print("  CEGAR round aborted (budget), stopping.", flush=True)
                break

    if chosen is None:
        print("NO candidate closed within budget!", flush=True)
        sys.exit(1)

    cname, seeds, tau, tree, stats, sep_masks, cut_list = chosen
    # Collect ONLY referenced separator IDs
    used_s = set()
    stk = [tree]
    while stk:
        nd = stk.pop()
        tg = nd[0]
        if tg == "C": used_s.add(nd[1])
        elif tg == "X": used_s.add(nd[2]); stk.append(nd[4])
        elif tg == "B": stk.append(nd[2]); stk.append(nd[3])
    used_sl = sorted(used_s)
    print(f"\n=== Exact Z[sqrt(-3)] certification of {len(used_sl)} referenced separators on {args.procs} cores ===", flush=True)

    cut_h9 = [h for _, h in cut_list]
    cut_norms = [max(float(np.max(np.abs(h9_to_r9(h)))), 1.0) for h in cut_h9]
    cut_r9_norm = np.array([h9_to_r9(h) / nrm for h, nrm in zip(cut_h9, cut_norms)], dtype=float)
    ctx = {
        "nl": geom["nl"], "ngen": geom["ngen"], "Lvec": geom["Lvec"], "Pmat": geom["Pmat"],
        "lines_q": geom["lines_q"], "planes_q": geom["planes_q"],
        "cut_h9": cut_h9, "cut_norms": cut_norms, "cut_r9_norm": cut_r9_norm,
    }
    cert_seps = {}
    fails = []
    with ProcessPoolExecutor(max_workers=args.procs, initializer=_init_cert_worker, initargs=(ctx,)) as ex:
        for sid, glist, hi, comb in ex.map(_cert_one_sep, [(s, sep_masks[s]) for s in used_sl], chunksize=4):
            if hi is None:
                fails.append(sid)
            else:
                cert_seps[sid] = (glist, hi, comb)
    print(f"  Certified {len(cert_seps)}/{len(used_sl)} separators (fails={len(fails)})", flush=True)
    assert not fails, f"Failed to round {len(fails)} separators: {fails[:10]}"

    # Compact separator indices & word_cuts indices!
    smap = {old: new for new, old in enumerate(used_sl)}
    used_c = sorted({ci for old in used_sl for ci, _ in cert_seps[old][2]})
    cmap = {old: new for new, old in enumerate(used_c)}

    seps_out = [
        {
            "gens": cert_seps[old][0],
            "h9": cert_seps[old][1],
            "comb": [[cmap[ci], wt] for ci, wt in cert_seps[old][2]],
        }
        for old in used_sl
    ]
    cuts_out = [[list(geom["words"][cut_list[ci][0]]), cut_list[ci][1]] for ci in used_c]

    def remap(nd):
        tg = nd[0]
        if tg == "W": return ["W"]
        if tg == "C": return ["C", smap[nd[1]], nd[2]]
        if tg == "X": return ["X", nd[1], smap[nd[2]], nd[3], remap(nd[4])]
        return ["B", nd[1], remap(nd[2]), remap(nd[3])]

    tree_out = remap(tree)
    w_tot = sum(wt * len({geom["g_wperms"][gi][geom["w_map"][tuple(sw)]] for gi in range(geom["ng"])}) for sw, wt in seeds)
    assert 6 * (tau - 1) < w_tot

    max_bits = 0
    for _, h in cuts_out:
        for x in h: max_bits = max(max_bits, abs(x).bit_length())
    for sp_o in seps_out:
        for x in sp_o["h9"]: max_bits = max(max_bits, abs(x).bit_length())
        for _, wt in sp_o["comb"]: max_bits = max(max_bits, abs(wt).bit_length())

    w1_z3_sha = hashlib.sha256(W1_Z3_PATH.read_bytes()).hexdigest()
    cert = {
        "kind": "mubf6_75_orbital_frac_zsqrt3_r8w2",
        "config_name": "mubF6_s6:000|001|002|004|010|013",
        "e57_bases": geom["bt"],
        "m": 7,
        "k_excluded": 6,
        "group_order": geom["ng"],
        "orbit_seeds": [[list(sw), int(wt)] for sw, wt in seeds],
        "total_weight_num": w_tot,
        "tau_num": int(tau),
        "max_single_bob_num": int(stats["max_w_pruned"]),
        "pinned_wave1_z3_relpath": "round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz",
        "pinned_wave1_z3_sha256": w1_z3_sha,
        "word_cuts": cuts_out,
        "separators": seps_out,
        "tree": tree_out,
    }
    op = M6 / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz"
    buf = gzip.compress(json.dumps(cert, separators=(",", ":")).encode("utf-8"), compresslevel=9)
    op.write_bytes(buf)
    fcov_frac = Fraction(w_tot, stats["max_w_pruned"])
    print(f"WROTE {op.name}: {len(buf):,} B | candidate={cname} | W_tot={w_tot} tau={tau} "
          f"max_w_pruned={stats['max_w_pruned']} => f_cov >= {fcov_frac} ({float(fcov_frac):.5f}) > 6 | "
          f"seps={len(seps_out)} cuts={len(cuts_out)} nodes={stats['nodes']} max_bits={max_bits} "
          f"({time.time()-t0:.2f}s)", flush=True)

    meta = {
        "cert_file": op.name, "gz_bytes": len(buf), "candidate": cname,
        "e57_bases": geom["bt"], "m": 7, "k_excluded": 6, "group_order": geom["ng"],
        "nr": 21, "nl": 111, "ngen": 132,
        "orbit_seeds": cert["orbit_seeds"],
        "total_weight_num": w_tot, "tau_num": int(tau),
        "max_single_bob_num": int(stats["max_w_pruned"]),
        "fcov_lb_exact_fraction": f"{fcov_frac.numerator}/{fcov_frac.denominator}",
        "fcov_lb_float": round(float(fcov_frac), 6),
        "n_word_cuts": len(cuts_out), "n_unique_cut_words": len({tuple(w) for w, _ in cuts_out}),
        "n_separators": len(seps_out),
        "tree_stats": {k: v for k, v in stats.items() if k not in ("aborted", "counterex")},
        "max_int_bits": max_bits,
        "pinned_wave1_z3_sha256": w1_z3_sha,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (M6 / "results" / "mubf6_75_build_r8w2.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
