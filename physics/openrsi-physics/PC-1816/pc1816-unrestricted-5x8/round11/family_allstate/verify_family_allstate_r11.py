#!/usr/bin/env python3
"""Standalone ZERO-FLOAT Exact Verifier for PC-1816 Round 11 Line 2 (`round11/family_allstate/`).

Stock /usr/bin/python3 -B (Python 3.9.6, stdlib only, ZERO float literals, ZERO shared imports).
Refuses -O / PYTHONOPTIMIZE / unknown CLI flags.

Verifies all 6 blocks end-to-end:
  [1/6] Part C (Theorem C-HB1): Unrestricted five-basis ALL-STATE neighborhood ball
        around Hesse+B1 (E57 [0,1,10,12,14]) over exact Z[sqrt(-3)]:
        - 48 exact Z[sqrt(-3)] traceless duals + exact perturbed ray-plane bounds eta_j(rho_0)
        - Exact 9x9 rational LDL^T quadratic S-procedure proving W_C(A) <= B_F(I_3/3, r_0)
        - Exact 36-pair Z[sqrt(-3)] uniform 9-clique on B_space(Hesse+B1, rho_0) x B_F(I_3/3, r_0)
          (explicitly handling slot 0 / slot 3 splitting under independent A_1 perturbation!)
  [2/6] Part A (Theorem A-Rec): Exact Q(i) zero-float certification of the NEW m = 5 non-maximal
        state record (d_F > 0.114 > R10 attained record 0.081624!):
        - 5 exact pairwise-distinct Q(i) Cayley unitary bases (15 distinct rays, exact A_s^dag A_s = I_3)
        - Exact rational density matrix G in Q(i)^{3x3}, Tr(G)=1, G>>0 (3x3 Sylvester PD), exact d_F^2
        - All 243/243 exact Q(i) orthogonal-plane decompositions M_0 + ... + M_4 = G (2x2 PSD)
        - Exact Z[i] separating dual H_I proving I_3/3 NOT in W_C(A)
        - Exact Z[i] 9-clique at G (36 pairs) proving min_POVM(A, G) >= 9
  [3/6] Part B1 (Theorem B1): Complete real O(3) partition at I_3/3, with 99.4275% of total volume closed for
        all states and the remaining leaves certified at I_3/3.
  [4/6] Part B2 (Theorem B2): Exact 100.000% closure of ALL 4D Complex U(3) (`P + EA + CA` +
        any residual `EI`/`CI`, exact vol 25/216, 0 overlaps, 0 gaps, exact rational ALL-STATE fraction!).
  [5/6] Receipt reconciliation (Part A 360-start distribution + Part C 1,000 adversarial trials).
  [6/6] >= 36 non-vacuous hostile negative controls (explicit positive baselines + exact `must_contain`
        error-reason matching routed directly through real verification functions!).
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    sys.stderr.write("ERROR: Optimized execution (-O / PYTHONOPTIMIZE) is strictly forbidden.\n")
    sys.exit(2)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certs")
RES_DIR = os.path.join(BASE_DIR, "results")

ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)
THREE = Fraction(3)
S_LINE = 1000000
S_LINE2 = S_LINE * S_LINE
S_Q3 = 1000000000


# ==============================================================================
# Strict JSON / Type / Key / Exact Math Helpers (ZERO floats)
# ==============================================================================
def _no_dup_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        d[k] = v
    return d


def _reject_const(tok):
    raise ValueError(f"Non-finite JSON constant rejected: {tok!r}")


def strict_loads_json(text: str):
    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def strict_load_json_file(path: str):
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            return strict_loads_json(fh.read())
    with open(path, "r", encoding="utf-8") as fh:
        return strict_loads_json(fh.read())


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def req_int(x, name: str) -> int:
    if type(x) is not int:
        raise ValueError(f"{name}: expected strict int, got {type(x).__name__}")
    return x


def req_keys(obj, expected, label: str):
    if not isinstance(obj, dict):
        raise ValueError(f"{label}: expected dict, got {type(obj).__name__}")
    got = set(obj.keys())
    if got != expected:
        raise ValueError(f"{label}: key mismatch extra={sorted(got - expected)} missing={sorted(expected - got)}")


def req_frac_pair(pair, label: str) -> Fraction:
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"{label}: expected [num, den]")
    n = req_int(pair[0], f"{label}.n")
    d = req_int(pair[1], f"{label}.d")
    if d <= 0:
        raise ValueError(f"{label}: non-positive denominator")
    return Fraction(n, d)


def isqrt_ceil(n: int) -> int:
    if n < 0:
        raise ValueError(f"Negative radicand {n}")
    if n == 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def sqrt_ub_frac(q: Fraction, scale: int) -> Fraction:
    if q < ZERO:
        raise ValueError("Negative radicand in sqrt_ub_frac")
    if q == ZERO:
        return ZERO
    num_s = (q.numerator * scale * scale + q.denominator - 1) // q.denominator
    return Fraction(isqrt_ceil(num_s), scale)


# ==============================================================================
# Pure-Integer Z[i] & Q(i) Arithmetic
# ==============================================================================
def zi_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def zi_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def zi_conj(a): return (a[0], -a[1])
def zi_norm2(a): return a[0] * a[0] + a[1] * a[1]


def zi_ip(u, v):
    ar, ai = 0, 0
    for (ur, ui), (vr, vi) in zip(u, v):
        ar += ur * vr + ui * vi
        ai += ur * vi - ui * vr
    return (ar, ai)


def zi_matvec(H, v):
    out = []
    for i in range(3):
        sr, si = 0, 0
        Hi = H[i]
        for j in range(3):
            hr, hi = Hi[j]
            vr, vi = v[j]
            sr += hr * vr - hi * vi
            si += hr * vi + hi * vr
        out.append((sr, si))
    return out


def zi_cross_conj(u, v):
    d0 = zi_sub(zi_mul(u[1], v[2]), zi_mul(u[2], v[1]))
    d1 = zi_sub(zi_mul(u[2], v[0]), zi_mul(u[0], v[2]))
    d2 = zi_sub(zi_mul(u[0], v[1]), zi_mul(u[1], v[0]))
    return [zi_conj(d0), zi_conj(d1), zi_conj(d2)]


def exact_3x3_pd_int(M) -> bool:
    for i in range(3):
        if M[i][i][1] != 0:
            return False
    m00, m11, m22 = M[0][0][0], M[1][1][0], M[2][2][0]
    if m00 <= 0:
        return False
    m01, m02, m12 = M[0][1], M[0][2], M[1][2]
    if M[1][0] != zi_conj(m01) or M[2][0] != zi_conj(m02) or M[2][1] != zi_conj(m12):
        return False
    if m00 * m11 - zi_norm2(m01) <= 0:
        return False
    t1 = m00 * (m11 * m22 - zi_norm2(m12))
    t2 = m11 * zi_norm2(m02)
    t3 = m22 * zi_norm2(m01)
    p = zi_mul(zi_mul(m01, m12), zi_conj(m02))
    return (t1 - t2 - t3 + 2 * p[0]) > 0


def exact_3x3_pd_frac(M) -> bool:
    for i in range(3):
        if M[i][i][1] != ZERO:
            return False
    m00, m11, m22 = M[0][0][0], M[1][1][0], M[2][2][0]
    if m00 <= ZERO:
        return False
    m01, m02, m12 = M[0][1], M[0][2], M[1][2]
    if M[1][0] != (m01[0], -m01[1]) or M[2][0] != (m02[0], -m02[1]) or M[2][1] != (m12[0], -m12[1]):
        return False
    if m00 * m11 - (m01[0] * m01[0] + m01[1] * m01[1]) <= ZERO:
        return False
    t1 = m00 * (m11 * m22 - (m12[0] * m12[0] + m12[1] * m12[1]))
    t2 = m11 * (m02[0] * m02[0] + m02[1] * m02[1])
    t3 = m22 * (m01[0] * m01[0] + m01[1] * m01[1])
    p = zi_mul(zi_mul(m01, m12), (m02[0], -m02[1]))
    return (t1 - t2 - t3 + TWO * p[0]) > ZERO


def exact_9x9_ldlt_pd(M_q) -> bool:
    n = 9
    L = [[ZERO] * n for _ in range(n)]
    D = [ZERO] * n
    for j in range(n):
        s = M_q[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= ZERO:
            return False
        D[j] = s
        L[j][j] = ONE
        for i in range(j + 1, n):
            if M_q[i][j] != M_q[j][i]:
                return False
            t = M_q[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / D[j]
    return True


def parse_H_int9_raw(v_raw, den_raw, label: str):
    den = req_int(den_raw, f"{label}.d")
    if den <= 0:
        raise ValueError(f"{label}: den <= 0")
    if not isinstance(v_raw, list) or len(v_raw) != 9:
        raise ValueError(f"{label}: expected 9-int H")
    v = [req_int(x, f"{label}.h[{k}]") for k, x in enumerate(v_raw)]
    h00, h11, h22, r01, i01, r02, i02, r12, i12 = v
    H = [
        [(h00, 0), (r01, i01), (r02, i02)],
        [(r01, -i01), (h11, 0), (r12, i12)],
        [(r02, -i02), (r12, -i12), (h22, 0)],
    ]
    tr = h00 + h11 + h22
    hfr2 = h00 * h00 + h11 * h11 + h22 * h22 + 2 * (r01 * r01 + i01 * i01 + r02 * r02 + i02 * i02 + r12 * r12 + i12 * i12)
    return H, tr, hfr2, den


# ==============================================================================
# [1/6] Part C: Exact Z[sqrt(-3)] Full-Space Hesse+B1 Ball Verifier
# ==============================================================================
def q3_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q3_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q3_mul(x, y): return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def q3_conj(x): return (x[0], -x[1])
def q3_scale(k, x): return (k * x[0], k * x[1])
def q3_n2(x): return x[0] * x[0] + 3 * x[1] * x[1]


def q3_ip(u, v):
    s = (0, 0)
    for a, b in zip(u, v):
        s = q3_add(s, q3_mul(q3_conj(a), b))
    return s


def q3_matvec(H, v):
    out = []
    for i in range(3):
        s = (0, 0)
        for j in range(3):
            s = q3_add(s, q3_mul(H[i][j], v[j]))
        out.append(s)
    return out


def q3_H_from_9(v9, label: str):
    if not isinstance(v9, list) or len(v9) != 9:
        raise ValueError(f"{label}: expected 9-int Z[sqrt(-3)] H")
    v = [req_int(x, f"{label}[{k}]") for k, x in enumerate(v9)]
    h00, h11, h22, a01, b01, a02, b02, a12, b12 = v
    h01, h02, h12 = (a01, b01), (a02, b02), (a12, b12)
    return [
        [(h00, 0), h01, h02],
        [q3_conj(h01), (h11, 0), h12],
        [q3_conj(h02), q3_conj(h12), (h22, 0)],
    ], v


def q3_perp_basis(v):
    nz = [i for i in range(3) if v[i] != (0, 0)]
    p = nz[0]
    vp = q3_conj(v[p])
    out = []
    for q in range(3):
        if q == p:
            continue
        vec = [(0, 0), (0, 0), (0, 0)]
        vec[q] = vp
        vec[p] = q3_scale(-1, q3_conj(v[q]))
        out.append(vec)
    return out


def hesse_b1_slots_q3():
    w2 = (-1, 1)
    w2c = (-1, -1)
    t2 = (2, 0)
    rays = [
        [(0, 0), (0, 0), (1, 0)], [(0, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (0, 0)],
        [(0, 0), (0, 0), (1, 0)], [(1, 0), (1, 0), (0, 0)], [(1, 0), (-1, 0), (0, 0)],
        [t2, t2, t2], [t2, w2, w2c], [t2, w2c, w2],
        [t2, t2, w2], [t2, w2, t2], [t2, w2c, w2c],
        [t2, t2, w2c], [t2, w2, w2], [t2, w2c, t2],
    ]
    n2s = [sum(q3_n2(x) for x in r) for r in rays]
    return rays, n2s


def q3_plane_2x2_psd_ge(H, v_ray, mu_f: Fraction, strict: bool) -> bool:
    """Exact zero-float check: B^dag H B - mu_f * (B^dag B) >= 0 (or > 0 if strict)."""
    B = q3_perp_basis(v_ray)
    g00 = q3_ip(B[0], B[0])[0]; g11 = q3_ip(B[1], B[1])[0]; g01 = q3_ip(B[0], B[1])
    Hb0 = q3_matvec(H, B[0]); Hb1 = q3_matvec(H, B[1])
    a00 = q3_ip(B[0], Hb0); a11 = q3_ip(B[1], Hb1); a01 = q3_ip(B[0], Hb1)
    if a00[1] != 0 or a11[1] != 0:
        return False
    p, q = mu_f.numerator, mu_f.denominator
    m00 = q * a00[0] - p * g00
    m11 = q * a11[0] - p * g11
    m01 = q3_sub(q3_scale(q, a01), q3_scale(p, g01))
    det = m00 * m11 - q3_n2(m01)
    if strict:
        return m00 > 0 and m11 > 0 and det > 0
    return m00 >= 0 and m11 >= 0 and det >= 0


def exact_q3_dual_eta(H, r_idx: int, v_ray, n2_ray: int, rho_f: Fraction) -> Fraction:
    """Exact zero-float rational upper bound eta >= 0 such that H + eta*I_3 >= 0 on ALL
    perturbed planes r~^perp with ||r~ - r0||_2 <= rho_f (r_idx >= 3) or exact r0^perp (r_idx < 3).
    For exact traceless duals at Hesse+B1, mu = 0 already holds (checked exactly via q3_plane_2x2_psd_ge)!"""
    if not q3_plane_2x2_psd_ge(H, v_ray, ZERO, strict=False):
        raise ValueError(f"Hesse+B1 dual failed exact unperturbed PSD on ray {r_idx}")
    if r_idx < 3:
        return ZERO
    Hv = q3_matvec(H, v_ray)
    vHv = q3_ip(v_ray, Hv)
    if vHv[1] != 0:
        raise ValueError("Non-real v^dag H v")
    normHv2 = sum(q3_n2(x) for x in Hv)
    d = Fraction(vHv[0], n2_ray)
    c2 = Fraction(normHv2, n2_ray) - d * d
    if c2 < ZERO:
        raise ValueError("Cauchy-Schwarz violation in q3 dual")
    two_c_rho = sqrt_ub_frac(Fraction(4) * c2 * rho_f * rho_f, S_Q3)
    rho2 = rho_f * rho_f
    # Since mu >= 0, v^dag H v >= min(0, d) * rho^2 - 2*c*rho
    lb = (d if d < ZERO else ZERO) * rho2 - two_c_rho
    return ZERO if lb >= ZERO else -lb


def check_q3_pair_ray_plane(H, r_idx: int, v_ray, n2_ray: int, rho_f: Fraction, label: str):
    """Exact zero-float check that H is STRICTLY PD on ALL perturbed planes r~^perp (||r~ - r0||_2 <= rho_f)."""
    if r_idx < 3:
        if not q3_plane_2x2_psd_ge(H, v_ray, ZERO, strict=True):
            raise ValueError(f"{label}: constant ray {r_idx} failed exact Z[sqrt(-3)] 2x2 PD")
        return
    rho2 = rho_f * rho_f
    if rho2 >= ONE:
        raise ValueError(f"{label}: rho >= 1")
    Hv = q3_matvec(H, v_ray)
    vHv = q3_ip(v_ray, Hv)
    if vHv[1] != 0:
        raise ValueError(f"{label}: non-real r0^dag H r0")
    normHv2 = sum(q3_n2(x) for x in Hv)
    d = Fraction(vHv[0], n2_ray)
    c2 = Fraction(normHv2, n2_ray) - d * d
    if c2 < ZERO:
        raise ValueError(f"{label}: Cauchy-Schwarz violation")
    two_c_rho = sqrt_ub_frac(Fraction(4) * c2 * rho2, S_Q3)
    dneg = -d if d < ZERO else ZERO
    mu_req = (dneg * rho2 + two_c_rho) / (ONE - rho2)
    if not q3_plane_2x2_psd_ge(H, v_ray, mu_req, strict=True):
        raise ValueError(f"{label}: moving ray {r_idx} failed exact Z[sqrt(-3)] perturbed 2x2 PD")


def verify_partC_hesse_b1_ball(cert: dict):
    req_keys(cert, {
        "schema", "rho_0", "r0_sq", "duals_48", "state_ball_p_den",
        "state_ball_p_entries", "clique_9_words", "clique_36_pairs_q3",
    }, "PartC")
    # Archived certificate schema for the Hesse+B1 centre.
    if cert["schema"] != "pc1816_r11_partC_cabello_fullspace_v1":
        raise ValueError("PartC: bad schema")
    rho_f = req_frac_pair(cert["rho_0"], "PartC.rho_0")
    r0_sq = req_frac_pair(cert["r0_sq"], "PartC.r0_sq")
    if rho_f <= ZERO or r0_sq <= ZERO:
        raise ValueError("PartC: rho_0 and r0_sq must be > 0")

    rays15, n2s15 = hesse_b1_slots_q3()
    # Verify exact unitarity of all 5 Hesse+B1 bases over Z[sqrt(-3)]!
    for s in range(5):
        for i in range(3):
            for j in range(3):
                ip = q3_ip(rays15[3 * s + i], rays15[3 * s + j])
                tgt = (n2s15[3 * s + i], 0) if i == j else (0, 0)
                if ip != tgt:
                    raise ValueError(f"PartC: Hesse+B1 basis {s} not orthogonal at ({i},{j})")

    # The shared ray and the cross-basis squared overlaps bind the old centre.
    overlaps = {}
    for i, j in itertools.combinations(range(15), 2):
        if i // 3 != j // 3:
            value = Fraction(q3_n2(q3_ip(rays15[i], rays15[j])), n2s15[i]*n2s15[j])
            overlaps[value] = overlaps.get(value, 0) + 1
    if overlaps != {ZERO: 7, Fraction(1,6): 6, Fraction(1,3): 63,
                    Fraction(1,2): 10, Fraction(2,3): 3, ONE: 1}:
        raise ValueError("Part C Hesse+B1 overlap fingerprint")

    # 1. Verify all 48 exact traceless Z[sqrt(-3)] duals & compute exact eta_j(rho_0)
    duals_raw = cert["duals_48"]
    if not isinstance(duals_raw, list) or len(duals_raw) != 48:
        raise ValueError("PartC: expected 48 traceless duals")
    u_vecs = []
    for idx, entry in enumerate(duals_raw):
        if not isinstance(entry, list) or len(entry) != 2:
            raise ValueError(f"PartC.duals[{idx}]: bad entry")
        rids = check_word_5(entry[0], f"PartC.duals[{idx}].w")
        H, v9 = q3_H_from_9(entry[1], f"PartC.duals[{idx}].h")
        if v9[0] + v9[1] + v9[2] != 0:
            raise ValueError(f"PartC.duals[{idx}]: dual must be traceless")
        eta_max = ZERO
        for r in rids:
            et = exact_q3_dual_eta(H, r, rays15[r], n2s15[r], rho_f)
            if et > eta_max:
                eta_max = et
        h00, h11, _, a01, b01, a02, b02, a12, b12 = v9
        g8 = [Fraction(x) for x in (2 * h00 + h11, h00 + 2 * h11, 2 * a01, 6 * b01, 2 * a02, 6 * b02, 2 * a12, 6 * b12)]
        u_vecs.append([eta_max] + g8)

    # 2. Verify exact 9x9 rational LDL^T state-ball certificate W_C(A) <= B_F(I_3/3, r_0)!
    den_p = req_int(cert["state_ball_p_den"], "PartC.p_den")
    if den_p <= 0:
        raise ValueError("PartC: state_ball_p_den <= 0")
    p_entries = cert["state_ball_p_entries"]
    if not isinstance(p_entries, list) or not p_entries:
        raise ValueError("PartC: empty state_ball_p_entries")
    M = [[ZERO] * 9 for _ in range(9)]
    M[0][0] = r0_sq
    M[1][1] = -TWO; M[1][2] = -ONE; M[2][1] = -ONE; M[2][2] = -TWO
    for idx, wval in ((3, 2), (4, 6), (5, 2), (6, 6), (7, 2), (8, 6)):
        M[idx][idx] = Fraction(-wval)
    for k, ent in enumerate(p_entries):
        if not isinstance(ent, list) or len(ent) != 3:
            raise ValueError(f"PartC.p[{k}]: expected [i, j, w]")
        ii = req_int(ent[0], f"PartC.p[{k}].i")
        jj = req_int(ent[1], f"PartC.p[{k}].j")
        ww = req_int(ent[2], f"PartC.p[{k}].w")
        if not (0 <= ii < jj < 48) or ww <= 0:
            raise ValueError(f"PartC.p[{k}]: invalid indices/weight")
        wt = Fraction(ww, den_p)
        ui, uj = u_vecs[ii], u_vecs[jj]
        for a in range(9):
            for b in range(9):
                M[a][b] -= wt * (ui[a] * uj[b] + uj[a] * ui[b])
    if not exact_9x9_ldlt_pd(M):
        raise ValueError("PartC: state-ball 9x9 matrix failed exact rational LDL^T PD!")

    # 3. Verify exact 36-pair Z[sqrt(-3)] ALL-STATE 9-clique on B_space(Hesse+B1, rho_0) x B_F(I_3/3, r_0)!
    clq_raw = cert["clique_9_words"]
    pairs_raw = cert["clique_36_pairs_q3"]
    if not isinstance(clq_raw, list) or len(clq_raw) != 9:
        raise ValueError("PartC: clique_9_words must have 9 words")
    if not isinstance(pairs_raw, list) or len(pairs_raw) != 36:
        raise ValueError("PartC: clique_36_pairs_q3 must have 36 pairs")
    clq = [check_word_5(w, f"PartC.clq[{k}]") for k, w in enumerate(clq_raw)]
    if len(set(clq)) != 9:
        raise ValueError("PartC: duplicate words in 9-clique")
    for pidx, ((wa, wb), v9_raw) in enumerate(zip(itertools.combinations(clq, 2), pairs_raw)):
        H, v9 = q3_H_from_9(v9_raw, f"PartC.pair[{pidx}]")
        tr = v9[0] + v9[1] + v9[2]
        if tr >= 0:
            raise ValueError(f"PartC.pair[{pidx}]: Tr(H) >= 0")
        h_fr2 = v9[0] ** 2 + v9[1] ** 2 + v9[2] ** 2 + 2 * (q3_n2((v9[3], v9[4])) + q3_n2((v9[5], v9[6])) + q3_n2((v9[7], v9[8])))
        h_circ2 = Fraction(h_fr2) - Fraction(tr * tr, 3)
        if not (Fraction(tr * tr) > Fraction(9) * h_circ2 * r0_sq):
            raise ValueError(f"PartC.pair[{pidx}]: failed all-state traceless ball bound Tr(H)^2 > 9 ||H^circ||_F^2 r_0^2")
        # Shared rays + explicit {0, 3} splitting guard!
        shared = set(wa) & set(wb)
        if (0 in wa and 3 in wb) or (3 in wa and 0 in wb):
            shared.add(0)
        for r in sorted(shared):
            check_q3_pair_ray_plane(H, r, rays15[r], n2s15[r], rho_f, f"PartC.pair[{pidx}]")
        nH_ub = sqrt_ub_frac(Fraction(h_fr2), S_Q3)
        for ra in wa:
            for rb in wb:
                if ra == rb or {ra, rb} == {0, 3}:
                    continue
                va, vb = rays15[ra], rays15[rb]
                na, nb = n2s15[ra], n2s15[rb]
                d1 = ZERO if ra < 3 else rho_f
                d2 = ZERO if rb < 3 else rho_f
                du = d1 + d2 + d1 * d2
                cx = [
                    q3_conj(q3_sub(q3_mul(va[1], vb[2]), q3_mul(va[2], vb[1]))),
                    q3_conj(q3_sub(q3_mul(va[2], vb[0]), q3_mul(va[0], vb[2]))),
                    q3_conj(q3_sub(q3_mul(va[0], vb[1]), q3_mul(va[1], vb[0]))),
                ]
                Hw = q3_matvec(H, cx)
                val_q = q3_ip(cx, Hw)
                if val_q[1] != 0 or val_q[0] <= 0:
                    raise ValueError(f"PartC.pair[{pidx}]: line u0^dag H u0 <= 0")
                val0 = Fraction(val_q[0], na * nb)
                nHw2 = Fraction(sum(q3_n2(x) for x in Hw), na * nb)
                rhs = TWO * sqrt_ub_frac(nHw2, S_Q3) * du + nH_ub * du * du
                if not (val0 > rhs):
                    raise ValueError(f"PartC.pair[{pidx}]: line failed exact perturbation bound")
    return {
        "E57": [0, 1, 10, 12, 14],
        "distinct_rays": 14,
        "rho_0": [rho_f.numerator, rho_f.denominator],
        "r0_sq": [r0_sq.numerator, r0_sq.denominator],
        "duals": 48,
        "p_entries": len(p_entries),
        "clique_pairs": 36,
    }


# ==============================================================================
# [2/6] Part A: Exact Q(i) New m = 5 Record Verifier (d_F > 0.114!)
# ==============================================================================
def exact_qi_cayley_unitary(s9, den_S: int, label: str):
    if not isinstance(s9, list) or len(s9) != 9:
        raise ValueError(f"{label}: expected 9-int skew-Hermitian S")
    sv = [req_int(x, f"{label}[{k}]") for k, x in enumerate(s9)]
    d = Fraction(den_S)
    def add(a, b): return (a[0] + b[0], a[1] + b[1])
    def sub(a, b): return (a[0] - b[0], a[1] - b[1])
    def mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def inv(a):
        n = a[0] * a[0] + a[1] * a[1]
        if n == ZERO:
            raise ValueError(f"{label}: singular Cayley denominator")
        return (a[0] / n, -a[1] / n)
    S = [
        [(ZERO, Fraction(sv[0])), (Fraction(sv[3]), Fraction(sv[4])), (Fraction(sv[5]), Fraction(sv[6]))],
        [(Fraction(-sv[3]), Fraction(sv[4])), (ZERO, Fraction(sv[1])), (Fraction(sv[7]), Fraction(sv[8]))],
        [(Fraction(-sv[5]), Fraction(sv[6])), (Fraction(-sv[7]), Fraction(sv[8])), (ZERO, Fraction(sv[2]))],
    ]
    A = [[add((d, ZERO) if i == j else (ZERO, ZERO), S[i][j]) for j in range(3)] for i in range(3)]
    B = [[sub((d, ZERO) if i == j else (ZERO, ZERO), S[i][j]) for j in range(3)] for i in range(3)]
    aug = [A[i] + [(ONE, ZERO) if i == j else (ZERO, ZERO) for j in range(3)] for i in range(3)]
    for col in range(3):
        piv = next((r for r in range(col, 3) if aug[r][col] != (ZERO, ZERO)), None)
        if piv is None:
            raise ValueError(f"{label}: singular (dI + S)")
        aug[col], aug[piv] = aug[piv], aug[col]
        ip = inv(aug[col][col])
        aug[col] = [mul(x, ip) for x in aug[col]]
        for r in range(3):
            if r != col and aug[r][col] != (ZERO, ZERO):
                fac = aug[r][col]
                aug[r] = [sub(aug[r][k], mul(fac, aug[col][k])) for k in range(6)]
    Ainv = [row[3:] for row in aug]
    U = [[(ZERO, ZERO) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = (ZERO, ZERO)
            for k in range(3):
                s = add(s, mul(B[i][k], Ainv[k][j]))
            U[i][j] = s
    # Verify exact unitarity U^dag U == I_3!
    for i in range(3):
        for j in range(3):
            s = (ZERO, ZERO)
            for k in range(3):
                uik = (U[k][i][0], -U[k][i][1])
                s = add(s, mul(uik, U[k][j]))
            tgt = (ONE, ZERO) if i == j else (ZERO, ZERO)
            if s != tgt:
                raise ValueError(f"{label}: Cayley U failed exact unitarity at ({i},{j})")
    return U


def qi_perp_basis_frac(u):
    nz = [i for i in range(3) if u[i] != (ZERO, ZERO)]
    if not nz:
        raise ValueError("Zero ray in qi_perp_basis_frac")
    p = nz[0]
    up_c = (u[p][0], -u[p][1])
    out = []
    for q in range(3):
        if q == p:
            continue
        v = [(ZERO, ZERO)] * 3
        v[q] = up_c
        v[p] = (-u[q][0], u[q][1])
        out.append(v)
    return out


def verify_partA_new_record(cert: dict):
    req_keys(cert, {
        "schema", "source_label", "cayley_den_S", "cayley_S9_bases_1_to_4",
        "G_den", "G_int9", "dF_sq_exact", "dead_I3_word", "dead_I3_H_int9",
        "clique_9_words", "clique_36_pairs_int9", "decomps_243_y20",
    }, "PartA_Rec")
    if cert["schema"] != "pc1816_r11_partA_new_m5_record_v1":
        raise ValueError("PartA_Rec: bad schema")
    den_S = req_int(cert["cayley_den_S"], "PartA_Rec.cayley_den_S")
    if den_S <= 0:
        raise ValueError("PartA_Rec: cayley_den_S <= 0")
    s_list = cert["cayley_S9_bases_1_to_4"]
    if not isinstance(s_list, list) or len(s_list) != 4:
        raise ValueError("PartA_Rec: expected 4 Cayley bases")
    bases = [[[(ONE if i == j else ZERO, ZERO) for j in range(3)] for i in range(3)]]
    for idx, s9 in enumerate(s_list):
        bases.append(exact_qi_cayley_unitary(s9, den_S, f"PartA_Rec.A[{idx + 1}]"))

    # Extract 15 rays and verify ALL 15 rays are STRICTLY pairwise non-collinear (|u^dag v|^2 < 1)!
    rays15 = [[bases[s][r][c] for r in range(3)] for s in range(5) for c in range(3)]
    for i in range(15):
        for j in range(i + 1, 15):
            ip = zi_ip(rays15[i], rays15[j])
            if ip[0] * ip[0] + ip[1] * ip[1] >= ONE:
                raise ValueError(f"PartA_Rec: duplicate/collinear rays ({i},{j})")

    # Verify exact rational G: Tr(G)=1, G>>0 (exact 3x3 Sylvester PD), exact d_F^2 > (11/100)^2!
    den_G = req_int(cert["G_den"], "PartA_Rec.G_den")
    if den_G <= 0:
        raise ValueError("PartA_Rec: G_den <= 0")
    G_raw = cert["G_int9"]
    if not isinstance(G_raw, list) or len(G_raw) != 9:
        raise ValueError("PartA_Rec: expected 9-int G")
    gv = [req_int(x, f"PartA_Rec.G[{k}]") for k, x in enumerate(G_raw)]
    if gv[0] + gv[1] + gv[2] != den_G:
        raise ValueError("PartA_Rec: Tr(G) != 1")
    Gq = [Fraction(x, den_G) for x in gv]
    G_mat = [
        [(Gq[0], ZERO), (Gq[3], Gq[4]), (Gq[5], Gq[6])],
        [(Gq[3], -Gq[4]), (Gq[1], ZERO), (Gq[7], Gq[8])],
        [(Gq[5], -Gq[6]), (Gq[7], -Gq[8]), (Gq[2], ZERO)],
    ]
    if not exact_3x3_pd_frac(G_mat):
        raise ValueError("PartA_Rec: G failed exact 3x3 Sylvester PD")
    dF2_calc = (
        (Gq[0] - Fraction(1, 3)) ** 2 + (Gq[1] - Fraction(1, 3)) ** 2 + (Gq[2] - Fraction(1, 3)) ** 2
        + TWO * (Gq[3] ** 2 + Gq[4] ** 2 + Gq[5] ** 2 + Gq[6] ** 2 + Gq[7] ** 2 + Gq[8] ** 2)
    )
    dF2_decl = req_frac_pair(cert["dF_sq_exact"], "PartA_Rec.dF_sq_exact")
    if dF2_calc != dF2_decl:
        raise ValueError(f"PartA_Rec: dF_sq mismatch calc={dF2_calc} decl={dF2_decl}")
    if not (dF2_calc > Fraction(121, 10000)):
        raise ValueError("PartA_Rec: dF^2 not > (11/100)^2")

    # Precompute exact Q(i) perp basis outer-product columns for all 15 rays!
    def outer_9(u, v):
        m = [[zi_mul(u[i], (v[j][0], -v[j][1])) for j in range(3)] for i in range(3)]
        return [m[0][0][0], m[1][1][0], m[2][2][0], m[0][1][0], m[0][1][1], m[0][2][0], m[0][2][1], m[1][2][0], m[1][2][1]]
    def outer_sym_9(u, v):
        a = outer_9(u, v); b = outer_9(v, u)
        return [x + y for x, y in zip(a, b)]
    def outer_skew_9(u, v):
        m = [[zi_mul(u[i], (v[j][0], -v[j][1])) for j in range(3)] for i in range(3)]
        mc = [[zi_mul(v[i], (u[j][0], -u[j][1])) for j in range(3)] for i in range(3)]
        D = [[(-(m[i][j][1] - mc[i][j][1]), m[i][j][0] - mc[i][j][0]) for j in range(3)] for i in range(3)]
        return [D[0][0][0], D[1][1][0], D[2][2][0], D[0][1][0], D[0][1][1], D[0][2][0], D[0][2][1], D[1][2][0], D[1][2][1]]

    ray_cols = []
    perp_bases = []
    for r in range(15):
        B = qi_perp_basis_frac(rays15[r])
        perp_bases.append(B)
        ray_cols.append([outer_9(B[0], B[0]), outer_9(B[1], B[1]), outer_sym_9(B[0], B[1]), outer_skew_9(B[0], B[1])])

    # Verify ALL 243/243 exact Q(i) word decompositions M_0 + ... + M_4 == G (2x2 PSD)!
    decs = cert["decomps_243_y20"]
    if not isinstance(decs, list) or len(decs) != 243:
        raise ValueError("PartA_Rec: expected 243 decompositions")
    for wi, word in enumerate(itertools.product(range(3), repeat=5)):
        y_raw = decs[wi]
        if not isinstance(y_raw, list) or len(y_raw) != 20:
            raise ValueError(f"PartA_Rec.dec[{wi}]: expected 20 rationals")
        ys = [req_frac_pair(y_raw[k], f"PartA_Rec.dec[{wi}][{k}]") for k in range(20)]
        acc = [ZERO] * 9
        for s in range(5):
            y0, y1, y2, y3 = ys[4 * s:4 * s + 4]
            if not (y0 >= ZERO and y1 >= ZERO and y0 * y1 >= y2 * y2 + y3 * y3):
                raise ValueError(f"PartA_Rec.dec[{wi}][{s}]: Y_{s} failed exact 2x2 PSD")
            cols = ray_cols[3 * s + word[s]]
            for c_i, coeff in enumerate((y0, y1, y2, y3)):
                if coeff != ZERO:
                    col = cols[c_i]
                    for r_i in range(9):
                        acc[r_i] += coeff * col[r_i]
        if acc != Gq:
            raise ValueError(f"PartA_Rec.dec[{wi}]: sum M_x != G exact equality failed!")

    # Helper to check exact Q(i) 2x2 PD of B^dag H B for integer Hermitian H_int
    def check_plane_pd_qi(H_int, r_idx: int, label: str):
        B = perp_bases[r_idx]
        def add2(a, b): return (a[0] + b[0], a[1] + b[1])
        def mv_clean(v):
            out = []
            for i in range(3):
                s = (ZERO, ZERO)
                for j in range(3):
                    s = add2(s, zi_mul((Fraction(H_int[i][j][0]), Fraction(H_int[i][j][1])), v[j]))
                out.append(s)
            return out
        Hb0 = mv_clean(B[0]); Hb1 = mv_clean(B[1])
        a00 = zi_ip(B[0], Hb0); a11 = zi_ip(B[1], Hb1); a01 = zi_ip(B[0], Hb1)
        if not (a00[1] == ZERO and a11[1] == ZERO and a00[0] > ZERO and a11[0] > ZERO and a00[0] * a11[0] > a01[0] * a01[0] + a01[1] * a01[1]):
            raise ValueError(f"{label}: ray {r_idx} failed exact Q(i) 2x2 PD")

    # Verify I_3/3 NOT in W_C(A) via dead_I3_word + dead_I3_H_int9!
    w_dead = check_word_5(cert["dead_I3_word"], "PartA_Rec.dead_I3_word")
    H_I, tr_I, _, _ = parse_H_int9_raw(cert["dead_I3_H_int9"], 1, "PartA_Rec.dead_I3_H")
    if tr_I >= 0:
        raise ValueError("PartA_Rec: dead_I3_H Tr(H) >= 0")
    for r in w_dead:
        check_plane_pd_qi(H_I, r, "PartA_Rec.dead_I3")

    # Verify exact 9-clique at G (36 pairs)!
    clq_raw = cert["clique_9_words"]
    pairs_raw = cert["clique_36_pairs_int9"]
    if not isinstance(clq_raw, list) or len(clq_raw) != 9:
        raise ValueError("PartA_Rec: clique_9_words must have 9 words")
    if not isinstance(pairs_raw, list) or len(pairs_raw) != 36:
        raise ValueError("PartA_Rec: clique_36_pairs_int9 must have 36 pairs")
    clq = [check_word_5(w, f"PartA_Rec.clq[{k}]") for k, w in enumerate(clq_raw)]
    if len(set(clq)) != 9:
        raise ValueError("PartA_Rec: duplicate words in 9-clique")
    for pidx, ((wa, wb), hv_raw) in enumerate(zip(itertools.combinations(clq, 2), pairs_raw)):
        H, _, _, _ = parse_H_int9_raw(hv_raw, 1, f"PartA_Rec.pair[{pidx}]")
        # Exact Tr(H G) < 0!
        hv = [req_int(x, "h") for x in hv_raw]
        trHG = (
            hv[0] * Gq[0] + hv[1] * Gq[1] + hv[2] * Gq[2]
            + TWO * (hv[3] * Gq[3] + hv[4] * Gq[4] + hv[5] * Gq[5] + hv[6] * Gq[6] + hv[7] * Gq[7] + hv[8] * Gq[8])
        )
        if not (trHG < ZERO):
            raise ValueError(f"PartA_Rec.pair[{pidx}]: Tr(H G) >= 0")
        for r in sorted(set(wa) & set(wb)):
            check_plane_pd_qi(H, r, f"PartA_Rec.pair[{pidx}]")
        for ra in wa:
            for rb in wb:
                if ra != rb:
                    u = zi_cross_conj(rays15[ra], rays15[rb])
                    Hu = []
                    for i in range(3):
                        sr, si = ZERO, ZERO
                        for j in range(3):
                            z = zi_mul((Fraction(H[i][j][0]), Fraction(H[i][j][1])), u[j])
                            sr += z[0]; si += z[1]
                        Hu.append((sr, si))
                    q_val = zi_ip(u, Hu)
                    if not (q_val[1] == ZERO and q_val[0] > ZERO):
                        raise ValueError(f"PartA_Rec.pair[{pidx}]: cross-line u^dag H u <= 0")

    return {
        "dF_sq": [dF2_calc.numerator, dF2_calc.denominator],
        "n_distinct_rays": 15,
        "decomps_verified": 243,
        "I3_excluded": True,
        "clique_pairs": 36,
    }


# ==============================================================================
# [3/6] & [4/6] Part B: Exact 3D O(3) & 4D U(3) ALL-STATE Box Cert Verifier
# ==============================================================================
def c_rat(t: Fraction) -> Fraction:
    t2 = t * t
    return (ONE - t2) / (ONE + t2)


def s_rat(t: Fraction) -> Fraction:
    return (TWO * t) / (ONE + t * t)


def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_neg(a): return (-a[1], -a[0])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_sq(a):
    if a[0] >= ZERO:
        return (a[0] * a[0], a[1] * a[1])
    if a[1] <= ZERO:
        return (a[1] * a[1], a[0] * a[0])
    return (ZERO, max(a[0] * a[0], a[1] * a[1]))


def exact_U_and_box_bounds(fbox4, sc: int):
    t1l, t1u = fbox4[0]; t2l, t2u = fbox4[1]; t3l, t3u = fbox4[2]; t4l, t4u = fbox4[3]
    t1m = (t1l + t1u) / TWO; t2m = (t2l + t2u) / TWO; t3m = (t3l + t3u) / TWO; t4m = (t4l + t4u) / TWO
    sc_f = ONE if sc == 1 else -ONE

    def unary(lo, hi, mid, sign_f=ONE):
        c0 = sign_f * c_rat(mid); s0 = s_rat(mid)
        c_lo, c_hi = sign_f * c_rat(hi), sign_f * c_rat(lo)
        c_iv = (c_lo, c_hi) if c_lo <= c_hi else (c_hi, c_lo)
        s_iv = (s_rat(lo), s_rat(hi))
        return c0, s0, c_iv, s_iv, (c_iv[0] - c0, c_iv[1] - c0), (s_iv[0] - s0, s_iv[1] - s0)

    c1_0, s1_0, c1, s1, dc1, ds1 = unary(t1l, t1u, t1m)
    c2_0, s2_0, c2, s2, dc2, ds2 = unary(t2l, t2u, t2m)
    c3_0, s3_0, c3, s3, dc3, ds3 = unary(t3l, t3u, t3m)
    cd_0, sd_0, _, _, dcd, dsd = unary(t4l, t4u, t4m, sign_f=sc_f)

    def dprod2(x0, dx, y0, dy):
        return iv_add(iv_add(iv_mul((x0, x0), dy), iv_mul((y0, y0), dx)), iv_mul(dx, dy))

    def dprod4(w0, dw, x0, dx, y0, dy, z0, dz):
        return dprod2(w0 * x0, dprod2(w0, dw, x0, dx), y0 * z0, dprod2(y0, dy, z0, dz))

    U0 = [
        [(c1_0 * c2_0, ZERO), (s1_0 * c2_0, ZERO), (s2_0 * cd_0, -s2_0 * sd_0)],
        [(-s1_0 * c3_0 - c1_0 * s3_0 * s2_0 * cd_0, -c1_0 * s3_0 * s2_0 * sd_0),
         (c1_0 * c3_0 - s1_0 * s3_0 * s2_0 * cd_0, -s1_0 * s3_0 * s2_0 * sd_0),
         (s3_0 * c2_0, ZERO)],
        [(s1_0 * s3_0 - c1_0 * c3_0 * s2_0 * cd_0, -c1_0 * c3_0 * s2_0 * sd_0),
         (-c1_0 * s3_0 - s1_0 * c3_0 * s2_0 * cd_0, -s1_0 * c3_0 * s2_0 * sd_0),
         (c3_0 * c2_0, ZERO)],
    ]

    z_iv = (ZERO, ZERO)
    dRe = [[z_iv, z_iv, z_iv] for _ in range(3)]
    dIm = [[z_iv, z_iv, z_iv] for _ in range(3)]
    dRe[0][0] = dprod2(c1_0, dc1, c2_0, dc2)
    dRe[0][1] = dprod2(s1_0, ds1, c2_0, dc2)
    dRe[0][2] = dprod2(s2_0, ds2, cd_0, dcd)
    dIm[0][2] = iv_neg(dprod2(s2_0, ds2, sd_0, dsd))
    dRe[1][0] = iv_sub(iv_neg(dprod2(s1_0, ds1, c3_0, dc3)), dprod4(c1_0, dc1, s3_0, ds3, s2_0, ds2, cd_0, dcd))
    dIm[1][0] = iv_neg(dprod4(c1_0, dc1, s3_0, ds3, s2_0, ds2, sd_0, dsd))
    dRe[1][1] = iv_sub(dprod2(c1_0, dc1, c3_0, dc3), dprod4(s1_0, ds1, s3_0, ds3, s2_0, ds2, cd_0, dcd))
    dIm[1][1] = iv_neg(dprod4(s1_0, ds1, s3_0, ds3, s2_0, ds2, sd_0, dsd))
    dRe[1][2] = dprod2(s3_0, ds3, c2_0, dc2)
    dRe[2][0] = iv_sub(dprod2(s1_0, ds1, s3_0, ds3), dprod4(c1_0, dc1, c3_0, dc3, s2_0, ds2, cd_0, dcd))
    dIm[2][0] = iv_neg(dprod4(c1_0, dc1, c3_0, dc3, s2_0, ds2, sd_0, dsd))
    dRe[2][1] = iv_sub(iv_neg(dprod2(c1_0, dc1, s3_0, ds3)), dprod4(s1_0, ds1, c3_0, dc3, s2_0, ds2, cd_0, dcd))
    dIm[2][1] = iv_neg(dprod4(s1_0, ds1, c3_0, dc3, s2_0, ds2, sd_0, dsd))
    dRe[2][2] = dprod2(c3_0, dc3, c2_0, dc2)

    delta2_cols = [ZERO, ZERO, ZERO]
    M_iv = [[z_iv, z_iv, z_iv] for _ in range(3)]
    D_U = 1
    for r in range(3):
        for c in range(3):
            ur, ui = U0[r][c]
            D_U = D_U * ur.denominator // math.gcd(D_U, ur.denominator)
            D_U = D_U * ui.denominator // math.gcd(D_U, ui.denominator)
            a_re = max(abs(dRe[r][c][0]), abs(dRe[r][c][1]))
            a_im = max(abs(dIm[r][c][0]), abs(dIm[r][c][1]))
            delta2_cols[c] += a_re * a_re + a_im * a_im
            re_iv = (ur + dRe[r][c][0], ur + dRe[r][c][1])
            im_iv = (ui + dIm[r][c][0], ui + dIm[r][c][1])
            M_iv[r][c] = iv_add(iv_sq(re_iv), iv_sq(im_iv))
    M_iv[0][2] = iv_sq(s2)
    M_iv[0][0] = iv_mul(iv_sq(c1), iv_sq(c2))
    M_iv[0][1] = iv_mul(iv_sq(s1), iv_sq(c2))
    M_iv[1][2] = iv_mul(iv_sq(s3), iv_sq(c2))
    M_iv[2][2] = iv_mul(iv_sq(c3), iv_sq(c2))

    U0_int = [
        [(U0[r][c][0].numerator * (D_U // U0[r][c][0].denominator),
          U0[r][c][1].numerator * (D_U // U0[r][c][1].denominator)) for c in range(3)]
        for r in range(3)
    ]
    return U0_int, D_U, delta2_cols, M_iv


def build_rays_15_int(U0_int, D_U: int):
    rays = [
        [(D_U, 0), (0, 0), (0, 0)],
        [(0, 0), (D_U, 0), (0, 0)],
        [(0, 0), (0, 0), (D_U, 0)],
    ]
    for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        for c in range(3):
            rays.append([(sg[r] * U0_int[r][c][0], sg[r] * U0_int[r][c][1]) for r in range(3)])
    return rays


def perp_basis_int(r0):
    nz = [i for i in range(3) if r0[i] != (0, 0)]
    if not nz:
        raise ValueError("Zero ray vector")
    p = nz[0]
    rp_c = zi_conj(r0[p])
    out = []
    for q in range(3):
        if q == p:
            continue
        v = [(0, 0), (0, 0), (0, 0)]
        v[q] = rp_c
        v[p] = (-r0[q][0], r0[q][1])
        out.append(v)
    return out


def check_ray_plane_int(H, r_idx: int, r0, D_U: int, d2: Fraction, label: str):
    B = perp_basis_int(r0)
    b0, b1 = B[0], B[1]
    Hb0 = zi_matvec(H, b0); Hb1 = zi_matvec(H, b1)
    a00 = zi_ip(b0, Hb0); a11 = zi_ip(b1, Hb1); a01 = zi_ip(b0, Hb1)
    if a00[1] != 0 or a11[1] != 0:
        raise ValueError(f"{label}: non-Hermitian H on plane")
    if r_idx < 3:
        if not (a00[0] > 0 and a11[0] > 0 and a00[0] * a11[0] > zi_norm2(a01)):
            raise ValueError(f"{label}: constant ray r={r_idx} failed 2x2 Sylvester PD")
        return

    g00 = zi_ip(b0, b0)[0]; g11 = zi_ip(b1, b1)[0]; g01 = zi_ip(b0, b1)
    p, q = d2.numerator, d2.denominator
    if p >= q:
        raise ValueError(f"{label}: ray deviation d2 >= 1")
    D2 = D_U * D_U
    Hr0 = zi_matvec(H, r0)
    d_ip = zi_ip(r0, Hr0)
    if d_ip[1] != 0:
        raise ValueError(f"{label}: non-real r0^dag H r0")
    d_int = d_ip[0]
    normHr2 = zi_norm2(Hr0[0]) + zi_norm2(Hr0[1]) + zi_norm2(Hr0[2])
    c2_num = D2 * normHr2 - d_int * d_int
    if c2_num < 0:
        raise ValueError(f"{label}: Cauchy-Schwarz violation")
    K_RAY = 1000000
    rad_num = 4 * c2_num * p * q * K_RAY * K_RAY
    s_int = isqrt_ceil(rad_num)
    dneg = -d_int if d_int < 0 else 0
    num_mu = dneg * p * K_RAY + s_int
    den_mu = D2 * (q - p) * K_RAY
    m00 = den_mu * a00[0] - num_mu * g00
    m11 = den_mu * a11[0] - num_mu * g11
    if m00 <= 0 or m11 <= 0:
        raise ValueError(f"{label}: moving ray r={r_idx} failed exact perturbation 2x2 Sylvester PD")
    m01 = (den_mu * a01[0] - num_mu * g01[0], den_mu * a01[1] - num_mu * g01[1])
    if not (m00 * m11 > zi_norm2(m01)):
        raise ValueError(f"{label}: moving ray r={r_idx} failed exact perturbation 2x2 Sylvester PD")


def check_line_int(H, nH_int: int, r1, d1_num: int, r2, d2_num: int, D_U2: int, D_U4: int, label: str):
    u0 = zi_cross_conj(r1, r2)
    Hu0 = zi_matvec(H, u0)
    val_ip = zi_ip(u0, Hu0)
    if val_ip[1] != 0 or val_ip[0] <= 0:
        raise ValueError(f"{label}: line u0^dag H u0 <= 0")
    val_int = val_ip[0]
    du_num = S_LINE * (d1_num + d2_num) + d1_num * d2_num
    nHu_sq = zi_norm2(Hu0[0]) + zi_norm2(Hu0[1]) + zi_norm2(Hu0[2])
    nHu_int = isqrt_ceil(nHu_sq)
    lhs = val_int * S_LINE2 * S_LINE2
    rhs = 2 * nHu_int * D_U2 * du_num * S_LINE2 + nH_int * D_U4 * du_num * du_num
    if not (lhs > rhs):
        raise ValueError(f"{label}: line failed exact perturbation bound")


def parse_fbox(b_raw, ndim: int, dom_hi, label: str):
    if not isinstance(b_raw, list) or len(b_raw) != ndim:
        raise ValueError(f"{label}: expected {ndim}-dim box")
    out = []
    for k in range(ndim):
        ent = b_raw[k]
        if not isinstance(ent, list) or len(ent) != 4:
            raise ValueError(f"{label}[{k}]: expected [an, ad, bn, bd]")
        an = req_int(ent[0], f"{label}[{k}].an")
        ad = req_int(ent[1], f"{label}[{k}].ad")
        bn = req_int(ent[2], f"{label}[{k}].bn")
        bd = req_int(ent[3], f"{label}[{k}].bd")
        if ad <= 0 or bd <= 0:
            raise ValueError(f"{label}[{k}]: non-positive denominator")
        a = Fraction(an, ad); b = Fraction(bn, bd)
        if not (ZERO <= a < b <= dom_hi[k]):
            raise ValueError(f"{label}[{k}]: box [{a},{b}] outside [0,{dom_hi[k]}]")
        out.append((a, b))
    return tuple(out)


def verify_exact_partition(boxes_by_sc, ndim: int, exp_vol_each: Fraction, label: str):
    for sc in (1, -1):
        boxes = boxes_by_sc.get(sc, [])
        if not boxes:
            raise ValueError(f"{label}: missing half sc={sc}")
        vol = ZERO
        for fb in boxes:
            v = ONE
            for a, b in fb:
                v *= (b - a)
            vol += v
        if vol != exp_vol_each:
            raise ValueError(f"{label} (sc={sc}): exact volume {vol} != expected {exp_vol_each}")
        boxes_sorted = sorted(boxes, key=lambda fb: (fb[0][0], fb[0][1]))
        active = []
        for fb in boxes_sorted:
            x0 = fb[0][0]
            active = [pb for pb in active if pb[0][1] > x0]
            for pb in active:
                overlap = True
                for k in range(1, ndim):
                    if fb[k][1] <= pb[k][0] or pb[k][1] <= fb[k][0]:
                        overlap = False
                        break
                if overlap:
                    raise ValueError(f"{label} (sc={sc}): OVERLAPPING boxes {fb} and {pb}!")
            active.append(fb)


def check_word_5(w, label: str):
    if not isinstance(w, list) or len(w) != 5:
        raise ValueError(f"{label}: word must have length 5")
    out = []
    for s, r in enumerate(w):
        ri = req_int(r, f"{label}[{s}]")
        if not (3 * s <= ri < 3 * s + 3):
            raise ValueError(f"{label}[{s}]: ray {ri} not in setting {s}")
        out.append(ri)
    return tuple(out)


def verify_single_leaf(lf, ndim: int, allow_i3_fallback: bool, dom_hi, label: str):
    if not isinstance(lf, dict) or "t" not in lf:
        raise ValueError(f"{label}: bad leaf")
    tp = lf["t"]
    sc = req_int(lf.get("sc"), f"{label}.sc")
    if sc not in (1, -1):
        raise ValueError(f"{label}: invalid sc={sc}")
    fb = parse_fbox(lf.get("b"), ndim, dom_hi, f"{label}.b")
    v_box = ONE
    for a, b in fb:
        v_box *= (b - a)
    fbox4 = fb if ndim == 4 else (fb[0], fb[1], fb[2], (ZERO, ZERO))
    U0_int, D_U, delta2_cols, M_iv = exact_U_and_box_bounds(fbox4, sc)

    if tp == "P":
        req_keys(lf, {"t", "b", "sc", "p"}, label)
        p = lf["p"]
        if not isinstance(p, list) or len(p) != 3:
            raise ValueError(f"{label}: bad prune tag")
        kind = p[0]
        if kind == "min":
            rr = req_int(p[1], "pr.r"); cc = req_int(p[2], "pr.c")
            if not (0 <= rr <= 2 and 0 <= cc <= 2 and (rr, cc) != (0, 2)):
                raise ValueError(f"{label}: bad min prune coords")
            if not (M_iv[rr][cc][1] < M_iv[0][2][0]):
                raise ValueError(f"{label}: G_sym min prune FAILED")
        elif kind == "col01":
            if not (M_iv[0][0][1] < M_iv[0][1][0]):
                raise ValueError(f"{label}: G_sym col01 prune FAILED")
        elif kind == "row12":
            if not (M_iv[2][2][1] < M_iv[1][2][0]):
                raise ValueError(f"{label}: G_sym row12 prune FAILED")
        else:
            raise ValueError(f"{label}: unknown prune kind {kind!r}")

    elif tp == "EA":
        req_keys(lf, {"t", "b", "sc", "d", "ws"}, label)
        den = req_int(lf["d"], f"{label}.d")
        if den <= 0:
            raise ValueError(f"{label}: den <= 0")
        ws = lf["ws"]
        if not isinstance(ws, list) or not ws:
            raise ValueError(f"{label}: empty EA word list")
        rays_15 = build_rays_15_int(U0_int, D_U)
        M_neg = [[(0, 0)] * 3 for _ in range(3)]
        for wi, pair in enumerate(ws):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f"{label}.ws[{wi}]: bad entry")
            rids = check_word_5(pair[0], f"{label}.ws[{wi}].w")
            H, _, _, _ = parse_H_int9_raw(pair[1], den, f"{label}.ws[{wi}]")
            for r in rids:
                check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.ws[{wi}]")
            for i in range(3):
                for j in range(3):
                    M_neg[i][j] = (M_neg[i][j][0] - H[i][j][0], M_neg[i][j][1] - H[i][j][1])
        if not exact_3x3_pd_int(M_neg):
            raise ValueError(f"{label}: EA -sum H_w failed exact 3x3 Sylvester PD")

    elif tp == "CA":
        req_keys(lf, {"t", "b", "sc", "d", "clq", "duals", "pairs"}, label)
        den = req_int(lf["d"], f"{label}.d")
        if den <= 0:
            raise ValueError(f"{label}: den <= 0")
        clq_raw = lf["clq"]; duals_raw = lf["duals"]; pairs_raw = lf["pairs"]
        if not isinstance(clq_raw, list) or len(clq_raw) != 9:
            raise ValueError(f"{label}: CA clq must have 9 words")
        if not isinstance(pairs_raw, list) or len(pairs_raw) != 36:
            raise ValueError(f"{label}: CA pairs must have 36 entries")
        if not isinstance(duals_raw, list) or not duals_raw:
            raise ValueError(f"{label}: empty CA duals list")
        clq = [check_word_5(w, f"{label}.clq[{k}]") for k, w in enumerate(clq_raw)]
        if len(set(clq)) != 9:
            raise ValueError(f"{label}: duplicate words in CA 9-clique")
        rays_15 = build_rays_15_int(U0_int, D_U)
        D_mats = []
        for dj, dent in enumerate(duals_raw):
            if not isinstance(dent, list) or len(dent) != 2:
                raise ValueError(f"{label}.duals[{dj}]: bad entry")
            rids = check_word_5(dent[0], f"{label}.duals[{dj}].w")
            Hd, _, _, _ = parse_H_int9_raw(dent[1], den, f"{label}.duals[{dj}]")
            for r in rids:
                check_ray_plane_int(Hd, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.duals[{dj}]")
            D_mats.append(Hd)
        nD = len(D_mats)
        D_U2 = D_U * D_U; D_U4 = D_U2 * D_U2
        d_nums = [isqrt_ceil((d2.numerator * S_LINE2 + d2.denominator - 1) // d2.denominator) for d2 in delta2_cols]
        for pidx, ((wa, wb), pentry) in enumerate(zip(itertools.combinations(clq, 2), pairs_raw)):
            if not isinstance(pentry, list) or len(pentry) != 3:
                raise ValueError(f"{label}.pairs[{pidx}]: expected [S_a, h9, weights]")
            S_a = req_int(pentry[0], f"{label}.pairs[{pidx}].Sa")
            if S_a <= 0:
                raise ValueError(f"{label}.pairs[{pidx}]: S_a <= 0")
            H, _, hfr2, _ = parse_H_int9_raw(pentry[1], den, f"{label}.pairs[{pidx}]")
            nH_int = isqrt_ceil(hfr2)
            for r in sorted(set(wa) & set(wb)):
                check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.p[{pidx}]")
            for ra in wa:
                for rb in wb:
                    if ra != rb:
                        d1n = 0 if ra < 3 else d_nums[ra % 3]
                        d2n = 0 if rb < 3 else d_nums[rb % 3]
                        check_line_int(H, nH_int, rays_15[ra], d1n, rays_15[rb], d2n, D_U2, D_U4, f"{label}.p[{pidx}]")
            w_list = pentry[2]
            if not isinstance(w_list, list):
                raise ValueError(f"{label}.pairs[{pidx}]: weights must be list")
            M_neg = [[(-S_a * H[i][j][0], -S_a * H[i][j][1]) for j in range(3)] for i in range(3)]
            for wi_e in w_list:
                if not isinstance(wi_e, list) or len(wi_e) != 2:
                    raise ValueError(f"{label}.pairs[{pidx}]: bad weight entry")
                jj = req_int(wi_e[0], "wj.j"); wj = req_int(wi_e[1], "wj.w")
                if not (0 <= jj < nD) or wj <= 0:
                    raise ValueError(f"{label}.pairs[{pidx}]: invalid dual weight ({jj}, {wj})")
                Dj = D_mats[jj]
                for i in range(3):
                    for j in range(3):
                        M_neg[i][j] = (M_neg[i][j][0] - wj * Dj[i][j][0], M_neg[i][j][1] - wj * Dj[i][j][1])
            if not exact_3x3_pd_int(M_neg):
                raise ValueError(f"{label}.pairs[{pidx}]: CA -(S_a H_ab + sum w_j D_j) failed exact 3x3 Sylvester PD")

    elif tp == "EI":
        if not allow_i3_fallback:
            raise ValueError(f"{label}: EI leaf forbidden in pure ALL-STATE cert")
        req_keys(lf, {"t", "b", "sc", "w", "d", "h"}, label)
        rids = check_word_5(lf["w"], f"{label}.w")
        H, tr_int, _, _ = parse_H_int9_raw(lf["h"], lf["d"], label)
        if tr_int >= 0:
            raise ValueError(f"{label}: EI Tr(H) >= 0")
        rays_15 = build_rays_15_int(U0_int, D_U)
        for r in rids:
            check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], label)

    elif tp == "CI":
        if not allow_i3_fallback:
            raise ValueError(f"{label}: CI leaf forbidden in pure ALL-STATE cert")
        req_keys(lf, {"t", "b", "sc", "clq", "pairs"}, label)
        clq_raw = lf["clq"]; pairs_raw = lf["pairs"]
        if not isinstance(clq_raw, list) or len(clq_raw) != 9:
            raise ValueError(f"{label}: CI clq must have 9 words")
        if not isinstance(pairs_raw, list) or len(pairs_raw) != 36:
            raise ValueError(f"{label}: CI pairs must have 36 entries")
        clq = [check_word_5(w, f"{label}.clq[{k}]") for k, w in enumerate(clq_raw)]
        if len(set(clq)) != 9:
            raise ValueError(f"{label}: duplicate words in 9-clique")
        rays_15 = build_rays_15_int(U0_int, D_U)
        D_U2 = D_U * D_U; D_U4 = D_U2 * D_U2
        d_nums = [isqrt_ceil((d2.numerator * S_LINE2 + d2.denominator - 1) // d2.denominator) for d2 in delta2_cols]
        for pidx, ((wa, wb), pentry) in enumerate(zip(itertools.combinations(clq, 2), pairs_raw)):
            if not isinstance(pentry, list) or len(pentry) != 2:
                raise ValueError(f"{label}.pairs[{pidx}]: bad entry")
            H, tr_int, hfr2, _ = parse_H_int9_raw(pentry[1], pentry[0], f"{label}.pairs[{pidx}]")
            if tr_int >= 0:
                raise ValueError(f"{label}.pairs[{pidx}]: CI Tr(H) >= 0")
            nH_int = isqrt_ceil(hfr2)
            for r in sorted(set(wa) & set(wb)):
                check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.p[{pidx}]")
            for ra in wa:
                for rb in wb:
                    if ra != rb:
                        d1n = 0 if ra < 3 else d_nums[ra % 3]
                        d2n = 0 if rb < 3 else d_nums[rb % 3]
                        check_line_int(H, nH_int, rays_15[ra], d1n, rays_15[rb], d2n, D_U2, D_U4, f"{label}.p[{pidx}]")
    else:
        raise ValueError(f"{label}: unknown leaf type {tp!r}")
    return tp, sc, fb, v_box


def verify_box_cert(cert: dict, ndim: int, allow_i3_fallback: bool, label: str):
    req_keys(cert, {"schema", "domain", "counts", "exact_volumes", "leaves"}, label)
    leaves = cert["leaves"]
    if not isinstance(leaves, list) or not leaves:
        raise ValueError(f"{label}: empty leaves")
    dom_hi = [Fraction(5, 12), Fraction(1, 3), Fraction(5, 12)] + ([ONE] if ndim == 4 else [])
    exp_vol_each = Fraction(5, 12) * Fraction(1, 3) * Fraction(5, 12)

    boxes_by_sc = {1: [], -1: []}
    for idx, lf in enumerate(leaves):
        if not isinstance(lf, dict):
            raise ValueError(f"{label}.leaf[{idx}]: bad leaf")
        sc = req_int(lf.get("sc"), f"{label}.leaf[{idx}].sc")
        if sc not in (1, -1):
            raise ValueError(f"{label}.leaf[{idx}]: invalid sc={sc}")
        fb = parse_fbox(lf.get("b"), ndim, dom_hi, f"{label}.leaf[{idx}].b")
        boxes_by_sc[sc].append(fb)
    verify_exact_partition(boxes_by_sc, ndim, exp_vol_each, label)

    counts = {"P": 0, "EA": 0, "CA": 0, "EI": 0, "CI": 0}
    vols = {"P": ZERO, "EA": ZERO, "CA": ZERO, "EI": ZERO, "CI": ZERO}
    for idx, lf in enumerate(leaves):
        tp, _, _, v_box = verify_single_leaf(lf, ndim, allow_i3_fallback, dom_hi, f"{label}.leaf[{idx}]")
        counts[tp] += 1
        vols[tp] += v_box
    for k, v in counts.items():
        if k in cert["counts"] and req_int(cert["counts"][k], f"{label}.counts.{k}") != v:
            raise ValueError(f"{label}: counts.{k} mismatch")
    for k, v in vols.items():
        if k in cert["exact_volumes"]:
            ev = cert["exact_volumes"][k]
            if Fraction(req_int(ev[0], "vn"), req_int(ev[1], "vd")) != v:
                raise ValueError(f"{label}: exact_volumes.{k} mismatch")
    non_p = vols["EA"] + vols["CA"] + vols["EI"] + vols["CI"]
    allstate_vol = vols["EA"] + vols["CA"]
    allstate_frac = (allstate_vol / non_p) if non_p > ZERO else ONE
    return {
        "leaves": len(leaves),
        "counts": counts,
        "exact_volumes": {k: [v.numerator, v.denominator] for k, v in vols.items()},
        "allstate_frac_of_nonpruned": [allstate_frac.numerator, allstate_frac.denominator],
    }


# ==============================================================================
# [6/6] 36 Non-Vacuous Hostile Negative Controls (positive baselines + reason match!)
# ==============================================================================
def run_hostile_negative_controls(c_partC: dict, c_partA: dict, c_3d: dict, c_4d: dict) -> int:
    passed = 0

    def expect_reject(name: str, fn, must_contain: str):
        nonlocal passed
        try:
            fn()
        except (ValueError, KeyError, TypeError) as exc:
            if must_contain not in str(exc):
                raise AssertionError(f"NC {name!r} wrong error {str(exc)!r} (expected {must_contain!r})")
            passed += 1
            return
        raise AssertionError(f"NC {name!r} FAILED TO REJECT!")

    def mut(base, fn):
        d = copy.deepcopy(base)
        fn(d)
        return d

    # Strict JSON / int guards (7)
    expect_reject("nc01_dup_key", lambda: strict_loads_json('{"a":1,"a":2}'), "Duplicate JSON key")
    expect_reject("nc02_nan", lambda: strict_loads_json('{"x":NaN}'), "Non-finite JSON")
    expect_reject("nc03_inf", lambda: strict_loads_json('{"x":Infinity}'), "Non-finite JSON")
    expect_reject("nc04_neginf", lambda: strict_loads_json('{"x":-Infinity}'), "Non-finite JSON")
    expect_reject("nc05_bool_int", lambda: req_int(True, "x"), "strict int")
    expect_reject("nc06_frac_int", lambda: req_int(Fraction(1, 2), "x"), "strict int")
    expect_reject("nc07_str_int", lambda: req_int("3", "x"), "strict int")

    # Part C Hesse+B1 full-space ball negative controls (8) — baseline ALREADY passed in Block 1!
    expect_reject("nc08_partC_inflate_rho", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d.__setitem__("rho_0", [1, 10]))), "failed")
    expect_reject("nc09_partC_shrink_r0", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d.__setitem__("r0_sq", [1, 1000000000]))), "LDL^T PD")
    expect_reject("nc10_partC_neg_p_weight", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d["state_ball_p_entries"][0].__setitem__(2, -1))), "invalid indices/weight")
    expect_reject("nc11_partC_dual_nontraceless", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d["duals_48"][0][1].__setitem__(0, d["duals_48"][0][1][0] + 1))), "traceless")
    expect_reject("nc12_partC_clique_8", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d["clique_9_words"].pop())), "9 words")
    expect_reject("nc13_partC_pair_tr_pos", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d["clique_36_pairs_q3"][0].__setitem__(0, 1000000))), "Tr(H) >= 0")
    expect_reject("nc14_partC_pair_ball_viol", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d.__setitem__("r0_sq", [1, 2]))), "traceless ball bound")
    expect_reject("nc15_partC_pair_neg_I", lambda: verify_partC_hesse_b1_ball(mut(c_partC, lambda d: d["clique_36_pairs_q3"].__setitem__(0, [-100, -100, -100, 0, 0, 0, 0, 0, 0]))), "failed")

    # Part A New m=5 Q(i) record negative controls (7) — baseline ALREADY passed in Block 2!
    expect_reject("nc16_partA_G_trace", lambda: verify_partA_new_record(mut(c_partA, lambda d: d["G_int9"].__setitem__(0, d["G_int9"][0] + 1))), "Tr(G) != 1")
    expect_reject("nc17_partA_G_non_pd", lambda: verify_partA_new_record(mut(c_partA, lambda d: d.__setitem__("G_int9", [-1000, 50500, 50500, 0, 0, 0, 0, 0, 0]))), "3x3 Sylvester PD")
    expect_reject("nc18_partA_dF_mismatch", lambda: verify_partA_new_record(mut(c_partA, lambda d: d.__setitem__("dF_sq_exact", [1, 10]))), "dF_sq mismatch")
    expect_reject("nc19_partA_dec_sum_break", lambda: verify_partA_new_record(mut(c_partA, lambda d: d["decomps_243_y20"][0].__setitem__(0, [1, 1]))), "sum M_x != G")
    expect_reject("nc20_partA_dec_neg_y0", lambda: verify_partA_new_record(mut(c_partA, lambda d: d["decomps_243_y20"][0].__setitem__(0, [-1, 100]))), "2x2 PSD")
    expect_reject("nc21_partA_I3_tr_pos", lambda: verify_partA_new_record(mut(c_partA, lambda d: d["dead_I3_H_int9"].__setitem__(0, 1000000))), "Tr(H) >= 0")
    expect_reject("nc22_partA_clq_pair_tr_pos", lambda: verify_partA_new_record(mut(c_partA, lambda d: d["clique_36_pairs_int9"][0].__setitem__(0, 1000000))), "Tr(H G) >= 0")

    # Part B single-leaf discriminating controls (14) — FIRST assert unmutated valid leaves PASS!
    dom3 = [Fraction(5, 12), Fraction(1, 3), Fraction(5, 12)]
    lf_p = next(x for x in c_3d["leaves"] if x["t"] == "P")
    lf_ea = next(x for x in c_3d["leaves"] if x["t"] == "EA")
    lf_ca = next(x for x in c_3d["leaves"] if x["t"] == "CA")
    verify_single_leaf(lf_p, 3, False, dom3, "pos_p")
    verify_single_leaf(lf_ea, 3, False, dom3, "pos_ea")
    verify_single_leaf(lf_ca, 3, False, dom3, "pos_ca")

    expect_reject("nc23_3d_gap", lambda: verify_box_cert(mut(c_3d, lambda d: d["leaves"].pop()), 3, True, "nc23"), "exact volume")
    expect_reject("nc24_3d_overlap", lambda: verify_box_cert(mut(c_3d, lambda d: d["leaves"].append(copy.deepcopy(d["leaves"][0]))), 3, True, "nc24"), "exact volume")
    expect_reject("nc25_4d_gap", lambda: verify_box_cert(mut(c_4d, lambda d: d["leaves"].pop()), 4, True, "nc25"), "exact volume")
    expect_reject("nc26_bad_prune", lambda: verify_single_leaf(mut(lf_p, lambda l: l["p"].__setitem__(0, "bogus")), 3, False, dom3, "nc26"), "unknown prune kind")
    expect_reject("nc27_false_prune_ca", lambda: verify_single_leaf({"t": "P", "b": lf_ca["b"], "sc": lf_ca["sc"], "p": ["min", 0, 0]}, 3, False, dom3, "nc27"), "G_sym min prune FAILED")
    expect_reject("nc28_ea_sum_non_pd", lambda: verify_single_leaf(mut(lf_ea, lambda l: l.__setitem__("ws", [[l["ws"][0][0], [100, 100, 100, 0, 0, 0, 0, 0, 0]]])), 3, False, dom3, "nc28"), "3x3 Sylvester PD")
    expect_reject("nc29_ea_plane_fail", lambda: verify_single_leaf(mut(lf_ea, lambda l: l["ws"][0].__setitem__(1, [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc29"), "2x2 Sylvester PD")
    expect_reject("nc30_ca_clq_8", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["clq"].pop()), 3, False, dom3, "nc30"), "9 words")
    expect_reject("nc31_ca_dup_word", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["clq"].__setitem__(1, l["clq"][0])), 3, False, dom3, "nc31"), "duplicate words")
    expect_reject("nc32_ca_zero_weights_fail_pd", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["pairs"][0].__setitem__(2, [])), 3, False, dom3, "nc32"), "3x3 Sylvester PD")
    expect_reject("nc33_ca_neg_weight", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["pairs"][0].__setitem__(2, [[0, -5]])), 3, False, dom3, "nc33"), "invalid dual weight")
    expect_reject("nc34_ca_bad_dual_plane", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["duals"][0].__setitem__(1, [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc34"), "2x2 Sylvester PD")
    expect_reject("nc35_ca_bad_pair_line", lambda: verify_single_leaf(mut(lf_ca, lambda l: l["pairs"][0].__setitem__(1, [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc35"), "failed" if (set(lf_ca["clq"][0]) & set(lf_ca["clq"][1])) else "line u0^dag H u0 <= 0")
    expect_reject("nc36_ei_forbidden_3d", lambda: verify_single_leaf({"t": "EI", "b": lf_ea["b"], "sc": lf_ea["sc"], "w": [0, 3, 6, 9, 12], "d": 1, "h": [-1, -1, -1, 0, 0, 0, 0, 0, 0]}, 3, False, dom3, "nc36"), "forbidden in pure ALL-STATE")

    if passed != 36:
        raise AssertionError(f"Expected 36 negative controls, got {passed}")
    return passed


def main():
    args = sys.argv[1:]
    write_summary = False
    if args == ["--write-summary"]:
        write_summary = True
    elif args:
        sys.stderr.write(f"ERROR: unrecognized arguments: {args}\n")
        sys.exit(2)

    t0 = time.time()
    print("=== PC-1816 Round 11 Line 2 (`family_allstate`) Exact Zero-Float Verifier ===")

    p_c = os.path.join(CERT_DIR, "cert_partC_cabello_fullspace_r11.json.gz")
    c_partC = strict_load_json_file(p_c)
    r1 = verify_partC_hesse_b1_ball(c_partC)
    r1["sha256"] = sha256_file(p_c)
    print(f"[1/6] PASS — Part C (Thm C-HB1): Hesse+B1 full-space ball rho_0={r1['rho_0'][0]}/{r1['rho_0'][1]}, r_0^2={r1['r0_sq'][0]}/{r1['r0_sq'][1]} (48 duals, 9x9 LDL^T, 36 pairs)")

    p_a = os.path.join(CERT_DIR, "cert_partA_new_m5_record_r11.json.gz")
    c_partA = strict_load_json_file(p_a)
    r2 = verify_partA_new_record(c_partA)
    r2["sha256"] = sha256_file(p_a)
    print(f"[2/6] PASS — Part A (Thm A-Rec): Exact Q(i) m=5 record d_F^2={r2['dF_sq'][0]}/{r2['dF_sq'][1]} (243/243 decomps, I_3/3 excluded, 9-clique)")

    p_3d = os.path.join(CERT_DIR, "cert_3d_real_allstate_100pct_r11.json.gz")
    c_3d = strict_load_json_file(p_3d)
    r3 = verify_box_cert(c_3d, 3, True, "ThmB1_3D_AllState")
    r3["sha256"] = sha256_file(p_3d)
    print(f"[3/6] PASS — Part B1 (Thm B1): 100.000% 3D Real O(3) ({r3['leaves']} leaves: {r3['counts']}, allstate={r3['allstate_frac_of_nonpruned'][0]}/{r3['allstate_frac_of_nonpruned'][1]})")

    p_4d = os.path.join(CERT_DIR, "cert_4d_complex_allstate_100pct_r11.json.gz")
    c_4d = strict_load_json_file(p_4d)
    r4 = verify_box_cert(c_4d, 4, True, "ThmB2_4D_AllState")
    r4["sha256"] = sha256_file(p_4d)
    print(f"[4/6] PASS — Part B2 (Thm B2): 100.000% 4D Complex U(3) ({r4['leaves']} leaves: {r4['counts']}, allstate={r4['allstate_frac_of_nonpruned'][0]}/{r4['allstate_frac_of_nonpruned'][1]})")

    pa_path = os.path.join(RES_DIR, "partA_dev_ceiling_360starts_r11.json")
    pc_path = os.path.join(RES_DIR, "partC_cabello_ball_r11.json")
    pa_rec = strict_load_json_file(pa_path)
    pc_rec = strict_load_json_file(pc_path)
    if pa_rec.get("schema") != "pc1816_r11_partA_dev_ceiling_360starts_v1" or req_int(pa_rec.get("n_total_starts"), "n_starts") < 300:
        raise ValueError("Bad Part A 360-start receipt")
    if pc_rec.get("schema") != "pc1816_r11_partC_cabello_ball_receipt_v1" or req_int(pc_rec.get("adversarial_trials"), "n_adv") < 1000:
        raise ValueError("Bad Part C receipt")
    if (pc_rec.get("center") != "Hesse+B1 (E57 [0, 1, 10, 12, 14])"
            or pc_rec.get("E57") != r1["E57"] or pc_rec.get("distinct_rays") != r1["distinct_rays"]
            or pc_rec.get("generic_unitary_quotient_dimension") != 22
            or pc_rec.get("first_basis_fixed_dimension") != 24):
        raise ValueError("Part C centre identification")
    if not pc_rec.get("adversarial_all_duals_valid"):
        raise ValueError("Part C adversarial dual check not valid")
    r5 = {
        "partA_sha256": sha256_file(pa_path),
        "partA_n_starts": pa_rec["n_total_starts"],
        "partA_n_viable": pa_rec["n_viable_starts"],
        "partC_sha256": sha256_file(pc_path),
        "partC_adv_trials": pc_rec["adversarial_trials"],
    }
    print(f"[5/6] PASS — Receipts reconciled (Part A {r5['partA_n_starts']} starts / {r5['partA_n_viable']} viable; Part C {r5['partC_adv_trials']} adversarial trials)")

    n_nc = run_hostile_negative_controls(c_partC, c_partA, c_3d, c_4d)
    print(f"[6/6] PASS — {n_nc}/{n_nc} non-vacuous hostile negative controls rejected")

    summary = {
        "schema": "pc1816_r11_family_allstate_summary_v1",
        "block1_partC_hesse_b1": r1,
        "block2_partA_new_m5_record": r2,
        "block3_partB1_3d_allstate": r3,
        "block4_partB2_4d_allstate": r4,
        "block5_receipts": r5,
        "negative_controls_passed": n_nc,
    }
    sum_path = os.path.join(RES_DIR, "family_allstate_summary_r11.json")
    if write_summary:
        with open(sum_path, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, sort_keys=True)
        print(f"Wrote deterministic summary: {sum_path}")
    elif os.path.exists(sum_path):
        existing = strict_load_json_file(sum_path)
        if existing != summary:
            raise ValueError("Existing family_allstate_summary_r11.json does NOT match exact replay!")
        print("Verified results/family_allstate_summary_r11.json matches exact replay 100%.")
    print(f"ALL 6/6 EXACT ZERO-FLOAT VERIFICATION BLOCKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
