#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 — Standalone Primary Exact Verifier for `round8/peres33_p7_exact/`.

Stock Python 3.9+ standard library only. Zero shared/repo imports.
ZERO floating-point literals or float() calls anywhere (AST-audited).
Refuses `-O` and `PYTHONOPTIMIZE`. Strict JSON parsing (rejects duplicate keys,
floats, NaN, Infinity, -Infinity; strict `type(x) is int/bool/str/list/dict`;
exact key sets; non-negative bounds with zero wraparound).

Independently verifies:
  Sec 1. Exact `Peres-33 p7 = [0, 10, 11, 12, 13, 14, 15]` geometry (`21` rays, `85` special lines,
         `inc_hist = {2:36, 3:40, 4:9}`, `106` generators), `SO(3, Z)` group (`|G| = 24`, closure,
         inverses, incidence equivariance), SHA-256 pinning of frozen Wave 1 certs, AND exact
         `Q(sqrt(2))` verification of read-only `peres33_7x7_real_game_r8.json` (`49/49` win = 1,
         `2,187/2,187` fwd, `2,916/2,916` rev, `drop1 = [36]*6 + [48]`, completeness).
  Sec 2. Exact pure-Z^6 word cuts (`10` base cuts on `8` words) and `90` maximal `SO(3, Z)`-orbit
         dual separators (`M = -(H_cone + sum wt * g(C)) > 0` via exact Bareiss Sylvester minors;
         all line/plane dual cones over exact `Z[sqrt(2)]`). All entries verified used (0 dead).
  Sec 3. Theorem P1 (`orb 27` 24-word complete all-state hypergraph + `25`-word pigeonhole
         `min(Peres-33 p7) = 7` over ALL complex pure/mixed states incl. rank-deficient marginals
         and ALL finite complex Bob POVMs via real-part projection) + Theorem P3 (exact `6`-setting
         `orb 27` state & measurement rigidity: unique `G = I_3/3`, `Im(G) = 0`, Bob = `b6`).
  Sec 4. Theorem P2 (EXACT ALL-STATE FRACTIONAL COVER `f_cov(Peres-33 p7, G) = 7` on ALL
         `G in W_C(p7)`, even in the union-family relaxation: `orb 27` [24w, wt 6] + `orb 7`
         [24w, wt 1] = `48` words, total `168 = 7 * 24`, `tau_num = 25`, `2,859`-node orbital tree,
         plus exact complementary slackness on all `7` Bob settings of `Peres-33 7x7 = 49`).
  Sec 5. Theorem B1 (exact full-complex self-testing `W_C = {I_3/3}` — BOTH `Re(G) = I_3/3` AND
         `Im(G) = 0` — for ALL `4` live `b6`-family Peres-33 m=6,7 orbits = `11` configs),
         Theorem B2 (exact non-maximally-entangled complex witness `G_im = I_3/3 + (i/24)(E_01-E_10)`
         in `W_C(p7)` covering all `2,187/2,187` words via `291` `D_4` orbits over `Z[sqrt(2), i]`),
         Theorem B3 (exact all-state `13`-clique `min(b6) >= 13`, `78/78` `Z^6` `Tr(H) < 0` duals),
         and Theorem W1 (exact `Z^6` outer facet bounds on `W_R(p7)`, `lambda_min(Re G) > 0`,
         and sharp `||Re G - I_3/3||_F^2` rational upper bound).
  Sec 6. 36 hostile negative controls (every mutation must raise VerifyError).

Run:
  /usr/bin/python3 -B verify_peres33_p7_r8.py [--write-summary results/peres33_p7_exact_summary_r8.json]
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
from collections import Counter
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: verify_peres33_p7_r8.py requires assertions enabled (forbids -O / PYTHONOPTIMIZE).")

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
CERT_P7_PATH = os.path.join(HERE, "certs", "cert_peres33_p7_allstate_r8.json.gz")
CERT_BW_PATH = os.path.join(HERE, "certs", "cert_b6_and_wgeom_r8.json.gz")

REF_PINS = {
    "peres33_7x7_game": (
        os.path.join(REPO, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json"),
        10359,
        "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb",
    ),
    "flagships_zsqrt2": (
        os.path.join(REPO, "round8", "hunt_alg_povm", "certs", "flagships_zsqrt2_r8.json.gz"),
        88825,
        "79b0a2a47910b957ed828cb197a332a68d967f2051910530e7fb3da291fae8bf",
    ),
    "peres33_emptyw_zsqrt2": (
        os.path.join(REPO, "round8", "hunt_alg_povm", "certs", "peres33_emptyw_zsqrt2_r8.json.gz"),
        373374,
        "cdaa89fb923692d9453f24c35a9a08d902184c31486ebe471729d1ff373e456f",
    ),
}

EXPECTED_SELFTEST_SPECS = {
    "b6": (6, [2, 3, 5, 6, 8, 9], 1, 9, 3),
    "b6_plus_B0": (7, [0, 2, 3, 5, 6, 8, 9], 1, 9, 3),
    "b6_plus_B1": (7, [1, 2, 3, 5, 6, 8, 9], 3, 12, 3),
    "b6_plus_B10": (7, [2, 3, 5, 6, 8, 9, 10], 6, 11, 1),
}

EXPECTED_WBOUND_D6 = {
    "G_00_ub": [1, 0, 0, 0, 0, 0],
    "neg_G_00_ub": [-1, 0, 0, 0, 0, 0],
    "2_Re_G_01_ub": [0, 0, 0, 1, 0, 0],
    "G_00_minus_G_11_ub": [1, -1, 0, 0, 0, 0],
    "2_sum_Re_offdiag_ub": [0, 0, 0, 1, 1, 1],
    "neg_2_sum_Re_offdiag_ub": [0, 0, 0, -1, -1, -1],
}


class VerifyError(ValueError):
    """Raised on any schema, type, arithmetic, or mathematical failure."""


def req(cond, msg):
    if not cond:
        raise VerifyError(msg)


def is_int(x):
    return type(x) is int


def exact_int_list(x, exp):
    return type(x) is list and len(x) == len(exp) and all(is_int(a) and a == b for a, b in zip(x, exp))


def is_bool(x):
    return type(x) is bool


def req_keys(obj, expected, label):
    req(type(obj) is dict, f"{label}: expected dict")
    got = set(obj.keys())
    req(got == expected, f"{label}: key mismatch got={sorted(got)} expected={sorted(expected)}")


def strict_json_loads(text):
    def no_dup(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise VerifyError(f"duplicate JSON key: {k!r}")
            out[k] = v
        return out

    def no_flt(tok):
        raise VerifyError(f"floating-point literal forbidden: {tok!r}")

    def no_cst(tok):
        raise VerifyError(f"JSON constant forbidden: {tok!r}")

    return json.loads(text, object_pairs_hook=no_dup, parse_float=no_flt, parse_constant=no_cst)


def load_strict_json(path):
    with open(path, "rb") as f:
        raw = f.read()
    return strict_json_loads(raw.decode("utf-8")), len(raw), hashlib.sha256(raw).hexdigest()


def load_strict_gz(path):
    with open(path, "rb") as f:
        raw = f.read()
    text = gzip.decompress(raw).decode("utf-8")
    return strict_json_loads(text), len(raw), hashlib.sha256(raw).hexdigest()


def fmt_dec_floor(fr, digits=9):
    scale = 10 ** digits
    neg = fr < 0
    if neg:
        fr = -fr
    scaled = (fr.numerator * scale) // fr.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled > 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_dec_ceil(fr, digits=9):
    req(fr >= 0, "fmt_dec_ceil expects nonneg")
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator - 1) // fr.denominator
    req(Fraction(scaled, scale) >= fr, "ceil invariant")
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def isqrt_ceil_frac(fr, digits=9):
    """Exact decimal ceiling of sqrt(fr) for fr >= 0 with zero floats."""
    req(fr >= 0, "sqrt of negative")
    scale = 10 ** digits
    # Need k >= scale * sqrt(num / den)  <=>  k^2 * den >= num * scale^2
    lhs_target = fr.numerator * scale * scale
    den = fr.denominator
    q = (lhs_target + den - 1) // den
    k = math.isqrt(q)
    while k * k * den < lhs_target:
        k += 1
    req(k * k * den >= lhs_target, "sqrt ceil failed")
    whole, frac = divmod(k, scale)
    return f"{whole}.{frac:0{digits}d}"


def popcount(x):
    return bin(x).count("1")


# ==============================================================================
# Exact Z[sqrt(2)] and Q(sqrt(2)) arithmetic
# ==============================================================================
Z0 = (0, 0)
Q0 = (Fraction(0), Fraction(0))


def z2_parse(pair, label="z2"):
    req(type(pair) is list and len(pair) == 2 and is_int(pair[0]) and is_int(pair[1]), f"{label}: bad z2")
    return (pair[0], pair[1])


def z2_vec_parse(vec, label="z2_vec"):
    req(type(vec) is list and len(vec) == 3, f"{label}: bad len")
    return (z2_parse(vec[0], label), z2_parse(vec[1], label), z2_parse(vec[2], label))


def z2_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def z2_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def z2_mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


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
    return x != Z0 and z2_ge0(x)


def z2_dot(u, v):
    s = Z0
    for i in range(3):
        s = z2_add(s, z2_mul(u[i], v[i]))
    return s


def z2_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )


def z2_par(u, v):
    return z2_cross(u, v) == (Z0, Z0, Z0)


def z2_gcd_red(u):
    g = 0
    for a, b in u:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        u = tuple((a // g, b // g) for a, b in u)
    while u != (Z0, Z0, Z0) and all(a % 2 == 0 for a, b in u):
        u = tuple((b, a // 2) for a, b in u)
    for x in u:
        if x != Z0:
            if not z2_gt0(x):
                u = tuple((-a, -b) for a, b in u)
            break
    return u


def q2_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def q2_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def q2_mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q2_inv(a):
    x, y = a
    d = x * x - 2 * y * y
    req(d != 0, "q2 division by zero")
    return (x / d, -y / d)


def q2_rank(rows):
    """Exact Gaussian elimination rank over Q(sqrt(2))."""
    if not rows:
        return 0
    nr = len(rows)
    nc = len(rows[0])
    A = [[(Fraction(e[0]), Fraction(e[1])) for e in r] for r in rows]
    rk = 0
    for col in range(nc):
        piv = -1
        for r in range(rk, nr):
            if A[r][col] != Q0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        invp = q2_inv(A[rk][col])
        for c in range(col, nc):
            A[rk][c] = q2_mul(A[rk][c], invp)
        for r in range(nr):
            if r != rk and A[r][col] != Q0:
                fac = A[r][col]
                for c in range(col, nc):
                    A[r][c] = q2_sub(A[r][c], q2_mul(fac, A[rk][c]))
        rk += 1
    return rk


def h6_parse_int(h, label="h6"):
    req(type(h) is list and len(h) == 6 and all(is_int(x) for x in h), f"{label}: expected 6 ints")
    return tuple(h)


def h6_quad_z2(h, u, v):
    h00, h11, h22, h01, h02, h12 = h
    M = ((h00, h01, h02), (h01, h11, h12), (h02, h12, h22))
    s = Z0
    for i in range(3):
        ui = u[i]
        if ui == Z0:
            continue
        r0 = r1 = 0
        for j in range(3):
            mij = M[i][j]
            if mij != 0:
                vj = v[j]
                if vj != Z0:
                    r0 += mij * vj[0]
                    r1 += mij * vj[1]
        if r0 or r1:
            s = z2_add(s, z2_mul(ui, (r0, r1)))
    return s


def h6_plane_psd_z2(h, u1, u2):
    q11 = h6_quad_z2(h, u1, u1)
    if not z2_ge0(q11):
        return False
    q22 = h6_quad_z2(h, u2, u2)
    if not z2_ge0(q22):
        return False
    q12 = h6_quad_z2(h, u1, u2)
    return z2_ge0(z2_sub(z2_mul(q11, q22), z2_mul(q12, q12)))


def h6z2_quad(h, u, v):
    h00, h11, h22, h01, h02, h12 = h
    M = ((h00, h01, h02), (h01, h11, h12), (h02, h12, h22))
    s = Z0
    for i in range(3):
        if u[i] == Z0:
            continue
        row = Z0
        for j in range(3):
            if M[i][j] != Z0 and v[j] != Z0:
                row = z2_add(row, z2_mul(M[i][j], v[j]))
        if row != Z0:
            s = z2_add(s, z2_mul(u[i], row))
    return s


def h6z2_plane_psd_rank(h, u1, u2):
    """Return (is_psd, rank, q11, q12, q22) for 2x2 real symmetric restriction over Z[sqrt(2)]."""
    q11 = h6z2_quad(h, u1, u1)
    q12 = h6z2_quad(h, u1, u2)
    q22 = h6z2_quad(h, u2, u2)
    det = z2_sub(z2_mul(q11, q22), z2_mul(q12, q12))
    psd = z2_ge0(q11) and z2_ge0(q22) and z2_ge0(det)
    if q11 == Z0 and q22 == Z0 and q12 == Z0:
        rk = 0
    elif z2_gt0(det):
        rk = 2
    else:
        rk = 1
    return psd, rk, q11, q12, q22


def bareiss_spd_3x3(h):
    """Exact pure-integer Sylvester leading principal minors for 3x3 symmetric SPD."""
    h00, h11, h22, h01, h02, h12 = h
    if h00 <= 0:
        return False
    m2 = h00 * h11 - h01 * h01
    if m2 <= 0:
        return False
    m3 = (h00 * (h11 * h22 - h12 * h12)
          - h01 * (h01 * h22 - h12 * h02)
          + h02 * (h01 * h12 - h11 * h02))
    return m3 > 0


def all_minors_psd_3x3(h):
    """Necessary & sufficient PSD check for 3x3 integer symmetric matrix (all 7 principal minors >= 0)."""
    h00, h11, h22, h01, h02, h12 = h
    if h00 < 0 or h11 < 0 or h22 < 0:
        return False
    if h00 * h11 - h01 * h01 < 0:
        return False
    if h00 * h22 - h02 * h02 < 0:
        return False
    if h11 * h22 - h12 * h12 < 0:
        return False
    m3 = (h00 * (h11 * h22 - h12 * h12)
          - h01 * (h01 * h22 - h12 * h02)
          + h02 * (h01 * h12 - h11 * h02))
    return m3 >= 0


def h6_conj(h, perm, sgns):
    M = ((h[0], h[3], h[4]), (h[3], h[1], h[5]), (h[4], h[5], h[2]))
    O = [[0] * 3 for _ in range(3)]
    for i in range(3):
        pi, si = perm[i], sgns[i]
        for j in range(3):
            O[i][j] = si * sgns[j] * M[pi][perm[j]]
    return (O[0][0], O[1][1], O[2][2], O[0][1], O[0][2], O[1][2])


def check_onb_z2(bas, label):
    req(len(bas) == 3, f"{label}: need 3 rays")
    for a in range(3):
        n2 = z2_dot(bas[a], bas[a])
        req(z2_gt0(n2), f"{label}[{a}]: zero vector")
        for b in range(a + 1, 3):
            req(z2_dot(bas[a], bas[b]) == Z0, f"{label}[{a},{b}]: not orthogonal")


def w_to_idx(w, m=7):
    req(type(w) is list and len(w) == m and all(is_int(a) and 0 <= a < 3 for a in w), "bad word")
    idx = 0
    for a in w:
        idx = 3 * idx + a
    return idx


def idx_to_w(idx, m=7):
    out = [0] * m
    for k in range(m - 1, -1, -1):
        out[k] = idx % 3
        idx //= 3
    return tuple(out)


def apply_so3_vec(v, perm, sgns):
    return tuple((sgns[i] * v[perm[i]][0], sgns[i] * v[perm[i]][1]) for i in range(3))


# ==============================================================================
# Build Peres-33 p7 context + Sec 1 (Game Witness & Symmetry)
# ==============================================================================
def build_p7_context_and_verify_sec1(cert_p7):
    # Pin all read-only frozen Wave 1 artifacts
    pin_info = {}
    for k, (path, exp_sz, exp_sha) in REF_PINS.items():
        req(os.path.isfile(path), f"missing read-only ref {k}: {path}")
        with open(path, "rb") as f:
            raw = f.read()
        sha = hashlib.sha256(raw).hexdigest()
        req(len(raw) == exp_sz and sha == exp_sha, f"ref pin mismatch for {k}: sz={len(raw)} sha={sha}")
        pin_info[k] = {"bytes": len(raw), "sha256": sha}

    game, _, _ = load_strict_json(REF_PINS["peres33_7x7_game"][0])
    req(game.get("kind") == "peres33_real_7x7_game_zsqrt2_r8", "bad ref game kind")
    req(game.get("shape") == [7, 7] and game.get("product") == 49, "bad ref game shape")
    req(game.get("alice_peres33_basis_indices") == [0, 11, 15, 10, 13, 12, 14], "bad alice indices")
    req(game.get("bob_peres33_basis_indices_first6") == [2, 3, 8, 9, 5, 6], "bad bob indices")

    req(cert_p7["reference_game_sha256"] == REF_PINS["peres33_7x7_game"][2], "cert game sha pin mismatch")
    req(exact_int_list(cert_p7["alice_peres33_basis_indices"], game["alice_peres33_basis_indices"]), "cert alice idx mismatch")
    req(type(cert_p7["alice_z2"]) is list and cert_p7["alice_z2"] == game["alice_z2"], "cert alice_z2 != ref game alice_z2")
    for _bas in cert_p7["alice_z2"]:
        req(type(_bas) is list and len(_bas) == 3, "cert alice_z2 shape")
        for _v in _bas:
            z2_vec_parse(_v, "cert alice_z2")

    p7_z = []
    for x, bas_raw in enumerate(game["alice_z2"]):
        req(type(bas_raw) is list and len(bas_raw) == 3, f"alice[{x}] len")
        bas = tuple(z2_vec_parse(v, f"alice[{x}]") for v in bas_raw)
        check_onb_z2(bas, f"alice[{x}]")
        p7_z.append(bas)
    rays_z = [v for bas in p7_z for v in bas]
    req(len(rays_z) == 21, "expected 21 rays")
    for i in range(21):
        for j in range(i + 1, 21):
            req(not z2_par(rays_z[i], rays_z[j]), f"parallel rays {i},{j}")

    plane_z = [(rays_z[3 * (r // 3) + (r % 3 + 1) % 3],
                rays_z[3 * (r // 3) + (r % 3 + 2) % 3]) for r in range(21)]

    # Build all 85 special lines exhaustively
    lines_z = []
    lines_inc = []
    for i in range(21):
        for j in range(i + 1, 21):
            u = z2_gcd_red(z2_cross(rays_z[i], rays_z[j]))
            req(u != (Z0, Z0, Z0), "zero cross")
            if not any(z2_par(u, p) for p in lines_z):
                inc = frozenset(r for r in range(21) if z2_dot(u, rays_z[r]) == Z0)
                req(len(inc) >= 2, "bad inc")
                lines_z.append(u)
                lines_inc.append(inc)
    nl = len(lines_z)
    ng = nl + 21
    inc_hist = dict(sorted(Counter(len(s) for s in lines_inc).items()))
    req(nl == 85 and ng == 106 and inc_hist == {2: 36, 3: 40, 4: 9}, f"unexpected lines: nl={nl} hist={inc_hist}")
    req(sum(math.comb(len(s), 2) for s in lines_inc) == math.comb(21, 2), "double-count failed")

    # Build SO(3, Z) (24 elements) and verify group axioms + exact equivariance
    so3 = []
    so3_mats = []
    for perm in itertools.permutations(range(3)):
        for sgns in itertools.product((-1, 1), repeat=3):
            M = [[0] * 3 for _ in range(3)]
            for i in range(3):
                M[i][perm[i]] = sgns[i]
            det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                   - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                   + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
            if det == 1:
                # Check orthogonality M^T M == I_3
                for i in range(3):
                    for j in range(3):
                        req(sum(M[k][i] * M[k][j] for k in range(3)) == (1 if i == j else 0), "not orth")
                so3.append((perm, sgns))
                so3_mats.append(tuple(tuple(r) for r in M))
    req(len(so3) == 24, "expected 24 SO(3,Z)")
    mat_to_id = {m: i for i, m in enumerate(so3_mats)}
    id_mat = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    req(id_mat in mat_to_id, "missing identity")
    for a in range(24):
        Ma = so3_mats[a]
        inv_m = tuple(tuple(Ma[j][i] for j in range(3)) for i in range(3))
        req(inv_m in mat_to_id, "missing inverse")
        for b in range(24):
            Mb = so3_mats[b]
            prod = tuple(tuple(sum(Ma[i][k] * Mb[k][j] for k in range(3)) for j in range(3)) for i in range(3))
            req(prod in mat_to_id, "not closed")

    nw = 3 ** 7
    words = [idx_to_w(wi, 7) for wi in range(nw)]
    word_rids = [tuple(3 * x + w[x] for x in range(7)) for w in words]
    sym_w = []
    sym_g = []
    sym_r = []
    for perm, sgns in so3:
        rp = []
        for r in range(21):
            img = apply_so3_vec(rays_z[r], perm, sgns)
            hits = [j for j in range(21) if z2_par(img, rays_z[j])]
            req(len(hits) == 1, "ray not stabilized")
            rp.append(hits[0])
        req(len(set(rp)) == 21, "ray perm not bij")
        bp = [rp[3 * x] // 3 for x in range(7)]
        req(len(set(bp)) == 7, "basis perm not bij")
        for x in range(7):
            req(all(rp[3 * x + a] // 3 == bp[x] for a in range(3)), "basis broken")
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
        gp = []
        for k in range(nl):
            img = apply_so3_vec(lines_z[k], perm, sgns)
            hits = [j for j in range(nl) if z2_par(img, lines_z[j])]
            req(len(hits) == 1, "line not stabilized")
            jk = hits[0]
            # Exact incidence equivariance check
            req({rp[r] for r in lines_inc[k]} == set(lines_inc[jk]), "line inc equivariance fail")
            gp.append(jk)
        for r in range(21):
            gp.append(nl + rp[r])
        req(len(set(gp)) == ng, "gen perm not bij")
        sym_w.append(wp)
        sym_g.append(gp)
        sym_r.append(rp)

    # Verify generator word hit masks
    gen_inc = [set(s) for s in lines_inc] + [{r} for r in range(21)]
    word_gmask = [0] * nw
    for wi in range(nw):
        rs = set(word_rids[wi])
        gm = 0
        for g in range(ng):
            if gen_inc[g] & rs:
                gm |= (1 << g)
        word_gmask[wi] = gm

    # Verify upper-bound witness: Peres-33 7x7 = 49 exact over Q(sqrt(2))!
    bob_raw = game["bob_z2"]
    bob_wts_raw = game["bob_unit_weights"]
    req(type(bob_raw) is list and len(bob_raw) == 7, "bob len")
    req(type(bob_wts_raw) is list and len(bob_wts_raw) == 7, "bob wts len")
    bob_z = []
    bob_line_sets = []
    bob_cov_sets = []
    for y in range(7):
        bas_r = bob_raw[y]
        wts_r = bob_wts_raw[y]
        exp_out = 3 if y < 6 else 4
        req(type(bas_r) is list and len(bas_r) == exp_out and type(wts_r) is list and len(wts_r) == exp_out, f"bob[{y}] out")
        bas = tuple(z2_vec_parse(v, f"bob[{y}]") for v in bas_r)
        if y < 6:
            check_onb_z2(bas, f"bob[{y}]")
        # Exact completeness sum_o w_o (v_o v_o^T) / ||v_o||^2 == I_3 in Q(sqrt(2))!
        tot = [[Q0] * 3 for _ in range(3)]
        lids = []
        for o in range(exp_out):
            wpair = wts_r[o]
            req(type(wpair) is list and len(wpair) == 2 and is_int(wpair[0]) and is_int(wpair[1]) and wpair[0] > 0 and wpair[1] > 0, "bob wt")
            w_fr = (Fraction(wpair[0], wpair[1]), Fraction(0))
            v = bas[o]
            n2 = z2_dot(v, v)
            req(z2_gt0(n2), "bob zero vec")
            inv_n2 = q2_inv((Fraction(n2[0]), Fraction(n2[1])))
            coef = q2_mul(w_fr, inv_n2)
            for i in range(3):
                for j in range(3):
                    vij = z2_mul(v[i], v[j])
                    tot[i][j] = q2_add(tot[i][j], q2_mul(coef, (Fraction(vij[0]), Fraction(vij[1]))))
            hits = [k for k in range(nl) if z2_par(v, lines_z[k])]
            req(len(hits) == 1, f"bob[{y}][{o}] not a special line")
            lids.append(hits[0])
        for i in range(3):
            for j in range(3):
                exp_e = (Fraction(1), Fraction(0)) if i == j else Q0
                req(tot[i][j] == exp_e, f"bob[{y}] completeness fail at ({i},{j})")
        # Quantum win prob == 1 on every (x, y) under real |Phi_3> (F^T == F since real symmetric!):
        # P(a, b | x, y) = w_b * (<u_{x,a}, v_{y,b}>)^2 / (3 ||u||^2 ||v||^2) == 0 iff <u, v> == 0.
        for x in range(7):
            wp_sum = Q0
            for a in range(3):
                ua = p7_z[x][a]
                nu = z2_dot(ua, ua)
                inv_nu = q2_inv((Fraction(nu[0]), Fraction(nu[1])))
                for o in range(exp_out):
                    vo = bas[o]
                    dp = z2_dot(ua, vo)
                    if dp != Z0:  # accepted by predicate!
                        nv = z2_dot(vo, vo)
                        inv_nv = q2_inv((Fraction(nv[0]), Fraction(nv[1])))
                        w_fr = (Fraction(wts_r[o][0], wts_r[o][1]), Fraction(0))
                        dp2 = z2_mul(dp, dp)
                        term = q2_mul(w_fr, q2_mul((Fraction(dp2[0], 3), Fraction(dp2[1], 3)), q2_mul(inv_nu, inv_nv)))
                        wp_sum = q2_add(wp_sum, term)
            req(wp_sum == (Fraction(1), Fraction(0)), f"quantum win prob != 1 at ({x},{y})")
        em = 0
        for lid in lids:
            em |= (1 << lid)
        cov = {wi for wi in range(nw) if (em & word_gmask[wi]) == em}
        bob_z.append(bas)
        bob_line_sets.append(frozenset(lids))
        bob_cov_sets.append(cov)

    cov_counts = [len(s) for s in bob_cov_sets]
    req(cov_counts == [855, 855, 855, 855, 855, 855, 747], f"bob cov mismatch: {cov_counts}")
    union_cov = set().union(*bob_cov_sets)
    req(len(union_cov) == nw, "uncovered Alice word in Peres-33 7x7!")
    drop1 = [nw - len(set().union(*(bob_cov_sets[j] for j in range(7) if j != y))) for y in range(7)]
    req(drop1 == [36, 36, 36, 36, 36, 36, 48], f"drop1 mismatch: {drop1}")
    mult_hist = dict(sorted(Counter(sum(1 for y in range(7) if wi in bob_cov_sets[y]) for wi in range(nw)).items()))
    req(mult_hist == {1: 264, 2: 648, 3: 807, 4: 444, 5: 24}, f"mult hist mismatch: {mult_hist}")

    # Reversed 7x7 game (2,916 = 3^6 * 4 Bob words all excluded by Alice's p7!)
    rev_tot = 0
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        rev_tot += 1
        bvecs = [bob_z[y][bw[y]] for y in range(7)]
        excl = False
        for x in range(7):
            if all(any(z2_dot(p7_z[x][a], bv) == Z0 for bv in bvecs) for a in range(3)):
                excl = True
                break
        req(excl, f"rev word not excluded: {bw}")
    req(rev_tot == 2916, "rev_tot != 2916")

    ctx = {
        "p7_z": p7_z,
        "rays_z": rays_z,
        "plane_z": plane_z,
        "lines_z": lines_z,
        "lines_inc": lines_inc,
        "nl": nl,
        "ng": ng,
        "so3": so3,
        "sym_w": sym_w,
        "sym_g": sym_g,
        "nw": nw,
        "words": words,
        "word_rids": word_rids,
        "word_gmask": word_gmask,
        "bob_z": bob_z,
        "bob_line_sets": bob_line_sets,
        "bob_cov_sets": bob_cov_sets,
        "game": game,
    }
    summary = {
        "ref_pins": pin_info,
        "nr": 21,
        "nl": nl,
        "ng": ng,
        "inc_hist": {str(k): v for k, v in inc_hist.items()},
        "so3z_order": 24,
        "game_fwd_covered": nw,
        "game_rev_covered": rev_tot,
        "game_bob_cov_counts": cov_counts,
        "game_drop1_uncovered": drop1,
        "game_mult_hist": {str(k): v for k, v in mult_hist.items()},
    }
    return ctx, summary


# ==============================================================================
# Sec 2: Word cuts & Separators
# ==============================================================================
def verify_word_cut_pool(wc_raw, ctx, label="word_cuts"):
    req(type(wc_raw) is list and len(wc_raw) >= 1, f"{label}: empty")
    nw = ctx["nw"]
    word_rids = ctx["word_rids"]
    plane_z = ctx["plane_z"]
    parsed = []
    max_bits = 0
    uniq_words = set()
    for cid, wc in enumerate(wc_raw):
        req_keys(wc, {"word_idx", "h6"}, f"{label}[{cid}]")
        wi = wc["word_idx"]
        req(is_int(wi) and 0 <= wi < nw, f"{label}[{cid}]: bad word_idx")
        h6 = h6_parse_int(wc["h6"], f"{label}[{cid}].h6")
        for r in word_rids[wi]:
            u1, u2 = plane_z[r]
            req(h6_plane_psd_z2(h6, u1, u2), f"{label}[{cid}] failed plane PSD on r={r}")
        max_bits = max(max_bits, max(abs(x).bit_length() for x in h6))
        uniq_words.add(wi)
        parsed.append((wi, h6))
    return parsed, max_bits, len(uniq_words)


def verify_sec2_separators(cert_p7, ctx):
    req_keys(cert_p7, {
        "schema", "config_name", "reference_game_relpath", "reference_game_sha256",
        "alice_peres33_basis_indices", "alice_z2", "word_cuts", "separators",
        "thm_p1_orb27", "thm_p2_fcov7",
    }, "cert_p7")
    req(cert_p7["schema"] == "pc1816.r8.peres33_p7_allstate.v1", "bad cert_p7 schema")
    req(type(cert_p7["config_name"]) is str and type(cert_p7["reference_game_relpath"]) is str, "bad metadata")

    word_cuts, max_bits_wc, n_uniq_wc_words = verify_word_cut_pool(cert_p7["word_cuts"], ctx, "p7.word_cuts")
    n_wc = len(word_cuts)
    seps_raw = cert_p7["separators"]
    req(type(seps_raw) is list and len(seps_raw) >= 1, "empty separators")

    nl = ctx["nl"]
    ng = ctx["ng"]
    lines_z = ctx["lines_z"]
    plane_z = ctx["plane_z"]
    so3 = ctx["so3"]
    sym_g = ctx["sym_g"]

    # Cache conjugated word cuts (cid, hi) -> h6
    conj_cache = {}
    def get_conj(cid, hi):
        key = (cid, hi)
        v = conj_cache.get(key)
        if v is None:
            perm, sgns = so3[hi]
            v = h6_conj(word_cuts[cid][1], perm, sgns)
            conj_cache[key] = v
        return v

    sep_masks = []
    sep_sym_masks = []
    used_cids = set()
    max_bits_hc = 0
    max_bits_wt = 0
    for sid, sp in enumerate(seps_raw):
        req_keys(sp, {"gens", "h6", "comb"}, f"sep[{sid}]")
        gens = sp["gens"]
        req(type(gens) is list and len(gens) >= 1, f"sep[{sid}].gens empty")
        em = 0
        seen_g = set()
        for g in gens:
            req(is_int(g) and 0 <= g < ng and g not in seen_g, f"sep[{sid}]: bad/dup gen {g!r}")
            seen_g.add(g)
            em |= (1 << g)
        h6 = h6_parse_int(sp["h6"], f"sep[{sid}].h6")
        max_bits_hc = max(max_bits_hc, max(abs(x).bit_length() for x in h6))
        for g in gens:
            if g < nl:
                req(z2_ge0(h6_quad_z2(h6, lines_z[g], lines_z[g])), f"sep[{sid}] line {g} < 0")
            else:
                u1, u2 = plane_z[g - nl]
                req(h6_plane_psd_z2(h6, u1, u2), f"sep[{sid}] plane {g-nl} not PSD")
        comb = sp["comb"]
        req(type(comb) is list and len(comb) >= 1, f"sep[{sid}].comb empty")
        s0 = s1 = s2 = s3 = s4 = s5 = 0
        seen_cs = set()
        for ent in comb:
            req(type(ent) is list and len(ent) == 3 and all(is_int(x) for x in ent), f"sep[{sid}].comb entry")
            cid, hi, wt = ent
            req(0 <= cid < n_wc and 0 <= hi < 24 and wt > 0, f"sep[{sid}].comb bounds")
            req((cid, hi) not in seen_cs, f"sep[{sid}].comb dup (cid,sym)")
            seen_cs.add((cid, hi))
            used_cids.add(cid)
            max_bits_wt = max(max_bits_wt, wt.bit_length())
            c = get_conj(cid, hi)
            s0 += wt * c[0]; s1 += wt * c[1]; s2 += wt * c[2]
            s3 += wt * c[3]; s4 += wt * c[4]; s5 += wt * c[5]
        M = (-(h6[0] + s0), -(h6[1] + s1), -(h6[2] + s2), -(h6[3] + s3), -(h6[4] + s4), -(h6[5] + s5))
        req(bareiss_spd_3x3(M), f"sep[{sid}] FAILED strict 3x3 Bareiss SPD!")
        sep_masks.append(em)
        imgs = []
        for hi in range(24):
            gp = sym_g[hi]
            im = 0
            for g in gens:
                im |= (1 << gp[g])
            imgs.append(im)
        sep_sym_masks.append(imgs)

    req(len(used_cids) == n_wc, f"unused base word_cuts: {n_wc - len(used_cids)}")
    return sep_masks, sep_sym_masks, {
        "n_base_word_cuts": n_wc,
        "n_unique_cut_words": n_uniq_wc_words,
        "n_separators": len(seps_raw),
        "max_bits_word_cut": max_bits_wc,
        "max_bits_h_cone": max_bits_hc,
        "max_bits_comb_wt": max_bits_wt,
    }


# ==============================================================================
# Sec 3: Theorem P1 (orb 27 hypergraph + 25-word pigeonhole) & Theorem P3 (rigidity)
# ==============================================================================
def verify_sec3_thm_p1_p3(p1, ctx, sep_sym_masks, used_sids):
    req_keys(p1, {
        "seed_word", "tet_seed_words", "infeas_pair_orbits",
        "infeas_triple_orbits", "rank2_line_pair_refs",
    }, "thm_p1")
    req(exact_int_list(p1["seed_word"], [0, 0, 1, 0, 1, 1, 1]), "thm_p1: wrong seed_word")
    _tsw = p1["tet_seed_words"]
    req(type(_tsw) is list and len(_tsw) == 3
        and exact_int_list(_tsw[0], [0, 0, 0, 0, 0, 1, 1])
        and exact_int_list(_tsw[1], [0, 0, 0, 0, 1, 1, 1])
        and exact_int_list(_tsw[2], [0, 0, 0, 1, 1, 1, 1]), "thm_p1: wrong tet seeds")

    sym_w = ctx["sym_w"]
    word_gmask = ctx["word_gmask"]
    ng = ctx["ng"]
    nl = ctx["nl"]
    ALL_G = (1 << ng) - 1
    n_sep = len(sep_sym_masks)

    seed_wi = w_to_idx(p1["seed_word"])
    o27 = sorted({wp[seed_wi] for wp in sym_w})
    req(len(o27) == 24, "orb 27 size != 24")
    wi2idx = {w: i for i, w in enumerate(o27)}
    o27_gm = [word_gmask[w] for w in o27]

    def expand_orbit(sub):
        return {tuple(sorted(wi2idx[sym_w[hi][o27[i]]] for i in sub)) for hi in range(24)}

    # Check 7 pair orbits
    pair_refs = p1["infeas_pair_orbits"]
    req(type(pair_refs) is list and len(pair_refs) == 7, "expected 7 pair orbits")
    infeas_pairs = set()
    for ent in pair_refs:
        req_keys(ent, {"subset", "sep_id", "sym"}, "p1.pair")
        sub, sid, hi = ent["subset"], ent["sep_id"], ent["sym"]
        req(type(sub) is list and len(sub) == 2 and all(is_int(x) and 0 <= x < 24 for x in sub) and sub[0] < sub[1], "bad pair sub")
        req(is_int(sid) and 0 <= sid < n_sep and is_int(hi) and 0 <= hi < 24, "bad pair ref")
        em = o27_gm[sub[0]] & o27_gm[sub[1]]
        req((em & sep_sym_masks[sid][hi]) == em, f"pair {sub} not covered by sep {sid}@{hi}")
        used_sids.add(sid)
        infeas_pairs.update(expand_orbit(sub))
    all_pairs = {(i, j) for i in range(24) for j in range(i + 1, 24)}
    feas_pairs = all_pairs - infeas_pairs
    req(len(infeas_pairs) == 96 and len(feas_pairs) == 180, f"pairs mismatch: inf={len(infeas_pairs)} feas={len(feas_pairs)}")

    # Check 19 triple orbits
    tri_refs = p1["infeas_triple_orbits"]
    req(type(tri_refs) is list and len(tri_refs) == 19, "expected 19 triple orbits")
    infeas_tris = set()
    for ent in tri_refs:
        req_keys(ent, {"subset", "sep_id", "sym"}, "p1.triple")
        sub, sid, hi = ent["subset"], ent["sep_id"], ent["sym"]
        req(type(sub) is list and len(sub) == 3 and all(is_int(x) and 0 <= x < 24 for x in sub) and sub[0] < sub[1] < sub[2], "bad tri sub")
        req(is_int(sid) and 0 <= sid < n_sep and is_int(hi) and 0 <= hi < 24, "bad tri ref")
        em = o27_gm[sub[0]] & o27_gm[sub[1]] & o27_gm[sub[2]]
        req((em & sep_sym_masks[sid][hi]) == em, f"triple {sub} not covered by sep {sid}@{hi}")
        used_sids.add(sid)
        infeas_tris.update(expand_orbit(sub))

    cand_tris = {(i, j, k) for i in range(24) for j in range(i + 1, 24) if (i, j) in feas_pairs
                 for k in range(j + 1, 24) if (i, k) in feas_pairs and (j, k) in feas_pairs}
    feas_tris = cand_tris - infeas_tris
    req(len(feas_tris) == 64, f"expected 64 feas triples, got {len(feas_tris)}")

    # Exhaustive pure-combinatorial enumeration of ALL 4-subsets & 5-subsets!
    feas_quads = []
    for i, j, k in sorted(feas_tris):
        for l in range(k + 1, 24):
            if (i, j, l) in feas_tris and (i, k, l) in feas_tris and (j, k, l) in feas_tris:
                feas_quads.append((i, j, k, l))
    req(len(feas_quads) == 6, f"expected 6 feas quads, got {len(feas_quads)}")
    # Pairwise disjoint partitioning all 24 words of orb 27!
    flat_q = [x for q in feas_quads for x in q]
    req(len(flat_q) == 24 and set(flat_q) == set(range(24)), "feas quads do not partition orb 27!")
    # Zero 5-subsets (automatic from disjoint 4-sets, double-checked exhaustively)
    fq_set = set(feas_quads)
    for q in feas_quads:
        for m_ in range(24):
            if m_ not in q:
                s5 = tuple(sorted(q + (m_,)))
                req(not all(s5[:t] + s5[t + 1:] in fq_set for t in range(5)), "unexpected feas 5-set!")

    # Each 4-set has |E(S_y)| == 3 lines (0 planes) matching Bob's exact 6 ONBs b6!
    quad_line_sets = []
    for q in feas_quads:
        em = o27_gm[q[0]] & o27_gm[q[1]] & o27_gm[q[2]] & o27_gm[q[3]]
        gens = [g for g in range(ng) if (em >> g) & 1]
        req(len(gens) == 3 and all(g < nl for g in gens), f"quad {q} gens != 3 lines: {gens}")
        quad_line_sets.append(frozenset(gens))
    req(set(quad_line_sets) == set(ctx["bob_line_sets"][:6]), "unique 6 quads != Bob b6 ONBs!")

    # Verify the 3 rank-2 line-pair separators kill every E(S_y u {w*}) for all 48 tetrahedron words!
    r2_refs = p1["rank2_line_pair_refs"]
    req(type(r2_refs) is list and len(r2_refs) == 3, "expected 3 rank-2 pair refs")
    r2_covered_masks = set()
    sym_g = ctx["sym_g"]
    for ent in r2_refs:
        req_keys(ent, {"gens", "sep_id", "sym"}, "p1.r2")
        gs, sid, hi = ent["gens"], ent["sep_id"], ent["sym"]
        req(type(gs) is list and len(gs) == 2 and all(is_int(g) and 0 <= g < nl for g in gs) and gs[0] < gs[1], "bad r2 gens")
        req(is_int(sid) and 0 <= sid < n_sep and is_int(hi) and 0 <= hi < 24, "bad r2 ref")
        em = (1 << gs[0]) | (1 << gs[1])
        req((em & sep_sym_masks[sid][hi]) == em, f"r2 {gs} not covered by sep {sid}@{hi}")
        used_sids.add(sid)
        for h2 in range(24):
            gp = sym_g[h2]
            r2_covered_masks.add((1 << gp[gs[0]]) | (1 << gp[gs[1]]))

    tet_words = set()
    for sw in p1["tet_seed_words"]:
        swi = w_to_idx(sw)
        tet_words.update(wp[swi] for wp in sym_w)
    req(len(tet_words) == 48 and not (tet_words & set(o27)), "tet words != 48 disjoint from orb 27")
    for ls in quad_line_sets:
        em4 = 0
        for g in ls:
            em4 |= (1 << g)
        for tw in tet_words:
            em5 = em4 & word_gmask[tw]
            req(popcount(em5) <= 2, f"S_y u {{tw}} has >2 lines!")
            if em5 != 0:
                # Must be subset of at least one certified rank-2 mask
                req(any((em5 & rm) == em5 for rm in r2_covered_masks), f"em5 not covered by r2 sep")

    # Theorem P3: exact linear algebra check over Q(sqrt(2)) that a complex Hermitian 3x3 G (Tr G = 1)
    # diagonal in all 6 ONBs b6 (i.e., <v_{y,a} | G | v_{y,b}> == 0 for all a < b, y = 0..5)
    # forces BOTH Re(G) = I_3/3 AND Im(G) = 0 uniquely!
    # 8 traceless real variables of H_3(C): (d0=G00-G22, d1=G11-G22, r01, r02, r12, i01, i02, i12)
    # Note for real vectors u, v: <u | G | v> = u^T Re(G) v + i * u^T Im(G) v.
    # For G = G22*I + diag(d0, d1, 0) + Re_off + i*Im_off, u^T I v = 0 since u perp v!
    re_rows = []
    im_rows = []
    for y in range(6):
        bas = ctx["bob_z"][y]
        for a in range(3):
            u = bas[a]
            for b in range(a + 1, 3):
                v = bas[b]
                re_rows.append([
                    z2_mul(u[0], v[0]),
                    z2_mul(u[1], v[1]),
                    z2_add(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
                    z2_add(z2_mul(u[0], v[2]), z2_mul(u[2], v[0])),
                    z2_add(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
                ])
                im_rows.append([
                    z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
                    z2_sub(z2_mul(u[0], v[2]), z2_mul(u[2], v[0])),
                    z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
                ])
    rk_re = q2_rank(re_rows)
    rk_im = q2_rank(im_rows)
    req(rk_re == 5 and rk_im == 3, f"Thm P3 rigidity rank failed: re={rk_re} im={rk_im}")

    return {
        "orb27_size": 24,
        "infeas_pairs": 96,
        "feas_pairs": 180,
        "feas_triples": 64,
        "feas_quads": 6,
        "feas_quints": 0,
        "tet_words_killed": 48,
        "pigeonhole_bound": "3 + 5*4 = 23 < 24 => min(p7) >= 7",
        "thm_p3_rigidity_ranks": {"re": rk_re, "im": rk_im, "total": rk_re + rk_im},
    }


# ==============================================================================
# Sec 4: Theorem P2 (Exact all-state fractional cover f_cov(p7, G) = 7)
# ==============================================================================
def verify_sec4_thm_p2(p2, ctx, sep_sym_masks, used_sids):
    req_keys(p2, {"orbits", "den", "total_weight", "tau_num", "tree"}, "thm_p2")
    orbs_raw = p2["orbits"]
    req(type(orbs_raw) is list and len(orbs_raw) == 2, "thm_p2: expected 2 orbits")
    den, tot_w, tau = p2["den"], p2["total_weight"], p2["tau_num"]
    req(is_int(den) and den == 24 and is_int(tot_w) and tot_w == 168 and is_int(tau) and tau == 25, "thm_p2: params mismatch")

    sym_w = ctx["sym_w"]
    sym_g = ctx["sym_g"]
    word_gmask = ctx["word_gmask"]
    ng = ctx["ng"]
    n_sep = len(sep_sym_masks)

    exp_orbs = [([0, 0, 1, 0, 1, 1, 1], 6, 24), ([0, 0, 0, 0, 1, 1, 1], 1, 24)]
    q_words = []
    q_w = []
    for o_ent, (esw, ewt, esz) in zip(orbs_raw, exp_orbs):
        req_keys(o_ent, {"seed_word", "weight", "expected_size"}, "thm_p2.orb")
        req(exact_int_list(o_ent["seed_word"], esw) and is_int(o_ent["weight"]) and o_ent["weight"] == ewt
            and is_int(o_ent["expected_size"]) and o_ent["expected_size"] == esz, "thm_p2.orb spec")
        swi = w_to_idx(esw)
        orb = sorted({wp[swi] for wp in sym_w})
        req(len(orb) == esz, "orb size mismatch")
        q_words.extend(orb)
        q_w.extend([ewt] * esz)
    nq = len(q_words)
    req(nq == 48 and len(set(q_words)) == 48 and sum(q_w) == tot_w, "support words mismatch")
    wi2qi = {w: i for i, w in enumerate(q_words)}
    q_gm = [word_gmask[w] for w in q_words]

    # Precompute SO(3,Z) action on q-indices 0..47
    sym_q = [[wi2qi[sym_w[hi][q_words[qi]]] for qi in range(nq)] for hi in range(24)]

    def is_em_inv(em, H_grp):
        for hi in H_grp:
            if hi == 0:
                continue
            gp = sym_g[hi]
            img = 0
            x = em
            while x:
                lsb = x & -x
                img |= (1 << gp[lsb.bit_length() - 1])
                x ^= lsb
            if img != em:
                return False
        return True

    def is_rem_inv(rm, H_grp):
        for hi in H_grp:
            if hi == 0:
                continue
            qp = sym_q[hi]
            img = 0
            x = rm
            while x:
                lsb = x & -x
                img |= (1 << qp[lsb.bit_length() - 1])
                x ^= lsb
            if img != rm:
                return False
        return True

    counts = {"B": 0, "C": 0, "W": 0}
    max_depth = 0
    max_w_pruned = 0

    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4000))

    def walk(node, cur_em, cur_w, rem_mask, H_grp, depth):
        nonlocal max_depth, max_w_pruned
        if depth > max_depth:
            max_depth = depth
        req(type(node) is list and len(node) >= 1 and type(node[0]) is str, "bad tree node")
        # Check H_grp invariance explicitly when |H_grp| > 1
        if len(H_grp) > 1:
            req(is_em_inv(cur_em, H_grp), "cur_em not H-invariant")
            req(is_rem_inv(rem_mask, H_grp), "rem_mask not H-invariant")
        # Deterministic auto-absorption of undecided words already hit by ALL of cur_em
        x = rem_mask
        while x:
            lsb = x & -x
            qi = lsb.bit_length() - 1
            if (cur_em & q_gm[qi]) == cur_em:
                cur_w += q_w[qi]
                rem_mask ^= lsb
            x ^= lsb
        tag = node[0]
        if tag == "W":
            req(len(node) == 1, "bad W leaf")
            rem_sum = 0
            x = rem_mask
            while x:
                lsb = x & -x
                rem_sum += q_w[lsb.bit_length() - 1]
                x ^= lsb
            ub = cur_w + rem_sum
            req(ub < tau, f"W leaf invalid: ub={ub} >= tau={tau}")
            if ub > max_w_pruned:
                max_w_pruned = ub
            counts["W"] += 1
            return
        if tag == "C":
            req(len(node) == 3 and is_int(node[1]) and is_int(node[2]), "bad C leaf")
            sid, hi = node[1], node[2]
            req(0 <= sid < n_sep and 0 <= hi < 24, "C leaf bounds")
            req((cur_em & sep_sym_masks[sid][hi]) == cur_em, f"C leaf not contained in sep {sid}@{hi}")
            used_sids.add(sid)
            counts["C"] += 1
            return
        if tag == "B":
            req(len(node) == 4 and is_int(node[1]), "bad B node")
            qi0 = node[1]
            req(0 <= qi0 < nq and ((rem_mask >> qi0) & 1) == 1, f"B node qi0={qi0} not in rem")
            orb_mask = 0
            stab = []
            for hi in H_grp:
                img_q = sym_q[hi][qi0]
                orb_mask |= (1 << img_q)
                if img_q == qi0:
                    stab.append(hi)
            req((orb_mask & rem_mask) == orb_mask, "orbit not in rem_mask")
            req(popcount(orb_mask) * len(stab) == len(H_grp), "orbit-stabilizer violated")
            counts["B"] += 1
            walk(node[2], cur_em & q_gm[qi0], cur_w + q_w[qi0], rem_mask ^ (1 << qi0), stab, depth + 1)
            walk(node[3], cur_em, cur_w, rem_mask & ~orb_mask, H_grp, depth + 1)
            return
        raise VerifyError(f"unknown tree tag: {tag!r}")

    walk(p2["tree"], (1 << ng) - 1, 0, (1 << nq) - 1, list(range(24)), 0)

    # Exact complementary slackness on Peres-33 7x7 = 49!
    bob_weights = []
    for y in range(7):
        cs = ctx["bob_cov_sets"][y]
        wy = sum(q_w[qi] for qi, wi in enumerate(q_words) if wi in cs)
        req(wy == den, f"bob[{y}] weight {wy} != {den}")
        bob_weights.append(wy)
    for wi in q_words:
        m_cnt = sum(1 for y in range(7) if wi in ctx["bob_cov_sets"][y])
        req(m_cnt == 1, f"support word {wi} multiplicity {m_cnt} != 1")

    return {
        "n_support_words": nq,
        "den": den,
        "total_weight": tot_w,
        "tau_num": tau,
        "exact_fcov_lower_bound": f"{tot_w}/{tau - 1} = 7",
        "tree_counts": counts,
        "tree_total_nodes": sum(counts.values()),
        "tree_max_depth": max_depth,
        "max_w_pruned": max_w_pruned,
        "bob_setting_weights": bob_weights,
        "support_all_mult_1": True,
    }


# ==============================================================================
# Sec 5: Theorems B1 (b6 self-tests), B2 (G_im witness), B3 (13-clique), W1 (W_R facets)
# ==============================================================================
def verify_sec5_b6_and_wgeom(cert_bw, ctx):
    req_keys(cert_bw, {
        "schema", "reference_game_relpath", "reference_game_sha256",
        "thm_b1_selftests", "thm_b2_p7_im_witness", "thm_b3_b6_13clique", "thm_w1_p7_wgeom",
    }, "cert_bw")
    req(cert_bw["schema"] == "pc1816.r8.b6_selftest_wgeom.v1", "bad cert_bw schema")
    req(cert_bw["reference_game_sha256"] == REF_PINS["peres33_7x7_game"][2], "cert_bw game sha mismatch")
    req(type(cert_bw["reference_game_relpath"]) is str, "bad relpath")

    # Canonical Peres-33 bases used in b6 family (rebuilt directly from game JSON + B0, B1, B10)
    b6_ref = ctx["bob_z"][:6]
    B0_ref = (((1, 0), Z0, Z0), (Z0, (1, 0), Z0), (Z0, Z0, (1, 0)))
    B1_ref = (((1, 0), Z0, Z0), (Z0, (1, 0), (1, 0)), (Z0, (1, 0), (-1, 0)))
    B10_ref = ctx["p7_z"][3]  # Peres-33 index 10
    expected_bases = {
        "b6": tuple(b6_ref),
        "b6_plus_B0": tuple(b6_ref) + (B0_ref,),
        "b6_plus_B1": tuple(b6_ref) + (B1_ref,),
        "b6_plus_B10": tuple(b6_ref) + (B10_ref,),
    }

    # --- Theorem B1: All 4 live b6 orbits have W_C = {I_3/3} ---
    st_raw = cert_bw["thm_b1_selftests"]
    req(type(st_raw) is list and len(st_raw) == 4, "expected 4 selftest entries")
    seen_lbls = set()
    st_summary = {}
    for ent in st_raw:
        req_keys(ent, {"label", "m", "peres33_indices", "o3z_orbit_size", "bases_z2", "traceless_cuts", "coplanar_im_words"}, "b1")
        lbl = ent["label"]
        req(type(lbl) is str and lbl in EXPECTED_SELFTEST_SPECS and lbl not in seen_lbls, f"bad/dup b1 label {lbl!r}")
        seen_lbls.add(lbl)
        exp_m, exp_idx, exp_osz, exp_nc, exp_ncopl = EXPECTED_SELFTEST_SPECS[lbl]
        req(is_int(ent["m"]) and ent["m"] == exp_m, f"{lbl}: m")
        req(exact_int_list(ent["peres33_indices"], exp_idx), f"{lbl}: indices")
        req(is_int(ent["o3z_orbit_size"]) and ent["o3z_orbit_size"] == exp_osz, f"{lbl}: osz")
        braw = ent["bases_z2"]
        req(type(braw) is list and len(braw) == exp_m, f"{lbl}: bases len")
        bases = tuple(tuple(z2_vec_parse(v, f"{lbl}.b{x}") for v in braw[x]) for x in range(exp_m))
        for x in range(exp_m):
            check_onb_z2(bases[x], f"{lbl}.b{x}")
            for a in range(3):
                req(z2_par(bases[x][a], expected_bases[lbl][x][a]), f"{lbl}.b{x}[{a}] mismatch ref")

        tcuts = ent["traceless_cuts"]
        req(type(tcuts) is list and len(tcuts) == exp_nc, f"{lbl}: cut count")
        sum_h = [Z0] * 6
        rank_rows = []
        n_rk_ge1_words = 0
        for ci, tc in enumerate(tcuts):
            req_keys(tc, {"label", "word", "weight", "h6_z2", "all_ray_rank_ge_1"}, f"{lbl}.c{ci}")
            req(type(tc["label"]) is str and is_bool(tc["all_ray_rank_ge_1"]), f"{lbl}.c{ci} types")
            wt = tc["weight"]
            req(is_int(wt) and wt > 0, f"{lbl}.c{ci} wt <= 0")
            w = tc["word"]
            req(type(w) is list and len(w) == exp_m and all(is_int(a) and 0 <= a < 3 for a in w), f"{lbl}.c{ci} word")
            hraw = tc["h6_z2"]
            req(type(hraw) is list and len(hraw) == 6, f"{lbl}.c{ci} h6 len")
            h6 = tuple(z2_parse(e, f"{lbl}.c{ci}.h") for e in hraw)
            # Traceless: h00 + h11 + h22 == 0
            req(z2_add(z2_add(h6[0], h6[1]), h6[2]) == Z0, f"{lbl}.c{ci} not traceless")
            all_ge1 = True
            for x in range(exp_m):
                a = w[x]
                psd, rk, _, _, _ = h6z2_plane_psd_rank(h6, bases[x][(a + 1) % 3], bases[x][(a + 2) % 3])
                req(psd, f"{lbl}.c{ci} x={x} not PSD")
                if rk == 0:
                    all_ge1 = False
            req(all_ge1 == tc["all_ray_rank_ge_1"], f"{lbl}.c{ci} all_ray_rank_ge_1 flag mismatch")
            if all_ge1:
                n_rk_ge1_words += 1
            for j in range(6):
                sum_h[j] = z2_add(sum_h[j], (wt * h6[j][0], wt * h6[j][1]))
            # 5D traceless basis: (h00, h11, h01, h02, h12)
            rank_rows.append([h6[0], h6[1], h6[3], h6[4], h6[5]])
        req(sum_h == [Z0] * 6, f"{lbl}: sum wt*H != 0")
        rk5 = q2_rank(rank_rows)
        req(rk5 == 5, f"{lbl}: traceless rank {rk5} != 5")
        req(n_rk_ge1_words >= 1, f"{lbl}: need >= 1 all-ray rank>=1 word to kill Im(G) via CS")

        # Direct coplanar Hermitian dual cuts +-i [e_axis]_x
        copls = ent["coplanar_im_words"]
        req(type(copls) is list and len(copls) == exp_ncopl, f"{lbl}: copl count")
        seen_ax = set()
        for cp_e in copls:
            req_keys(cp_e, {"axis", "word"}, f"{lbl}.copl")
            ax, cw = cp_e["axis"], cp_e["word"]
            req(is_int(ax) and 0 <= ax < 3 and ax not in seen_ax, f"{lbl}.copl axis")
            req(type(cw) is list and len(cw) == exp_m and all(is_int(a) and 0 <= a < 3 for a in cw), f"{lbl}.copl word")
            seen_ax.add(ax)
            # All rays have v[ax] == 0 => (+-i [e_axis]_x)|_{v^perp} == 0_{2x2} identically!
            for x in range(exp_m):
                req(bases[x][cw[x]][ax] == Z0, f"{lbl}.copl x={x} not orthogonal to e_{ax}")

        # Explicit 3-word pure-integer diagonal CS check on b6 and b6_plus_B0 (also checks unique alpha=1/12!)
        if lbl in ("b6", "b6_plus_B0"):
            diag_cuts = [tc for tc in tcuts if tc["label"].startswith("diag_")]
            req(len(diag_cuts) == 3, f"{lbl}: need 3 diag cuts")
            for k in range(3):
                tc = diag_cuts[k]
                h6 = tuple(z2_parse(e) for e in tc["h6_z2"])
                w = tc["word"]
                ker_vecs = []
                for x in range(exp_m):
                    a = w[x]
                    u1, u2 = bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]
                    psd, rk, q11, q12, q22 = h6z2_plane_psd_rank(h6, u1, u2)
                    req(psd and rk >= 1 and q12 == Z0, f"{lbl} diag_{k} not diagonal")
                    if rk == 1:
                        kv = u1 if q11 == Z0 else u2
                        # Complementary slackness: off-diag entry (j1, j2) with j1,j2 != k vanishes!
                        others = [j for j in range(3) if j != k]
                        req(z2_mul(kv[others[0]], kv[others[1]]) == Z0, f"{lbl} diag_{k} ker off-diag != 0")
                        if not any(z2_par(kv, p) for p in ker_vecs):
                            ker_vecs.append(kv)
                req(len(ker_vecs) == 4, f"{lbl} diag_{k}: expected 4 ker vecs")
                # Check sum_{v in ker_vecs} (1/12) v v^T == I_3/3 (since ||v||^2 == 3, 1/4 * (v v^T)/3 = v v^T / 12!)
                for i in range(3):
                    for j in range(3):
                        s_ij = Z0
                        for kv in ker_vecs:
                            s_ij = z2_add(s_ij, z2_mul(kv[i], kv[j]))
                        req(s_ij == ((4, 0) if i == j else Z0), f"{lbl} diag_{k} sum != 4 I_3")
                # Check the 4 outer products are linearly independent over Q(sqrt(2)) (uniqueness!)
                op_rows = [[z2_mul(kv[0], kv[0]), z2_mul(kv[1], kv[1]), z2_mul(kv[2], kv[2]),
                            z2_mul(kv[0], kv[1]), z2_mul(kv[0], kv[2]), z2_mul(kv[1], kv[2])] for kv in ker_vecs]
                req(q2_rank(op_rows) == 4, f"{lbl} diag_{k} not unique")

        st_summary[lbl] = {
            "m": exp_m,
            "o3z_orbit_size": exp_osz,
            "n_traceless_cuts": exp_nc,
            "rank_over_q_sqrt2": rk5,
            "n_all_ray_rank_ge1_cuts": n_rk_ge1_words,
            "n_coplanar_im_axes": exp_ncopl,
        }
    req(seen_lbls == set(EXPECTED_SELFTEST_SPECS.keys()), "missing selftest labels")

    # --- Theorem B2: Exact complex non-maximally-entangled witness G_im in W_C(p7) ---
    b2 = cert_bw["thm_b2_p7_im_witness"]
    req_keys(b2, {"g_im_description", "scale_den", "target_h9_int", "n_d4_orbits", "witnesses"}, "thm_b2")
    req(type(b2["g_im_description"]) is str, "b2 desc")
    req(is_int(b2["scale_den"]) and b2["scale_den"] == 24, "b2 scale_den != 24")
    req(exact_int_list(b2["target_h9_int"], [8, 8, 8, 0, 0, 0, 1, 0, 0]), "b2 target != [8,8,8,0,0,0,1,0,0]")
    # Exact charpoly check for G_im = (1/24)*(8 I_3 + i(E_01 - E_10)):
    # eigs are (8+1)/24 = 3/8, 8/24 = 1/3, (8-1)/24 = 7/24 (strictly positive, distinct => non-max!)
    for ev in (Fraction(3, 8), Fraction(1, 3), Fraction(7, 24)):
        t = Fraction(1, 3) - ev
        det_ev = t * (t * t - Fraction(1, 24) ** 2)
        req(det_ev == 0 and ev > 0, "G_im eigenvalue check fail")

    # Build exact D_4 subgroup of SO(3,Z) preserving G_im up to complex conjugation (P A_01 P^T = +-A_01)
    so3 = ctx["so3"]
    sym_w = ctx["sym_w"]
    A01 = ((0, 1, 0), (-1, 0, 0), (0, 0, 0))
    d4_hi = []
    for hi, (perm, sgns) in enumerate(so3):
        O = [[sgns[i] * sgns[j] * A01[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
        Ot = tuple(tuple(r) for r in O)
        neg_A = tuple(tuple(-x for x in r) for r in A01)
        if Ot == A01 or Ot == neg_A:
            d4_hi.append(hi)
    req(len(d4_hi) == 8, f"expected |D_4| = 8, got {len(d4_hi)}")

    wits = b2["witnesses"]
    req(type(wits) is list and is_int(b2["n_d4_orbits"]) and len(wits) == b2["n_d4_orbits"] == 291, "b2 wit count")
    plane_z = ctx["plane_z"]
    word_rids = ctx["word_rids"]
    nw = ctx["nw"]
    # Precompute 9x4 Z[sqrt(2)] mapping for each of 21 rays
    R9 = []
    for r in range(21):
        u1, u2 = plane_z[r]
        def oz(x, y):
            return [[z2_mul(x[i], y[j]) for j in range(3)] for i in range(3)]
        A, D, O12, O21 = oz(u1, u1), oz(u2, u2), oz(u1, u2), oz(u2, u1)
        B = [[z2_add(O12[i][j], O21[i][j]) for j in range(3)] for i in range(3)]
        C = [[z2_sub(O12[i][j], O21[i][j]) for j in range(3)] for i in range(3)]
        cols = [
            (A[0][0], A[1][1], A[2][2], A[0][1], A[0][2], A[1][2], Z0, Z0, Z0),
            (D[0][0], D[1][1], D[2][2], D[0][1], D[0][2], D[1][2], Z0, Z0, Z0),
            (B[0][0], B[1][1], B[2][2], B[0][1], B[0][2], B[1][2], Z0, Z0, Z0),
            (Z0, Z0, Z0, Z0, Z0, Z0, C[0][1], C[0][2], C[1][2]),
        ]
        R9.append(cols)

    covered_im = set()
    max_im_den_bits = 0
    tgt_int = (8, 8, 8, 0, 0, 0, 1, 0, 0)
    for k, w_ent in enumerate(wits):
        req_keys(w_ent, {"word_idx", "den", "blocks"}, f"b2.w[{k}]")
        wi = w_ent["word_idx"]
        den = w_ent["den"]
        blks = w_ent["blocks"]
        req(is_int(wi) and 0 <= wi < nw, f"b2.w[{k}] bad wi")
        req(is_int(den) and den > 0, f"b2.w[{k}] bad den")
        req(type(blks) is list and len(blks) == 7, f"b2.w[{k}] bad blocks len")
        max_im_den_bits = max(max_im_den_bits, den.bit_length())
        acc = [Z0] * 9
        rs = word_rids[wi]
        for x in range(7):
            bx = blks[x]
            req(type(bx) is list and len(bx) == 4, f"b2.w[{k}].b[{x}]")
            a, d_, b_, c_ = (z2_parse(bx[0]), z2_parse(bx[1]), z2_parse(bx[2]), z2_parse(bx[3]))
            # 2x2 complex Hermitian [[a, b+ic], [b-ic, d]] >= 0 iff a>=0, d>=0, a*d - (b^2 + c^2) >= 0!
            req(z2_ge0(a) and z2_ge0(d_), f"b2.w[{k}].b[{x}] diag < 0")
            det = z2_sub(z2_mul(a, d_), z2_add(z2_mul(b_, b_), z2_mul(c_, c_)))
            req(z2_ge0(det), f"b2.w[{k}].b[{x}] det < 0")
            cols = R9[rs[x]]
            for ci, coeff in enumerate((a, d_, b_, c_)):
                if coeff == Z0:
                    continue
                col = cols[ci]
                for row in range(9):
                    if col[row] != Z0:
                        acc[row] = z2_add(acc[row], z2_mul(coeff, col[row]))
        for row in range(9):
            req(acc[row] == (den * tgt_int[row], 0), f"b2.w[{k}] sum mismatch at row {row}")
        for hi in d4_hi:
            covered_im.add(sym_w[hi][wi])
    req(len(covered_im) == nw, f"b2 only covered {len(covered_im)}/{nw} words!")

    # --- Theorem B3: Exact all-state 13-clique for b6 (min(b6) >= 13) ---
    b3 = cert_bw["thm_b3_b6_13clique"]
    req_keys(b3, {"words", "pair_separators"}, "thm_b3")
    cwords = b3["words"]
    req(type(cwords) is list and len(cwords) == 13, "b3: expected 13 words")
    cwords_t = []
    for wi_, w in enumerate(cwords):
        req(type(w) is list and len(w) == 6 and all(is_int(a) and 0 <= a < 3 for a in w), f"b3.w[{wi_}]")
        cwords_t.append(tuple(w))
    req(len(set(cwords_t)) == 13, "b3: duplicate words")

    # Exhaustively rebuild b6's 15 distinct rays & 63 special lines
    b6_rays = []
    for bas in b6_ref:
        for v in bas:
            if not any(z2_par(v, u) for u in b6_rays):
                b6_rays.append(v)
    req(len(b6_rays) == 15, "b6 rays != 15")
    b6_planes = []
    for rv in b6_rays:
        for bas in b6_ref:
            hits = [a for a in range(3) if z2_par(rv, bas[a])]
            if hits:
                a = hits[0]
                b6_planes.append((bas[(a + 1) % 3], bas[(a + 2) % 3]))
                break
    b6_lines = []
    b6_linc = []
    for i in range(15):
        for j in range(i + 1, 15):
            u = z2_gcd_red(z2_cross(b6_rays[i], b6_rays[j]))
            if not any(z2_par(u, p) for p in b6_lines):
                inc = frozenset(r for r in range(15) if z2_dot(u, b6_rays[r]) == Z0)
                b6_lines.append(u)
                b6_linc.append(inc)
    req(len(b6_lines) == 63, "b6 lines != 63")
    req(sum(math.comb(len(s), 2) for s in b6_linc) == math.comb(15, 2), "b6 line double-count")

    cw_rsets = [{next(r for r in range(15) if z2_par(b6_ref[x][w[x]], b6_rays[r])) for x in range(6)} for w in cwords_t]
    pseps = b3["pair_separators"]
    req(type(pseps) is list and len(pseps) == 78, "b3: expected 78 pair seps")
    seen_pairs = set()
    max_b6_bits = 0
    for pi, pe in enumerate(pseps):
        req_keys(pe, {"pair", "h6"}, f"b3.p[{pi}]")
        pr = pe["pair"]
        req(type(pr) is list and len(pr) == 2 and is_int(pr[0]) and is_int(pr[1]) and 0 <= pr[0] < pr[1] < 13, "b3 pair")
        pt = (pr[0], pr[1])
        req(pt not in seen_pairs, f"b3 dup pair {pt}")
        seen_pairs.add(pt)
        h6 = h6_parse_int(pe["h6"], f"b3.p[{pi}].h6")
        req(h6[0] + h6[1] + h6[2] < 0, f"b3 pair {pt}: Tr(H) >= 0")
        max_b6_bits = max(max_b6_bits, max(abs(x).bit_length() for x in h6))
        ri, rj = cw_rsets[pt[0]], cw_rsets[pt[1]]
        for k in range(63):
            if (b6_linc[k] & ri) and (b6_linc[k] & rj):
                req(z2_ge0(h6_quad_z2(h6, b6_lines[k], b6_lines[k])), f"b3 {pt} line {k} < 0")
        for r in ri & rj:
            req(h6_plane_psd_z2(h6, b6_planes[r][0], b6_planes[r][1]), f"b3 {pt} plane {r} not PSD")
    req(len(seen_pairs) == 78, "b3 missing pair")

    # --- Theorem W1: Exact outer facet bounds on W_R(p7) ---
    w1 = cert_bw["thm_w1_p7_wgeom"]
    req_keys(w1, {"word_cuts", "bounds"}, "thm_w1")
    w_cuts, max_wc_bits_w1, n_wc_words_w1 = verify_word_cut_pool(w1["word_cuts"], ctx, "w1.word_cuts")
    n_wwc = len(w_cuts)
    bnds = w1["bounds"]
    req(type(bnds) is list and len(bnds) == len(EXPECTED_WBOUND_D6), "w1 bounds count")
    w_fracs = {}
    used_w_cids = set()
    for bi, be in enumerate(bnds):
        req_keys(be, {"label", "d6", "ub_num", "ub_den", "scale", "comb"}, f"w1.b[{bi}]")
        lbl = be["label"]
        req(type(lbl) is str and lbl in EXPECTED_WBOUND_D6 and lbl not in w_fracs, f"w1 bad/dup label {lbl!r}")
        d6 = h6_parse_int(be["d6"], f"w1.{lbl}.d6")
        req(list(d6) == EXPECTED_WBOUND_D6[lbl], f"w1.{lbl} d6 mismatch")
        un, ud, sc = be["ub_num"], be["ub_den"], be["scale"]
        req(is_int(un) and is_int(ud) and ud > 0 and is_int(sc) and sc > 0, f"w1.{lbl} bad nums")
        comb = be["comb"]
        req(type(comb) is list and len(comb) >= 1, f"w1.{lbl} empty comb")
        s0 = s1 = s2 = s3 = s4 = s5 = 0
        seen_cs = set()
        for ent in comb:
            req(type(ent) is list and len(ent) == 3 and all(is_int(x) for x in ent), f"w1.{lbl} comb ent")
            cid, hi, wt = ent
            req(0 <= cid < n_wwc and 0 <= hi < 24 and wt > 0 and (cid, hi) not in seen_cs, f"w1.{lbl} comb bounds")
            seen_cs.add((cid, hi))
            used_w_cids.add(cid)
            perm, sgns = so3[hi]
            ch = h6_conj(w_cuts[cid][1], perm, sgns)
            s0 += wt * ch[0]; s1 += wt * ch[1]; s2 += wt * ch[2]
            s3 += wt * ch[3]; s4 += wt * ch[4]; s5 += wt * ch[5]
        # Verify (un * sc) * I_3 - (ud * sc) * D - sum wt * g(C) >= 0 (PSD)!
        R = (un * sc - ud * sc * d6[0] - s0,
             un * sc - ud * sc * d6[1] - s1,
             un * sc - ud * sc * d6[2] - s2,
             -ud * sc * d6[3] - s3,
             -ud * sc * d6[4] - s4,
             -ud * sc * d6[5] - s5)
        req(all_minors_psd_3x3(R), f"w1.{lbl} PSD check failed")
        w_fracs[lbl] = Fraction(un, ud)
    req(len(used_w_cids) == n_wwc, "w1 unused word_cuts")

    g_ub = w_fracs["G_00_ub"]
    g_lb = -w_fracs["neg_G_00_ub"]
    off_ub = w_fracs["2_Re_G_01_ub"] / 2
    diff_ub = w_fracs["G_00_minus_G_11_ub"]
    spos_ub = w_fracs["2_sum_Re_offdiag_ub"] / 2
    sneg_ub = w_fracs["neg_2_sum_Re_offdiag_ub"] / 2
    sm_ub = max(spos_ub, sneg_ub)
    lmin_gersh = g_lb - 2 * off_ub
    req(lmin_gersh > 0, "Gershgorin bound not > 0")
    # Exact algebraic identities verified directly on sample Fractions & proved algebraically:
    # (1) 3*sum(x_i^2) = sum_{i<j}(x_i-x_j)^2 for x_0+x_1+x_2=0; ordering x_0>=x_1>=x_2 with x_0-x_2<=Delta:
    #     (x_0-x_1)^2 + (x_1-x_2)^2 + (x_0-x_2)^2 = 2(x_0-x_2)^2 - 2(x_0-x_1)(x_1-x_2) <= 2 Delta^2
    #     => sum(G_ii - 1/3)^2 <= (2/3) * diff_ub^2.
    # (2) 4*(x^2+y^2+z^2) = (x+y+z)^2 + (x-y-z)^2 + (-x+y-z)^2 + (-x-y+z)^2 <= 4 * sm_ub^2
    #     (since SO(3,Z) diag sign flips (1,-1,-1),(-1,1,-1),(-1,-1,1) map x+y+z to the other 3 signs,
    #      and BOTH +(x+y+z) <= spos_ub AND -(x+y+z) <= sneg_ub hold!).
    for ax, ay, az in ((Fraction(1, 5), Fraction(-2, 7), Fraction(3, 11)), (Fraction(4, 9), Fraction(1, 3), Fraction(-5, 6))):
        req((ax + ay + az) ** 2 + (ax - ay - az) ** 2 + (-ax + ay - az) ** 2 + (-ax - ay + az) ** 2 == 4 * (ax * ax + ay * ay + az * az), "id2")
        s_ = ax + ay
        req(3 * (ax * ax + ay * ay + s_ * s_) == (ax - ay) ** 2 + (ay + s_) ** 2 + (ax + s_) ** 2, "id1")
    # (2) 4*(x^2+y^2+z^2) = sum_{k=1}^4 s_k^2 with s_1=x+y+z, s_2=x-y-z, s_3=-x+y-z, s_4=-x-y+z,
    #     so sum s_k = 0 and -c <= s_k <= b (where b = spos_ub, c = sneg_ub, via SO(3,Z) sign flips).
    #     When 0 < b <= c < 2*b, the ONLY extreme point orbit of {s in [-c,b]^4 : sum s_k = 0}
    #     is permutations of (-c, b, b, c - 2*b) (3 at b => -3b < -c; 2 at -c => 2c-b > b; 3 at -c => 3c > b).
    #     By convexity of sum s_k^2, 2*(x^2+y^2+z^2) <= (c^2 + 2*b^2 + (c - 2*b)^2) / 2!
    req(0 < spos_ub <= sneg_ub and sneg_ub < 2 * spos_ub, "vertex regime for s_k polytope")
    req(-3 * spos_ub < -sneg_ub and 2 * sneg_ub - spos_ub > spos_ub and 3 * sneg_ub > spos_ub, "other boundary cases infeasible")
    req(-sneg_ub <= sneg_ub - 2 * spos_ub <= spos_ub, "4th coord inside [-c, b]")
    off_fro2_poly = (sneg_ub ** 2 + 2 * spos_ub ** 2 + (sneg_ub - 2 * spos_ub) ** 2) / 2
    off_fro2_box = 6 * off_ub * off_ub
    fro2_ub = Fraction(2, 3) * diff_ub * diff_ub + min(off_fro2_poly, off_fro2_box)

    return {
        "thm_b1_selftests": st_summary,
        "thm_b1_total_live_configs_pinned": sum(v["o3z_orbit_size"] for v in st_summary.values()),
        "thm_b2_im_witness": {
            "g_im": "I_3/3 + (1/24)*i*(E_01 - E_10)",
            "eigenvalues": ["3/8", "1/3", "7/24"],
            "d4_order": 8,
            "n_orbits": len(wits),
            "words_covered": len(covered_im),
            "max_den_bits": max_im_den_bits,
        },
        "thm_b3_b6_13clique": {
            "clique_size": 13,
            "n_pair_separators": 78,
            "b6_nr": 15,
            "b6_nl": 63,
            "max_bits": max_b6_bits,
        },
        "thm_w1_p7_wgeom": {
            "n_base_word_cuts": n_wwc,
            "n_unique_cut_words": n_wc_words_w1,
            "max_bits_word_cut": max_wc_bits_w1,
            "G_ii_lb": f"{g_lb.numerator}/{g_lb.denominator}",
            "G_ii_lb_dec_floor": fmt_dec_floor(g_lb, 7),
            "G_ii_ub": f"{g_ub.numerator}/{g_ub.denominator}",
            "G_ii_ub_dec_ceil": fmt_dec_ceil(g_ub, 7),
            "abs_Re_G_ij_ub": f"{off_ub.numerator}/{off_ub.denominator}",
            "abs_Re_G_ij_ub_dec_ceil": fmt_dec_ceil(off_ub, 7),
            "abs_G_ii_minus_G_jj_ub": f"{diff_ub.numerator}/{diff_ub.denominator}",
            "abs_G_ii_minus_G_jj_ub_dec_ceil": fmt_dec_ceil(diff_ub, 7),
            "sum_Re_offdiag_ub": f"{spos_ub.numerator}/{spos_ub.denominator}",
            "neg_sum_Re_offdiag_ub": f"{sneg_ub.numerator}/{sneg_ub.denominator}",
            "lambda_min_Re_G_lb_gersh": f"{lmin_gersh.numerator}/{lmin_gersh.denominator}",
            "lambda_min_Re_G_lb_dec_floor": fmt_dec_floor(lmin_gersh, 7),
            "fro_dist_sq_ub": f"{fro2_ub.numerator}/{fro2_ub.denominator}",
            "fro_dist_sq_ub_dec_ceil": fmt_dec_ceil(fro2_ub, 7),
            "fro_dist_ub_dec_ceil": isqrt_ceil_frac(fro2_ub, 7),
        },
    }


# ==============================================================================
# Sec 6: 36 Hostile Negative Controls
# ==============================================================================
def run_negative_controls(cert_p7, cert_bw, ctx, sep_sym_masks):
    passed = 0
    labels = []

    def must_fail(lbl, fn):
        nonlocal passed
        try:
            fn()
        except VerifyError:
            passed += 1
            labels.append(lbl)
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {lbl}")

    # JSON & primitive checks (8)
    must_fail("nc01_json_dup_key", lambda: strict_json_loads('{"a":1,"a":2}'))
    must_fail("nc02_json_float", lambda: strict_json_loads('{"a":1.5}'))
    must_fail("nc03_json_nan", lambda: strict_json_loads('{"a":NaN}'))
    must_fail("nc04_json_inf", lambda: strict_json_loads('{"a":Infinity}'))
    must_fail("nc05_json_neginf", lambda: strict_json_loads('{"a":-Infinity}'))
    must_fail("nc06_z2_neg_7_minus_5s2", lambda: req(z2_ge0((7, -5)), "neg"))
    must_fail("nc07_bareiss_semidef", lambda: req(bareiss_spd_3x3((1, 1, 1, 1, 0, 0)), "sd"))
    must_fail("nc08_bareiss_indef", lambda: req(bareiss_spd_3x3((1, 1, 1, 2, 0, 0)), "indef"))

    # Positive sanity checks on z2_ge0 Pell convergents
    req(z2_ge0((17, -12)) and z2_ge0((99, -70)) and not z2_ge0((-17, 12)), "Pell sanity fail")

    def mut_p7_s2(fn):
        cp = copy.deepcopy(cert_p7)
        fn(cp)
        verify_sec2_separators(cp, ctx)

    # Sec 2 separator & word-cut mutations (10)
    must_fail("nc09_p7_bad_schema", lambda: mut_p7_s2(lambda c: c.__setitem__("schema", "bad")))
    must_fail("nc10_p7_extra_key", lambda: mut_p7_s2(lambda c: c.__setitem__("rogue", 1)))
    must_fail("nc11_wc_bool_entry", lambda: mut_p7_s2(lambda c: c["word_cuts"][0]["h6"].__setitem__(0, True)))
    must_fail("nc12_wc_neg_word_idx", lambda: mut_p7_s2(lambda c: c["word_cuts"][0].__setitem__("word_idx", -1)))
    must_fail("nc13_wc_shift_down", lambda: mut_p7_s2(lambda c: c["word_cuts"][0]["h6"].__setitem__(0, c["word_cuts"][0]["h6"][0] - 5000)))
    must_fail("nc14_sep_wt_zero", lambda: mut_p7_s2(lambda c: c["separators"][0]["comb"][0].__setitem__(2, 0)))
    must_fail("nc15_sep_wt_neg", lambda: mut_p7_s2(lambda c: c["separators"][0]["comb"][0].__setitem__(2, -1)))
    must_fail("nc16_sep_dup_gen", lambda: mut_p7_s2(lambda c: c["separators"][0]["gens"].append(c["separators"][0]["gens"][0])))
    must_fail("nc17_sep_neg_gen", lambda: mut_p7_s2(lambda c: c["separators"][0]["gens"].__setitem__(0, -1)))
    must_fail("nc18_sep_h6_bump_break_pd", lambda: mut_p7_s2(lambda c: c["separators"][0]["h6"].__setitem__(0, c["separators"][0]["h6"][0] + 10 ** 12)))

    # Sec 3 Thm P1 mutations (4)
    def mut_p1(fn):
        cp = copy.deepcopy(cert_p7["thm_p1_orb27"])
        fn(cp)
        verify_sec3_thm_p1_p3(cp, ctx, sep_sym_masks, set())

    must_fail("nc19_p1_bad_seed", lambda: mut_p1(lambda x: x.__setitem__("seed_word", [0, 0, 0, 0, 0, 0, 0])))
    must_fail("nc20_p1_drop_pair", lambda: mut_p1(lambda x: x["infeas_pair_orbits"].pop()))
    must_fail("nc21_p1_drop_triple", lambda: mut_p1(lambda x: x["infeas_triple_orbits"].pop()))
    must_fail("nc22_p1_bad_sym_neg", lambda: mut_p1(lambda x: x["infeas_pair_orbits"][0].__setitem__("sym", -1)))

    # Sec 4 Thm P2 tree mutations (5)
    def mut_p2(fn):
        cp = copy.deepcopy(cert_p7["thm_p2_fcov7"])
        fn(cp)
        verify_sec4_thm_p2(cp, ctx, sep_sym_masks, set())

    must_fail("nc23_p2_tau_24", lambda: mut_p2(lambda x: x.__setitem__("tau_num", 24)))
    must_fail("nc24_p2_wt_tamper", lambda: mut_p2(lambda x: x["orbits"][0].__setitem__("weight", 5)))
    must_fail("nc25_p2_fake_W_root", lambda: mut_p2(lambda x: x.__setitem__("tree", ["W"])))
    must_fail("nc26_p2_fake_C_root", lambda: mut_p2(lambda x: x.__setitem__("tree", ["C", 0, 0])))
    must_fail("nc27_p2_bad_B_neg_q", lambda: mut_p2(lambda x: x.__setitem__("tree", ["B", -1, ["W"], ["W"]])))

    # Sec 5 B1/B2/B3/W1 mutations (9)
    def mut_bw(fn):
        cp = copy.deepcopy(cert_bw)
        fn(cp)
        verify_sec5_b6_and_wgeom(cp, ctx)

    must_fail("nc28_b1_trace_nonzero", lambda: mut_bw(lambda c: c["thm_b1_selftests"][0]["traceless_cuts"][0]["h6_z2"].__setitem__(0, [9, 0])))
    must_fail("nc29_b1_wt_zero", lambda: mut_bw(lambda c: c["thm_b1_selftests"][3]["traceless_cuts"][0].__setitem__("weight", 0)))
    must_fail("nc30_b1_flag_flip", lambda: mut_bw(lambda c: c["thm_b1_selftests"][3]["traceless_cuts"][1].__setitem__("all_ray_rank_ge_1", False)))
    must_fail("nc31_b1_copl_tamper", lambda: mut_bw(lambda c: c["thm_b1_selftests"][0]["coplanar_im_words"][0]["word"].__setitem__(0, 0)))
    must_fail("nc32_b2_drop_witness", lambda: mut_bw(lambda c: (c["thm_b2_p7_im_witness"]["witnesses"].pop(), c["thm_b2_p7_im_witness"].__setitem__("n_d4_orbits", 290))))
    must_fail("nc33_b2_bool_in_blk", lambda: mut_bw(lambda c: c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][0].__setitem__(0, False)))
    must_fail("nc34_b2_tamper_blk_sum", lambda: mut_bw(lambda c: c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][0].__setitem__(0, c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][0][0] + 1)))
    must_fail("nc35_b3_trace_nonneg", lambda: mut_bw(lambda c: c["thm_b3_b6_13clique"]["pair_separators"][0]["h6"].__setitem__(0, 10 ** 6)))
    must_fail("nc36_w1_tighten_ub", lambda: mut_bw(lambda c: c["thm_w1_p7_wgeom"]["bounds"][0].__setitem__("ub_num", c["thm_w1_p7_wgeom"]["bounds"][0]["ub_num"] - 500)))

    req(passed == 36, f"expected 36 neg ctrls, got {passed}")
    return {"count": 36, "passed": passed, "labels": labels}


def main():
    t0 = time.monotonic_ns()
    write_summary = None
    if len(sys.argv) == 3 and sys.argv[1] == "--write-summary":
        write_summary = sys.argv[2]
    elif len(sys.argv) != 1:
        raise SystemExit("Usage: verify_peres33_p7_r8.py [--write-summary PATH]")

    cert_p7, p7_bytes, p7_sha = load_strict_gz(CERT_P7_PATH)
    cert_bw, bw_bytes, bw_sha = load_strict_gz(CERT_BW_PATH)

    ctx, s1 = build_p7_context_and_verify_sec1(cert_p7)
    print(f"[Sec 1] PASS — p7 (21 rays, 85 lines, 106 gens), SO(3,Z) (24, closed & equivariant), 3 Wave-1 pins OK, Peres-33 7x7=49 exact (49/49 win=1, 2187 fwd, 2916 rev)")

    sep_masks, sep_sym_masks, s2 = verify_sec2_separators(cert_p7, ctx)
    print(f"[Sec 2] PASS — {s2['n_base_word_cuts']} base Z^6 word cuts ({s2['n_unique_cut_words']} words), {s2['n_separators']} strict Bareiss SPD separators (max bits: wc={s2['max_bits_word_cut']}, hc={s2['max_bits_h_cone']}, wt={s2['max_bits_comb_wt']})")

    used_sids = set()
    s3 = verify_sec3_thm_p1_p3(cert_p7["thm_p1_orb27"], ctx, sep_sym_masks, used_sids)
    print(f"[Sec 3] PASS — Thm P1 (orb27: 96 inf / 180 feas pairs, 64 triples, unique 6 quads = b6, 0 quints, 48 tet words <=2 lines => min(p7)=7) & Thm P3 (rigidity rank 5+3=8)")

    s4 = verify_sec4_thm_p2(cert_p7["thm_p2_fcov7"], ctx, sep_sym_masks, used_sids)
    req(len(used_sids) == len(sep_masks), f"unused separators: {len(sep_masks) - len(used_sids)}")
    print(f"[Sec 4] PASS — Thm P2 (EXACT ALL-STATE f_cov(p7, G) = 168/24 = 7 on 48 words, {s4['tree_total_nodes']} tree nodes {s4['tree_counts']}, max_w_pruned={s4['max_w_pruned']}/24, all 90/90 seps used)")

    s5 = verify_sec5_b6_and_wgeom(cert_bw, ctx)
    w1 = s5["thm_w1_p7_wgeom"]
    print(f"[Sec 5] PASS — Thm B1 (4/4 live b6 orbits = 11 configs: W_C={{I_3/3}}), Thm B2 (G_im in W_C(p7), 291 D_4 orbits = 2187/2187 words), Thm B3 (b6 13-clique, 78/78 Z^6 duals), Thm W1 (G_ii in [{w1['G_ii_lb']},{w1['G_ii_ub']}], lam_min>={w1['lambda_min_Re_G_lb_gersh']}, ||dG||_F<={w1['fro_dist_ub_dec_ceil']})")

    s6 = run_negative_controls(cert_p7, cert_bw, ctx, sep_sym_masks)
    print(f"[Sec 6] PASS — {s6['passed']}/{s6['count']} hostile negative controls rejected")

    summary = {
        "schema": "pc1816.r8.peres33_p7_exact_summary.v1",
        "certs": {
            "cert_peres33_p7_allstate_r8.json.gz": {"bytes": p7_bytes, "sha256": p7_sha},
            "cert_b6_and_wgeom_r8.json.gz": {"bytes": bw_bytes, "sha256": bw_sha},
        },
        "sec1_geometry_and_game": s1,
        "sec2_separators": s2,
        "sec3_thm_p1_p3": s3,
        "sec4_thm_p2_fcov7": s4,
        "sec5_b6_and_wgeom": s5,
        "sec6_negative_controls": {"count": s6["count"], "passed": s6["passed"]},
        "peres33_m567_closure": {
            "total_orbits": 1278,
            "total_configs": 23816,
            "empty_W_orbits": 1273,
            "empty_W_configs": 23804,
            "singleton_I3_over_3_W_C_orbits": 4,
            "singleton_I3_over_3_W_C_configs": 11,
            "full_8d_W_C_orbits": 1,
            "full_8d_W_C_configs": 1,
            "certified_exact_orbits": 1278,
            "certified_exact_configs": 23816,
        },
    }
    if write_summary is not None:
        out_path = write_summary if os.path.isabs(write_summary) else os.path.join(HERE, write_summary)
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2, sort_keys=True)
            f.write("\n")
        print(f"Wrote deterministic exact summary: {write_summary}")

    ns = time.monotonic_ns() - t0
    print(f"ALL EXACT CHECKS PASSED in {ns // 1000000000}.{(ns // 1000000) % 1000:03d}s (zero floats in AST).")


if __name__ == "__main__":
    main()
