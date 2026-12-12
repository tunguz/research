#!/usr/bin/env python3
"""
Round 10 -- Line 3 (`round10/nonmax_dev56/`): Standalone Zero-Float Exact Verifier.

Stock Python 3.9+ stdlib ONLY (zero third-party or repo imports, zero float literals,
zero float() calls). Refuses -O / -OO / PYTHONOPTIMIZE and unknown CLI flags.

Verifies:
  [1/6] Canonical E57 algebraic generation in Z[sqrt(-3)] (57 rays, 22 complete ONBs)
        + universal exact lambda_max(G) <= 2/3 algebraic check across all certified POVMs.
  [2/6] Cert 1 (`certs/cert_library_baselines_exact_r10.json.gz`, exact Z[sqrt(-3)]):
        - Hesse+B1 = E57 [0,1,10,12,14]: exact W_C = {I_3/3} (48 traceless duals,
          sum w_k h_k == 0, Q-rank == 8 via both forward & reverse-column Fraction RREF).
        - E57 m=5 [0,10,11,16,21]: exact G = diag(3,4,4)/11 in W_C across ALL 243/243
          minimal raysets + dual-method PD + exact boundary tightness dual (val_344 == 0,
          strictly separating diag(299,400,400)/1099).
        - E57 m=6 [1,4,11,12,16,17]: exact I_3/3 not in W_C (Tr H_I = -671 < 0) + exact
          G = diag(1802,3099,3099)/8000 in W_C across ALL 729/729 minimal raysets.
  [3/6] Cert 2 (`certs/cert_unconstrained_records_exact_r10.json.gz`, exact Q / Q(i)):
        Exact rational Cayley U = (I-A)(I+A)^{-1} reconstruction & exact unitarity /
        Stiefel POVM completeness, dual-method exact PD (forward Z[i] Sylvester + reverse-
        (2,1,0) Q(i) Fraction LDL^dag with full reconstruction), exact 100% word coverage
        (243, 243, 324, 729, 729 words + extra real W_R witness on rec_m5_SO3), exact
        I_3/3 not in W_C duals, and exact rational record-beat margins for all 5 records:
        rec_m5_SO3, rec_m5_U3, rec_m5_mix_33334, rec_m6_SO3, rec_m6_U3.
  [4/6] Deep zero-float receipt reconciliation (via json parse_float=Fraction) of
        Phase 1 (100 configs), Phase 2 (48 trials, 9 cases, 19 witnesses), and
        Phase 2D (22 witnesses + 8 paths = 48 points, 0 alarms).
  [5/6] 38 non-vacuous built-in hostile negative controls routed through real verifier
        functions (zero `and False` placeholders).
  [6/6] Optional `--write-summary` producing zero-drift `results/nonmax_dev56_summary_r10.json`.
"""
import copy
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

# ==================== HARDENED STARTUP GUARDS ====================
if sys.flags.optimize != 0:
    sys.stderr.write("FATAL: verifier refuses Python optimization (-O / -OO).\n")
    sys.exit(2)
if os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("FATAL: verifier refuses PYTHONOPTIMIZE environment setting.\n")
    sys.exit(2)

HERE = Path(__file__).resolve().parent


# ==================== STRICT JSON & INTEGER PARSING ====================

def is_strict_int(x):
    return type(x) is int


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_float(s):
    raise ValueError(f"Float/scientific literal forbidden in exact cert: {s!r}")


def _reject_const(s):
    raise ValueError(f"Non-standard JSON constant forbidden: {s!r}")


def load_exact_json_str(text):
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_reject_float,
        parse_constant=_reject_const,
    )


def load_exact_gz(path):
    raw = gzip.decompress(Path(path).read_bytes()).decode("utf-8")
    return load_exact_json_str(raw)


def _receipt_const(s):
    if s == "Infinity":
        return "INF"
    raise ValueError(f"Non-standard JSON constant forbidden: {s!r}")


def load_receipt_json(path):
    return json.loads(
        Path(path).read_text(encoding="utf-8"),
        object_pairs_hook=_reject_dup_keys,
        parse_float=Fraction,
        parse_constant=_receipt_const,
    )


def load_receipt_jsonl(path):
    rows = []
    for ln in Path(path).read_text(encoding="utf-8").splitlines():
        if ln.strip():
            rows.append(
                json.loads(
                    ln,
                    object_pairs_hook=_reject_dup_keys,
                    parse_float=Fraction,
                    parse_constant=_reject_const,
                )
            )
    return rows


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ==================== EXACT ARITHMETIC OVER Z[sqrt(-D)] / Q(sqrt(-D)) ====================

def qd_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qd_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qd_mul(x, y, D):
    return (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qd_cj(x):
    return (x[0], -x[1])


def qd_n2(x, D):
    return x[0] * x[0] + D * x[1] * x[1]


def qd_div(x, y, D):
    n = qd_n2(y, D)
    if n == 0:
        raise ZeroDivisionError("Zero denominator in Q(sqrt(-D))")
    num = qd_mul(x, qd_cj(y), D)
    return (num[0] / n, num[1] / n)


def v_dot(u, v, D):
    s = (0, 0)
    for a, b in zip(u, v):
        s = qd_add(s, qd_mul(qd_cj(a), b, D))
    return s


def v_cross_herm(u, v, D):
    def det2(a1, a2, b1, b2):
        return qd_sub(qd_mul(a1, b2, D), qd_mul(a2, b1, D))
    return (
        qd_cj(det2(u[1], u[2], v[1], v[2])),
        qd_cj(det2(u[2], u[0], v[2], v[0])),
        qd_cj(det2(u[0], u[1], v[0], v[1])),
    )


def v_gcd_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, abs(a))
        g = math.gcd(g, abs(b))
    if g <= 1:
        return tuple(v)
    return tuple((a // g, b // g) for a, b in v)


def plane_cols_9(u, v, D):
    def outer(a, b):
        return [[qd_mul(a[i], qd_cj(b[j]), D) for j in range(3)] for i in range(3)]

    def to9(M):
        if M[0][0][1] != 0 or M[1][1][1] != 0 or M[2][2][1] != 0:
            raise ValueError("Non-Hermitian diagonal entry in plane_cols_9")
        return [
            M[0][0][0], M[1][1][0], M[2][2][0],
            M[0][1][0], M[0][1][1],
            M[0][2][0], M[0][2][1],
            M[1][2][0], M[1][2][1],
        ]

    uu = outer(u, u)
    vv = outer(v, v)
    uv = outer(u, v)
    vu = outer(v, u)
    sym = [[qd_add(uv[i][j], vu[i][j]) for j in range(3)] for i in range(3)]
    sk = [[qd_mul((0, 1), qd_sub(uv[i][j], vu[i][j]), D) for j in range(3)] for i in range(3)]
    return [to9(uu), to9(vv), to9(sym), to9(sk)]


def dot9_int(h9, x9, D):
    return (
        h9[0] * x9[0] + h9[1] * x9[1] + h9[2] * x9[2]
        + 2 * (
            h9[3] * x9[3] + D * h9[4] * x9[4]
            + h9[5] * x9[5] + D * h9[6] * x9[6]
            + h9[7] * x9[7] + D * h9[8] * x9[8]
        )
    )


def check_dual_ray_psd(h9, pcols, D):
    c0, c1, c2, c3 = pcols
    p = dot9_int(h9, c0, D)
    q = dot9_int(h9, c1, D)
    s2 = dot9_int(h9, c2, D)
    s3 = dot9_int(h9, c3, D)
    return p >= 0 and q >= 0 and (4 * D * p * q >= D * s2 * s2 + s3 * s3)


# ==================== DUAL-METHOD EXACT POSITIVE DEFINITENESS & INVARIANTS ====================

def check_pd_both_qd(G9_num, G_den, D, require_real=False):
    """Exact dual-method PD verification for 3x3 Hermitian G = G9_num / G_den over Q(sqrt(-D)):
      1. Forward Sylvester principal minors (m1, m2, det) in exact Z.
      2. Independent reverse-(2,1,0) Fraction LDL^dag factorization over Q(sqrt(-D))
         with strictly positive diagonal pivots AND full 3x3 L D L^dag == M_rev check!
    Returns exact rational invariants dict (trG2, d_F_sq, detG, c1, lmin_lb, lmax_ub, ...).
    """
    if not (isinstance(G9_num, list) and len(G9_num) == 9 and all(is_strict_int(x) for x in G9_num)):
        raise ValueError("G9_num must be a list of 9 strict ints")
    if not (is_strict_int(G_den) and G_den > 0):
        raise ValueError("G_den must be a positive strict int")
    h0, h1, h2, r01, i01, r02, i02, r12, i12 = G9_num
    if h0 + h1 + h2 != G_den:
        raise ValueError(f"Tr(G) != 1: {h0 + h1 + h2} != {G_den}")
    if require_real and (i01 != 0 or i02 != 0 or i12 != 0):
        raise ValueError("Real state witness has nonzero imaginary part")

    # Method 1: Forward Sylvester minors over Z
    n01 = r01 * r01 + D * i01 * i01
    n02 = r02 * r02 + D * i02 * i02
    n12 = r12 * r12 + D * i12 * i12
    m1 = h0
    m2 = h0 * h1 - n01
    cross = 2 * (r01 * (r02 * r12 + D * i02 * i12) + D * i01 * (i02 * r12 - r02 * i12))
    det_num = h0 * h1 * h2 + cross - h0 * n12 - h1 * n02 - h2 * n01
    if m1 <= 0 or m2 <= 0 or det_num <= 0:
        raise ValueError(f"Forward Sylvester PD failed: m1={m1}, m2={m2}, det={det_num}")

    # Method 2: Reverse-(2,1,0) Fraction LDL^dag over Q(sqrt(-D)) + full matrix reconstruction
    G_mat = [
        [(Fraction(h0, G_den), Fraction(0)), (Fraction(r01, G_den), Fraction(i01, G_den)), (Fraction(r02, G_den), Fraction(i02, G_den))],
        [(Fraction(r01, G_den), Fraction(-i01, G_den)), (Fraction(h1, G_den), Fraction(0)), (Fraction(r12, G_den), Fraction(i12, G_den))],
        [(Fraction(r02, G_den), Fraction(-i02, G_den)), (Fraction(r12, G_den), Fraction(-i12, G_den)), (Fraction(h2, G_den), Fraction(0))],
    ]
    perm = (2, 1, 0)
    M = [[G_mat[perm[a]][perm[b]] for b in range(3)] for a in range(3)]
    L = [[(Fraction(1), Fraction(0)) if a == b else (Fraction(0), Fraction(0)) for b in range(3)] for a in range(3)]
    diag_d = [Fraction(0), Fraction(0), Fraction(0)]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            lk = L[j][k]
            s = (s[0] - diag_d[k] * qd_n2(lk, D), s[1])
        if s[1] != 0 or s[0] <= 0:
            raise ValueError(f"Reverse-(2,1,0) LDL^dag failed at pivot {j}: {s}")
        diag_d[j] = s[0]
        for i in range(j + 1, 3):
            num = M[i][j]
            for k in range(j):
                prod = qd_mul(L[i][k], qd_cj(L[j][k]), D)
                num = qd_sub(num, (diag_d[k] * prod[0], diag_d[k] * prod[1]))
            L[i][j] = (num[0] / diag_d[j], num[1] / diag_d[j])

    # Full 3x3 exact reconstruction L @ diag(diag_d) @ L^dag == M
    for i in range(3):
        for j in range(3):
            acc = (Fraction(0), Fraction(0))
            for k in range(3):
                prod = qd_mul(L[i][k], qd_cj(L[j][k]), D)
                acc = qd_add(acc, (diag_d[k] * prod[0], diag_d[k] * prod[1]))
            if acc != M[i][j]:
                raise ValueError(f"Reverse LDL^dag reconstruction mismatch at ({i},{j})")

    det_Q = Fraction(det_num, G_den ** 3)
    if diag_d[0] * diag_d[1] * diag_d[2] != det_Q:
        raise ValueError("Determinant mismatch between Sylvester and reverse LDL^dag")

    # Exact rational spectral invariants: char poly p(x) = x^3 - x^2 + c1*x - det_Q
    trG2_num = h0 * h0 + h1 * h1 + h2 * h2 + 2 * (n01 + n02 + n12)
    trG2_Q = Fraction(trG2_num, G_den * G_den)
    dF2_Q = trG2_Q - Fraction(1, 3)
    if dF2_Q < 0:
        raise ValueError("Impossible negative d_F^2")
    c1_Q = (Fraction(1) - trG2_Q) / 2  # sum_{i<j} lam_i lam_j = (1 - Tr(G^2))/2

    # Exact rational 6-digit decimal bounds on d_F via integer isqrt (ZERO floats!)
    scale12 = 10 ** 12
    dF_scaled = math.isqrt((dF2_Q.numerator * scale12) // dF2_Q.denominator)
    # Exact char poly p(2/3) check for lambda_max < 2/3:
    # Since Tr(G) = 1 and G > 0, if p(2/3) > 0 and p'(2/3) > 0 and 2/3 > 1/3 (inflection point of x^3 - x^2 + ...),
    # then all 3 real roots lie strictly below 2/3!
    x_ub = Fraction(2, 3)
    p_ub = x_ub ** 3 - x_ub ** 2 + c1_Q * x_ub - det_Q
    dp_ub = 3 * x_ub ** 2 - 2 * x_ub + c1_Q
    if not (p_ub > 0 and dp_ub > 0):
        raise ValueError("Universal bound lambda_max < 2/3 check failed!")

    return {
        "trG2": trG2_Q,
        "dF2": dF2_Q,
        "dF_6dec_floor_str": f"{dF_scaled // 10**6}.{dF_scaled % 10**6:06d}",
        "detG": det_Q,
        "c1": c1_Q,
    }


def frac_rref_rank(rows_int, reverse_cols=False):
    """Exact Q-rank via Fraction RREF (supports forward or reversed column order)."""
    if not rows_int:
        return 0
    nrows = len(rows_int)
    ncols = len(rows_int[0])
    col_order = list(range(ncols - 1, -1, -1)) if reverse_cols else list(range(ncols))
    M = [[Fraction(rows_int[r][c]) for c in col_order] for r in range(nrows)]
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for j in range(col, ncols):
            M[rank][j] /= pv
        for r in range(nrows):
            if r != rank and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, ncols):
                    M[r][j] -= fac * M[rank][j]
        rank += 1
    return rank


# ==================== [1/6] CANONICAL E57 IN Z[sqrt(-3)] ====================

def build_canonical_e57():
    """Algebraically generate all 57 projective rays over Z[sqrt(-3)] with entries in
    {0, 2*zeta_6^k} and discover all 22 complete orthogonal triples from scratch."""
    # 2 * {0, 1, zeta_6, zeta_6^2, -1, zeta_6^4, zeta_6^5} in Z[sqrt(-3)]
    sym_s = [(0, 0), (2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    raw_rays = [((0, 0), (0, 0), (2, 0))]
    for s in sym_s:
        raw_rays.append(((0, 0), (2, 0), s))
    for s1 in sym_s:
        for s2 in sym_s:
            raw_rays.append(((2, 0), s1, s2))
    rays = [v_gcd_red(r) for r in raw_rays]
    if len(rays) != 57 or len(set(rays)) != 57:
        raise ValueError(f"Expected 57 distinct E57 rays, got {len(set(rays))}")

    # Verify all 57 rays are projectively distinct (no pair proportional over Q(sqrt(-3)))
    adj = [set() for _ in range(57)]
    for i in range(57):
        for j in range(i + 1, 57):
            if v_cross_herm(rays[i], rays[j], 3) == ((0, 0), (0, 0), (0, 0)):
                raise ValueError(f"Projectively duplicate E57 rays {i}, {j}")
            if v_dot(rays[i], rays[j], 3) == (0, 0):
                adj[i].add(j)
                adj[j].add(i)

    bases = []
    for i in range(57):
        for j in sorted(adj[i]):
            if j <= i:
                continue
            for k in sorted(adj[i] & adj[j]):
                if k > j:
                    bases.append((i, j, k))
    if len(bases) != 22:
        raise ValueError(f"Expected 22 exact E57 ONBs, found {len(bases)}")
    return rays, bases


def compute_minimal_raysets(sr):
    """Exact subset-minimal raysets covering all prod(len(s)) words of setting tuple list sr."""
    masks = set()
    for word in itertools.product(*sr):
        mk = 0
        for ri in word:
            mk |= (1 << ri)
        masks.add(mk)
    # Keep subset-minimal masks (sorted by popcount)
    by_pc = sorted(masks, key=lambda x: (bin(x).count("1"), x))
    minimal = []
    for mk in by_pc:
        if not any((prev & mk) == prev for prev in minimal):
            minimal.append(mk)
    minimal.sort()
    nr = max(ri for s in sr for ri in s) + 1
    rsets = [[r for r in range(nr) if (mk >> r) & 1] for mk in minimal]
    return set(tuple(rs) for rs in rsets), rsets


def setup_e57_sub(rays, bases, bidxs):
    sgr = [bases[b] for b in bidxs]
    used = sorted({x for s in sgr for x in s})
    g2l = {x: i for i, x in enumerate(used)}
    lrays = [rays[x] for x in used]
    sr = [tuple(g2l[x] for x in s) for s in sgr]
    pcols = [None] * len(lrays)
    for s in sr:
        for o in range(3):
            ri = s[o]
            if pcols[ri] is None:
                u = lrays[s[(o + 1) % 3]]
                v = lrays[s[(o + 2) % 3]]
                if v_dot(lrays[ri], u, 3) != (0, 0) or v_dot(lrays[ri], v, 3) != (0, 0):
                    raise ValueError("E57 plane basis not orthogonal")
                pcols[ri] = plane_cols_9(u, v, 3)
    return lrays, sr, pcols


# ==================== [2/6] CERT 1 VERIFIER (Z[sqrt(-3)] LIBRARY BASELINES) ====================

def verify_rset_covers_all_settings(rset, sr, nr):
    if not (isinstance(rset, list) and len(rset) >= 1 and all(is_strict_int(r) and 0 <= r < nr for r in rset)):
        raise ValueError(f"Invalid rayset indices: {rset}")
    rset_s = set(rset)
    if len(rset_s) != len(rset):
        raise ValueError(f"Duplicate ray index in rayset: {rset}")
    for s in sr:
        if not any(r in rset_s for r in s):
            raise ValueError(f"Rayset {rset} misses setting {s}")


def verify_word_decomp_block(G9_num, G_den, pcols, rset, cd, blks, D, require_real=False):
    if not (is_strict_int(cd) and cd > 0):
        raise ValueError(f"Invalid common_den: {cd}")
    if not (isinstance(blks, list) and len(blks) >= 1):
        raise ValueError("Empty block list in decomposition")
    rset_s = set(rset)
    seen_ri = set()
    lhs = [0] * 9
    for blk in blks:
        if not (isinstance(blk, list) and len(blk) == 5 and all(is_strict_int(x) for x in blk)):
            raise ValueError(f"Malformed decomposition block: {blk}")
        ri, a, b, cr, ci = blk
        if ri not in rset_s:
            raise ValueError(f"Block ray {ri} not in word rayset {rset}")
        if ri in seen_ri:
            raise ValueError(f"Duplicate block ray {ri} in word decomposition")
        seen_ri.add(ri)
        if require_real and ci != 0:
            raise ValueError("Real decomposition has nonzero ci")
        if a < 0 or b < 0 or (a * b < cr * cr + D * ci * ci):
            raise ValueError(f"2x2 PSD failed on ray {ri}: a={a}, b={b}, cr={cr}, ci={ci}, D={D}")
        c0, c1, c2, c3 = pcols[ri]
        for rw in range(9):
            lhs[rw] += a * c0[rw] + b * c1[rw] + cr * c2[rw] + ci * c3[rw]
    for rw in range(9):
        if lhs[rw] * G_den != cd * G9_num[rw]:
            raise ValueError(f"Exact integer sum mismatch at coord {rw}: {lhs[rw]*G_den} != {cd*G9_num[rw]}")


def verify_library_baselines(cert, rays, bases):
    if not isinstance(cert, dict):
        raise ValueError("Cert 1 root must be a dict")
    req_top = {"kind", "field_D", "cabello5_W_singleton", "e57_m5_record", "e57_m6_nonI3_record"}
    if set(cert.keys()) != req_top:
        raise ValueError(f"Cert 1 unexpected keys: {set(cert.keys())}")
    if cert["kind"] != "round10_library_baselines_exact_zsqrt3" or cert["field_D"] != 3:
        raise ValueError("Cert 1 header/field_D mismatch")

    # 1) Hesse+B1: W_C = {I_3/3}
    # This frozen certificate key predates the projector identity correction.
    cab = cert["cabello5_W_singleton"]
    if cab["e57_bases"] != [0, 1, 10, 12, 14] or cab["m"] != 5:
        raise ValueError("Hesse+B1 bases mismatch")
    lr_c, sr_c, pcols_c = setup_e57_sub(rays, bases, cab["e57_bases"])
    if cab["nr"] != len(lr_c) or len(lr_c) != 14:
        raise ValueError("Hesse+B1 nr mismatch")
    duals = cab["duals"]
    if not (isinstance(duals, list) and len(duals) >= 9):
        raise ValueError("Hesse+B1 duals too few")
    sum_h = [0] * 9
    H_rows = []
    for entry in duals:
        if not (isinstance(entry, list) and len(entry) == 3):
            raise ValueError("Malformed Hesse+B1 dual entry")
        rset, h9, w = entry
        verify_rset_covers_all_settings(rset, sr_c, len(lr_c))
        if not (isinstance(h9, list) and len(h9) == 9 and all(is_strict_int(x) for x in h9)):
            raise ValueError("Malformed h9 in Hesse+B1")
        if not (is_strict_int(w) and w > 0):
            raise ValueError(f"Hesse+B1 dual weight must be strictly positive: {w}")
        if h9[0] + h9[1] + h9[2] != 0:
            raise ValueError(f"Hesse+B1 dual not traceless: Tr={h9[0]+h9[1]+h9[2]}")
        for ri in rset:
            if not check_dual_ray_psd(h9, pcols_c[ri], 3):
                raise ValueError(f"Hesse+B1 dual fails 2x2 PSD on ray {ri}")
        for j in range(9):
            sum_h[j] += w * h9[j]
        H_rows.append(h9)
    if any(x != 0 for x in sum_h):
        raise ValueError(f"Hesse+B1 weighted dual sum != 0: {sum_h}")
    rk_fwd = frac_rref_rank(H_rows, reverse_cols=False)
    rk_rev = frac_rref_rank(H_rows, reverse_cols=True)
    if rk_fwd != 8 or rk_rev != 8:
        raise ValueError(f"Hesse+B1 dual Q-rank != 8: fwd={rk_fwd}, rev={rk_rev}")

    # 2) E57 m=5 [0,10,11,16,21]
    m5 = cert["e57_m5_record"]
    if m5["e57_bases"] != [0, 10, 11, 16, 21] or m5["m"] != 5:
        raise ValueError("E57 m=5 bases mismatch")
    lr_5, sr_5, pcols_5 = setup_e57_sub(rays, bases, m5["e57_bases"])
    min_set_5, _ = compute_minimal_raysets(sr_5)
    if m5["nr"] != len(lr_5) or m5["nw_min_raysets"] != len(min_set_5):
        raise ValueError("E57 m=5 nr or minimal rayset count mismatch")
    inv5 = check_pd_both_qd(m5["G9_num"], m5["G_den"], 3)
    if m5["G9_num"] != [3, 4, 4, 0, 0, 0, 0, 0, 0] or m5["G_den"] != 11:
        raise ValueError("E57 m=5 expected exact G = diag(3,4,4)/11")
    if inv5["dF2"] != Fraction(2, 363) or inv5["trG2"] != Fraction(41, 121):
        raise ValueError("E57 m=5 exact rational invariant mismatch")
    seen_5 = set()
    for item in m5["min_rayset_decomps"]:
        if not (isinstance(item, list) and len(item) == 3):
            raise ValueError("Malformed E57 m=5 decomp item")
        rset, cd, blks = item
        key = tuple(sorted(rset))
        if key in seen_5:
            raise ValueError(f"Duplicate minimal rayset in E57 m=5: {key}")
        seen_5.add(key)
        verify_word_decomp_block(m5["G9_num"], m5["G_den"], pcols_5, rset, cd, blks, 3)
    if seen_5 != min_set_5:
        raise ValueError(f"E57 m=5 minimal rayset coverage mismatch: {len(seen_5)} vs {len(min_set_5)}")
    td = m5["tightness_dual"]
    if not isinstance(td, dict):
        raise ValueError("Missing E57 m=5 tightness_dual")
    verify_rset_covers_all_settings(td["rset"], sr_5, len(lr_5))
    h9_t = td["h9"]
    if not (isinstance(h9_t, list) and len(h9_t) == 9 and all(is_strict_int(x) for x in h9_t)):
        raise ValueError("Malformed tightness_dual h9")
    for ri in td["rset"]:
        if not check_dual_ray_psd(h9_t, pcols_5[ri], 3):
            raise ValueError(f"E57 m=5 tightness dual fails PSD on ray {ri}")
    v_targ = dot9_int(h9_t, td["target_g9_num"], 3)
    v_344 = dot9_int(h9_t, [3, 4, 4, 0, 0, 0, 0, 0, 0], 3)
    if v_targ != td["val_at_target"] or v_targ >= 0:
        raise ValueError(f"E57 m=5 tightness dual fails strict separation: {v_targ}")
    if v_344 != td["val_at_344"] or v_344 != 0:
        raise ValueError(f"E57 m=5 tightness dual not tight at diag(3,4,4)/11: {v_344}")

    # 3) E57 m=6 [1,4,11,12,16,17]
    m6 = cert["e57_m6_nonI3_record"]
    if m6["e57_bases"] != [1, 4, 11, 12, 16, 17] or m6["m"] != 6:
        raise ValueError("E57 m=6 bases mismatch")
    lr_6, sr_6, pcols_6 = setup_e57_sub(rays, bases, m6["e57_bases"])
    min_set_6, _ = compute_minimal_raysets(sr_6)
    if m6["nr"] != len(lr_6) or m6["nw_min_raysets"] != len(min_set_6):
        raise ValueError("E57 m=6 nr or minimal rayset count mismatch")
    ni3 = m6["not_in_W_at_I3"]
    verify_rset_covers_all_settings(ni3["rset"], sr_6, len(lr_6))
    h9_i = ni3["h9"]
    if not (isinstance(h9_i, list) and len(h9_i) == 9 and all(is_strict_int(x) for x in h9_i)):
        raise ValueError("Malformed E57 m=6 not_in_W_at_I3 h9")
    tr_hi = h9_i[0] + h9_i[1] + h9_i[2]
    if tr_hi != ni3["tr_H_I"] or tr_hi >= 0:
        raise ValueError(f"E57 m=6 not_in_W_at_I3 Tr(H_I) must be < 0: {tr_hi}")
    for ri in ni3["rset"]:
        if not check_dual_ray_psd(h9_i, pcols_6[ri], 3):
            raise ValueError(f"E57 m=6 I_3/3 dual fails PSD on ray {ri}")
    inv6 = check_pd_both_qd(m6["G9_num"], m6["G_den"], 3)
    if inv6["dF2"] <= Fraction(132, 1000) ** 2:
        raise ValueError(f"E57 m=6 d_F^2 too small: {inv6['dF2']}")
    seen_6 = set()
    for item in m6["min_rayset_decomps"]:
        if not (isinstance(item, list) and len(item) == 3):
            raise ValueError("Malformed E57 m=6 decomp item")
        rset, cd, blks = item
        key = tuple(sorted(rset))
        if key in seen_6:
            raise ValueError(f"Duplicate minimal rayset in E57 m=6: {key}")
        seen_6.add(key)
        verify_word_decomp_block(m6["G9_num"], m6["G_den"], pcols_6, rset, cd, blks, 3)
    if seen_6 != min_set_6:
        raise ValueError(f"E57 m=6 minimal rayset coverage mismatch: {len(seen_6)} vs {len(min_set_6)}")

    return {
        "hesse_b1_E57": list(cab["e57_bases"]),
        "hesse_b1_duals": len(duals),
        "hesse_b1_rank": rk_fwd,
        "e57_m5_raysets": len(seen_5),
        "e57_m5_dF2": str(inv5["dF2"]),
        "e57_m5_dF_6dec": inv5["dF_6dec_floor_str"],
        "e57_m6_raysets": len(seen_6),
        "e57_m6_trHI": tr_hi,
        "e57_m6_dF2": str(inv6["dF2"]),
        "e57_m6_dF_6dec": inv6["dF_6dec_floor_str"],
    }


# ==================== [3/6] CERT 2 VERIFIER (EXACT Q / Q(i) RATIONAL CAYLEY RECORDS) ====================

def reconstruct_exact_cayley_qi(A_num, A_den, k, is_real):
    """Verify skew-Hermitian A_num / A_den and compute exact U_Q = (I - A)(I + A)^{-1} over Q(i),
    verifying exact U_Q^dag U_Q == I_k and U_Q U_Q^dag == I_k."""
    if not (is_strict_int(A_den) and A_den > 0):
        raise ValueError(f"Invalid A_den: {A_den}")
    if not (isinstance(A_num, list) and len(A_num) == k):
        raise ValueError("A_num dimension mismatch")
    for i in range(k):
        row = A_num[i]
        if not (isinstance(row, list) and len(row) == k):
            raise ValueError("A_num row dimension mismatch")
        for j in range(k):
            ent = row[j]
            if not (isinstance(ent, list) and len(ent) == 2 and is_strict_int(ent[0]) and is_strict_int(ent[1])):
                raise ValueError(f"A_num[{i}][{j}] must be [int, int]")
            if is_real and ent[1] != 0:
                raise ValueError(f"Real Cayley A_num[{i}][{j}] has nonzero imag part")
    for i in range(k):
        if A_num[i][i][0] != 0:
            raise ValueError(f"Skew-Hermitian A_num[{i}][{i}] has nonzero real diagonal")
        for j in range(i + 1, k):
            r_ij, i_ij = A_num[i][j]
            r_ji, i_ji = A_num[j][i]
            if r_ji != -r_ij or i_ji != i_ij:
                raise ValueError(f"A_num not skew-Hermitian at ({i},{j})")

    # Invert (I + A) over Q(i)
    IpA = []
    ImA = []
    for i in range(k):
        rp, rm = [], []
        for j in range(k):
            one = (Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))
            a = (Fraction(A_num[i][j][0], A_den), Fraction(A_num[i][j][1], A_den))
            rp.append(qd_add(one, a))
            rm.append(qd_sub(one, a))
        IpA.append(rp)
        ImA.append(rm)

    aug = [
        [IpA[i][j] for j in range(k)]
        + [((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))) for j in range(k)]
        for i in range(k)
    ]
    for col in range(k):
        piv = None
        for rw in range(col, k):
            if aug[rw][col] != (Fraction(0), Fraction(0)):
                piv = rw
                break
        if piv is None:
            raise ValueError("Singular (I + A) in Cayley transform")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, 2 * k):
            aug[col][j] = qd_div(aug[col][j], pv, 1)
        for rw in range(k):
            if rw != col and aug[rw][col] != (Fraction(0), Fraction(0)):
                fac = aug[rw][col]
                for j in range(col, 2 * k):
                    aug[rw][j] = qd_sub(aug[rw][j], qd_mul(fac, aug[col][j], 1))
    Inv = [aug[i][k:] for i in range(k)]

    U_Q = [[(Fraction(0), Fraction(0)) for _ in range(k)] for _ in range(k)]
    for i in range(k):
        for j in range(k):
            s = (Fraction(0), Fraction(0))
            for t in range(k):
                s = qd_add(s, qd_mul(ImA[i][t], Inv[t][j], 1))
            U_Q[i][j] = s

    # Verify BOTH U_Q^dag U_Q == I_k and U_Q U_Q^dag == I_k
    for i in range(k):
        for j in range(k):
            s1 = (Fraction(0), Fraction(0))
            s2 = (Fraction(0), Fraction(0))
            for t in range(k):
                s1 = qd_add(s1, qd_mul(qd_cj(U_Q[t][i]), U_Q[t][j], 1))
                s2 = qd_add(s2, qd_mul(U_Q[i][t], qd_cj(U_Q[j][t]), 1))
            exp = (Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))
            if s1 != exp or s2 != exp:
                raise ValueError(f"Cayley unitarity failed at ({i},{j})")
    return U_Q


def verify_single_record(rec, min_dF2_map):
    req_keys = {
        "name", "ks", "is_real", "cayley_settings", "G9_num", "G_den",
        "not_in_W_at_I3", "word_decomps", "extra_real_G_witness",
    }
    if not isinstance(rec, dict) or set(rec.keys()) != req_keys:
        raise ValueError(f"Record schema mismatch: {set(rec.keys()) if isinstance(rec, dict) else type(rec)}")
    name = rec["name"]
    ks = rec["ks"]
    is_real = rec["is_real"]
    if type(is_real) is not bool:
        raise ValueError("is_real must be bool")
    if not (isinstance(ks, list) and len(ks) in (5, 6) and all(is_strict_int(k) and k in (3, 4) for k in ks)):
        raise ValueError(f"Invalid ks for {name}: {ks}")
    c_specs = rec["cayley_settings"]
    if not (isinstance(c_specs, list) and len(c_specs) == len(ks)):
        raise ValueError(f"cayley_settings length mismatch for {name}")

    rays_z = []
    pcols = []
    sr = []
    # Also verify universal lambda_max <= 2/3 premise on EVERY certified setting!
    # For every coordinate axis e_j (j=0,1,2), max_a |V_{j,a}|^2 / ||V_{:,a}||^2 >= 1/3 (exact Q)!
    for x, (spec, k) in enumerate(zip(c_specs, ks)):
        if not isinstance(spec, dict) or set(spec.keys()) != {"k", "A_num", "A_den"}:
            raise ValueError(f"Malformed cayley_settings[{x}] in {name}")
        if spec["k"] != k:
            raise ValueError(f"cayley_settings[{x}].k mismatch in {name}")
        U_Q = reconstruct_exact_cayley_qi(spec["A_num"], spec["A_den"], k, is_real)
        V_Q = U_Q[:3]  # 3 x k exact Stiefel: V_Q V_Q^dag == I_3!
        for i in range(3):
            for j in range(3):
                s = (Fraction(0), Fraction(0))
                for a in range(k):
                    s = qd_add(s, qd_mul(V_Q[i][a], qd_cj(V_Q[j][a]), 1))
                exp = (Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))
                if s != exp:
                    raise ValueError(f"POVM completeness V V^dag == I_3 failed in {name} setting {x}")

        col_z = []
        col_norms_Q = []
        for a in range(k):
            n2_Q = Fraction(0)
            cd = 1
            for i in range(3):
                n2_Q += qd_n2(V_Q[i][a], 1)
                for part in V_Q[i][a]:
                    cd = (cd * part.denominator) // math.gcd(cd, part.denominator)
            if n2_Q <= 0:
                raise ValueError(f"Zero POVM column ({x},{a}) in {name}")
            col_norms_Q.append(n2_Q)
            vz = v_gcd_red([(int(V_Q[i][a][0] * cd), int(V_Q[i][a][1] * cd)) for i in range(3)])
            if all(z == (0, 0) for z in vz):
                raise ValueError(f"Zero integer ray ({x},{a}) in {name}")
            col_z.append(vz)

        # Universal lemma premise: sum_a E_a = I_3 => for every basis e_j, sum_a |V_{j,a}|^2 = 1 and sum_a ||V_{:,a}||^2 = 3,
        # hence there exists an outcome a with |V_{j,a}|^2 / ||V_{:,a}||^2 >= 1/3!
        for j in range(3):
            if not any(3 * qd_n2(V_Q[j][a], 1) >= col_norms_Q[a] for a in range(k)):
                raise ValueError(f"Universal 1/3-overlap identity failed at {name} setting {x} axis {j}")

        setting_ids = []
        for a in range(k):
            ri = len(rays_z)
            rays_z.append(col_z[a])
            if k == 3:
                u_p = col_z[(a + 1) % 3]
                v_p = col_z[(a + 2) % 3]
            else:
                vz = col_z[a]
                p_idx = max(range(3), key=lambda j: (qd_n2(vz[j], 1), -j))
                q_idxs = [j for j in range(3) if j != p_idx]

                def mk_orth(q):
                    vec = [(0, 0), (0, 0), (0, 0)]
                    vec[p_idx] = (-vz[q][0], vz[q][1])
                    vec[q] = (vz[p_idx][0], -vz[p_idx][1])
                    return v_gcd_red(vec)

                u_p = mk_orth(q_idxs[0])
                v_p = mk_orth(q_idxs[1])
            if v_dot(col_z[a], u_p, 1) != (0, 0) or v_dot(col_z[a], v_p, 1) != (0, 0):
                raise ValueError(f"Plane basis not orthogonal to ray ({x},{a}) in {name}")
            if v_cross_herm(u_p, v_p, 1) == ((0, 0), (0, 0), (0, 0)):
                raise ValueError(f"Plane basis linearly dependent at ({x},{a}) in {name}")
            pcols.append(plane_cols_9(u_p, v_p, 1))
            setting_ids.append(ri)
        sr.append(tuple(setting_ids))

    # Primary G dual-method PD + exact word decompositions across ALL prod(ks) words
    inv = check_pd_both_qd(rec["G9_num"], rec["G_den"], 1, require_real=False)
    if name in min_dF2_map and inv["dF2"] <= min_dF2_map[name]:
        raise ValueError(f"Record {name} d_F^2={inv['dF2']} failed minimum threshold {min_dF2_map[name]}")

    all_words = set(itertools.product(*[range(k) for k in ks]))
    seen_words = set()
    wds = rec["word_decomps"]
    if not isinstance(wds, list):
        raise ValueError(f"word_decomps not a list in {name}")
    for item in wds:
        if not (isinstance(item, list) and len(item) == 3):
            raise ValueError(f"Malformed word_decomp entry in {name}")
        w, cd, blks = item
        if not (isinstance(w, list) and len(w) == len(ks) and all(is_strict_int(o) and 0 <= o < ks[x] for x, o in enumerate(w))):
            raise ValueError(f"Invalid word tuple {w} in {name}")
        wt = tuple(w)
        if wt in seen_words:
            raise ValueError(f"Duplicate word {wt} in {name}")
        seen_words.add(wt)
        rset = [sr[x][wt[x]] for x in range(len(ks))]
        verify_word_decomp_block(rec["G9_num"], rec["G_den"], pcols, rset, cd, blks, 1, require_real=False)
    if seen_words != all_words:
        raise ValueError(f"Word coverage mismatch in {name}: {len(seen_words)} vs {len(all_words)}")

    # Exact I_3/3 not in W_C dual
    ni3 = rec["not_in_W_at_I3"]
    if not (isinstance(ni3, dict) and set(ni3.keys()) == {"word", "h9", "tr_H_I"}):
        raise ValueError(f"Missing or malformed not_in_W_at_I3 in {name}")
    w_i = ni3["word"]
    if not (isinstance(w_i, list) and len(w_i) == len(ks) and all(is_strict_int(o) and 0 <= o < ks[x] for x, o in enumerate(w_i))):
        raise ValueError(f"Invalid not_in_W_at_I3 word in {name}")
    h9_i = ni3["h9"]
    if not (isinstance(h9_i, list) and len(h9_i) == 9 and all(is_strict_int(x) for x in h9_i)):
        raise ValueError(f"Malformed not_in_W_at_I3 h9 in {name}")
    tr_hi = h9_i[0] + h9_i[1] + h9_i[2]
    if tr_hi != ni3["tr_H_I"] or tr_hi >= 0:
        raise ValueError(f"not_in_W_at_I3 Tr(H_I) >= 0 in {name}: {tr_hi}")
    rset_i = [sr[x][w_i[x]] for x in range(len(ks))]
    for ri in rset_i:
        if not check_dual_ray_psd(h9_i, pcols[ri], 1):
            raise ValueError(f"not_in_W_at_I3 dual fails PSD on ray {ri} in {name}")

    # Optional exact real G_R witness (rec_m5_SO3)
    extra_summary = None
    ex = rec["extra_real_G_witness"]
    if ex is not None:
        if not is_real:
            raise ValueError(f"extra_real_G_witness present on complex record {name}")
        if not (isinstance(ex, dict) and set(ex.keys()) == {"G9_num", "G_den", "word_decomps"}):
            raise ValueError(f"Malformed extra_real_G_witness in {name}")
        inv_r = check_pd_both_qd(ex["G9_num"], ex["G_den"], 1, require_real=True)
        if inv_r["dF2"] <= Fraction(145, 10000) ** 2:
            raise ValueError(f"extra_real_G_witness d_F^2 too small: {inv_r['dF2']}")
        seen_r = set()
        for item in ex["word_decomps"]:
            if not (isinstance(item, list) and len(item) == 3):
                raise ValueError("Malformed extra_real_G_witness word entry")
            w, cd, blks = item
            wt = tuple(w)
            if wt not in all_words or wt in seen_r:
                raise ValueError(f"Invalid/dup word {wt} in extra_real_G_witness")
            seen_r.add(wt)
            rset = [sr[x][wt[x]] for x in range(len(ks))]
            verify_word_decomp_block(ex["G9_num"], ex["G_den"], pcols, rset, cd, blks, 1, require_real=True)
        if seen_r != all_words:
            raise ValueError("extra_real_G_witness incomplete word coverage")
        extra_summary = {"dF2": str(inv_r["dF2"]), "dF_6dec": inv_r["dF_6dec_floor_str"], "n_words": len(seen_r)}

    return {
        "name": name,
        "ks": ks,
        "is_real": is_real,
        "n_words": len(seen_words),
        "tr_H_I": tr_hi,
        "dF2": str(inv["dF2"]),
        "trG2": str(inv["trG2"]),
        "dF_6dec": inv["dF_6dec_floor_str"],
        "extra_real_G": extra_summary,
    }


def verify_unconstrained_records(cert):
    if not isinstance(cert, dict) or set(cert.keys()) != {"kind", "field_D", "records"}:
        raise ValueError("Cert 2 top-level schema mismatch")
    if cert["kind"] != "round10_unconstrained_records_exact_qi" or cert["field_D"] != 1:
        raise ValueError("Cert 2 header/field_D mismatch")
    recs = cert["records"]
    if not (isinstance(recs, list) and len(recs) == 5):
        raise ValueError(f"Expected 5 exact records in Cert 2, got {len(recs) if isinstance(recs, list) else type(recs)}")
    exp_names = ["rec_m5_SO3", "rec_m5_U3", "rec_m5_mix_33334", "rec_m6_SO3", "rec_m6_U3"]
    if [r.get("name") for r in recs] != exp_names:
        raise ValueError("Cert 2 record names mismatch")
    min_dF2_map = {
        "rec_m5_SO3": Fraction(25, 1000) ** 2,
        "rec_m5_U3": Fraction(2, 363),  # strictly beats E57 m=5 record diag(3,4,4)/11!
        "rec_m5_mix_33334": Fraction(815, 10000) ** 2,
        "rec_m6_SO3": Fraction(136, 1000) ** 2,  # > 2x real2 m=6 (0.06699)!
        "rec_m6_U3": Fraction(178, 1000) ** 2,  # >> E57 m=6 (0.13268)!
    }
    out = []
    for r in recs:
        out.append(verify_single_record(r, min_dF2_map))
    if out[0]["extra_real_G"] is None:
        raise ValueError("rec_m5_SO3 must include verified extra_real_G_witness")
    return out


# ==================== [4/6] ZERO-FLOAT RECEIPT RECONCILIATION ====================

def reconcile_receipts():
    res_dir = HERE / "results"
    # Phase 1
    p1 = load_receipt_json(res_dir / "phase1_library_baseline_r10.json")
    p1_rows = load_receipt_jsonl(res_dir / "phase1_library_baseline_r10.jsonl")
    if p1["total_configs_evaluated"] != 100 or len(p1_rows) != 100:
        raise ValueError("Phase 1 row count mismatch")
    m5_rows = [r for r in p1_rows if r["m"] == 5]
    m6_rows = [r for r in p1_rows if r["m"] == 6]
    centres = {"Hesse_B1_e57": [0, 1, 10, 12, 14], "Cabello-5_e57": [0, 10, 13, 18, 21]}
    for label, indices in centres.items():
        selected = [r["meta"]["idx"] for r in m5_rows if r["lib"] == "e57" and r["tag"] == label]
        if selected != [indices]:
            raise ValueError("Phase 1 named E57 identity mismatch")
    if len(m5_rows) != 17 or len(m6_rows) != 83:
        raise ValueError("Phase 1 m=5/6 partition mismatch")
    if p1["by_m"]["5"]["n_configs"] != 17 or p1["by_m"]["5"]["n_non_singleton"] != 6:
        raise ValueError("Phase 1 m=5 summary mismatch")
    if p1["by_m"]["6"]["n_configs"] != 83 or p1["by_m"]["6"]["n_non_singleton"] != 61:
        raise ValueError("Phase 1 m=6 summary mismatch")
    max_p1_m5 = max(r["W_C"]["best_metrics"]["d_F"] for r in m5_rows)
    max_p1_m6 = max(r["W_C"]["best_metrics"]["d_F"] for r in m6_rows)
    if max_p1_m5 != p1["by_m"]["5"]["max_d_F"] or max_p1_m6 != p1["by_m"]["6"]["max_d_F"]:
        raise ValueError("Phase 1 JSON vs JSONL max d_F mismatch")

    # Phase 2
    p2 = load_receipt_json(res_dir / "phase2_all_dev56_r10.json")
    p2_rows = load_receipt_jsonl(res_dir / "phase2_all_dev56_r10.jsonl")
    wits = load_receipt_json(res_dir / "phase2_record_witnesses_r10.json")
    if p2["total_trials"] != 48 or len(p2_rows) != 48 or p2["total_viable"] != 21:
        raise ValueError("Phase 2 trial/viable count mismatch")
    exp_cases = [
        "A1_m5_SO3", "A2_m5_U3", "B1_m6_SO3", "B2_m6_U3",
        "C1_m5_mix_C", "C2_m5_4POVM_C", "C3_m5_4POVM_R", "C4_m6_mix_C", "C5_m6_mix_R",
    ]
    if sorted(p2["by_case"].keys()) != sorted(exp_cases) or sorted(wits.keys()) != sorted(exp_cases):
        raise ValueError("Phase 2 case set mismatch")
    tot_wits = sum(len(wits[c]) for c in exp_cases)
    if tot_wits != 19:
        raise ValueError(f"Expected 19 saved witnesses, got {tot_wits}")
    for c in exp_cases:
        c_rows = [r for r in p2_rows if r["case"] == c]
        viab_rows = [r for r in c_rows if r["viable"]]
        cs = p2["by_case"][c]
        if cs["n_trials"] != len(c_rows) or cs["n_viable"] != len(viab_rows):
            raise ValueError(f"Phase 2 case {c} JSON/JSONL count mismatch")
        if cs["n_viable"] < 1:
            raise ValueError(f"Phase 2 case {c} has 0 viable witnesses")
        max_c = max(r["metrics_W_C"]["d_F"] for r in viab_rows)
        if max_c != cs["max_d_F_W_C"]:
            raise ValueError(f"Phase 2 case {c} max_d_F_W_C mismatch")

    # Phase 2D
    p2d = load_receipt_json(res_dir / "phase2d_bob_counts_r10.json")
    if p2d["n_alarms"] != 0 or p2d["n_witnesses_tested"] != 22 or p2d["n_paths_tested"] != 8:
        raise ValueError("Phase 2D summary counts or alarms mismatch")
    if len(p2d["witness_results"]) != 22 or len(p2d["path_results"]) != 8:
        raise ValueError("Phase 2D array lengths mismatch")
    for wr in p2d["witness_results"]:
        target = 8 if wr["m"] == 5 else 7
        if wr["target_T"] != target or not wr["verified_in_W"]:
            raise ValueError(f"Phase 2D witness target/in_W mismatch: {wr['name']}")
        if wr["alarm"]:
            raise ValueError(f"Phase 2D witness alarm: {wr['name']}")
        if not (wr["clique_lb"] > target or wr["kpart_refuted"]):
            raise ValueError(f"Phase 2D witness {wr['name']} neither exceeds target nor k-part refuted")
    n_path_pts = 0
    for pr in p2d["path_results"]:
        pts = pr["points"]
        n_path_pts += len(pts)
        for pt in pts:
            if pt["alarm"] or not pt["verified_in_W"]:
                raise ValueError(f"Phase 2D path alarm or invalid state in {pr['name']}")
    if n_path_pts != 48:
        raise ValueError(f"Expected 48 Phase 2D path points, got {n_path_pts}")

    return {
        "phase1_configs": 100,
        "phase1_m5_max_dF": str(max_p1_m5),
        "phase1_m6_max_dF": str(max_p1_m6),
        "phase2_trials": 48,
        "phase2_viable": 21,
        "phase2_cases": 9,
        "phase2_saved_witnesses": tot_wits,
        "phase2d_witnesses": 22,
        "phase2d_paths": 8,
        "phase2d_path_points": n_path_pts,
        "phase2d_alarms": 0,
    }


# ==================== [5/6] 38 NON-VACUOUS BUILT-IN HOSTILE NEGATIVE CONTROLS ====================

def run_negative_controls(cert1, cert2, rays, bases):
    """38 genuinely hostile mutations routed through the real verifier functions."""
    passed = []

    def must_reject(label, fn):
        try:
            fn()
        except (ValueError, ZeroDivisionError, KeyError, TypeError) as exc:
            passed.append((label, type(exc).__name__))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (accepted tampered input!): {label}")

    # A. Strict JSON parsing (6 controls)
    must_reject("json_dup_key", lambda: load_exact_json_str('{"a": 1, "a": 2}'))
    must_reject("json_float_val", lambda: load_exact_json_str('{"a": 1.5}'))
    must_reject("json_sci_notation", lambda: load_exact_json_str('{"a": 1e3}'))
    must_reject("json_nan_const", lambda: load_exact_json_str('{"a": NaN}'))
    must_reject("json_inf_const", lambda: load_exact_json_str('{"a": Infinity}'))
    must_reject("json_bool_as_int", lambda: check_pd_both_qd([True, 1, 1, 0, 0, 0, 0, 0, 0], 3, 1))

    # B. Dual-method PD checks (5 controls)
    must_reject("pd_zero_m1", lambda: check_pd_both_qd([0, 1, 2, 0, 0, 0, 0, 0, 0], 3, 1))
    must_reject("pd_zero_m2", lambda: check_pd_both_qd([1, 1, 1, 1, 0, 0, 0, 0, 0], 3, 1))
    must_reject("pd_neg_det", lambda: check_pd_both_qd([2, 2, 2, 1, 1, 1, 0, 1, 1], 6, 1))
    must_reject("pd_wrong_trace", lambda: check_pd_both_qd([1, 1, 2, 0, 0, 0, 0, 0, 0], 3, 1))
    must_reject("pd_rev_ldl_zero_pivot", lambda: check_pd_both_qd([2, 2, 0, 0, 0, 0, 0, 0, 0], 4, 1))

    # C. Cert 1 E57 library baselines mutations (12 controls)
    def mut_c1(fn):
        c = copy.deepcopy(cert1)
        fn(c)
        verify_library_baselines(c, rays, bases)

    must_reject("c1_cab_nonzero_trace", lambda: mut_c1(lambda c: c["cabello5_W_singleton"]["duals"][0][1].__setitem__(0, c["cabello5_W_singleton"]["duals"][0][1][0] + 1)))
    must_reject("c1_cab_zero_weight", lambda: mut_c1(lambda c: c["cabello5_W_singleton"]["duals"][0].__setitem__(2, 0)))
    must_reject("c1_cab_nonzero_sum", lambda: mut_c1(lambda c: c["cabello5_W_singleton"]["duals"][0].__setitem__(2, c["cabello5_W_singleton"]["duals"][0][2] + 1)))
    must_reject("c1_cab_low_rank", lambda: mut_c1(lambda c: c["cabello5_W_singleton"].__setitem__("duals", c["cabello5_W_singleton"]["duals"][:8])))
    must_reject("c1_cab_bad_psd", lambda: mut_c1(lambda c: c["cabello5_W_singleton"]["duals"][0].__setitem__(1, [-1, -1, 2, 0, 0, 0, 0, 0, 0])))
    must_reject("c1_cab_bad_rset", lambda: mut_c1(lambda c: c["cabello5_W_singleton"]["duals"][0][0].pop()))
    must_reject("c1_m5_drop_rayset", lambda: mut_c1(lambda c: c["e57_m5_record"]["min_rayset_decomps"].pop()))
    must_reject("c1_m5_bad_sum", lambda: mut_c1(lambda c: c["e57_m5_record"]["min_rayset_decomps"][0][2][0].__setitem__(1, c["e57_m5_record"]["min_rayset_decomps"][0][2][0][1] + 1)))
    must_reject("c1_m5_neg_det_blk", lambda: mut_c1(lambda c: c["e57_m5_record"]["min_rayset_decomps"][0][2][0].__setitem__(3, c["e57_m5_record"]["min_rayset_decomps"][0][2][0][3] + 10**9)))
    must_reject("c1_m5_bad_tight_dual", lambda: mut_c1(lambda c: c["e57_m5_record"]["tightness_dual"].__setitem__("val_at_344", 1)))
    must_reject("c1_m6_pos_trHI", lambda: mut_c1(lambda c: c["e57_m6_nonI3_record"]["not_in_W_at_I3"].__setitem__("h9", [-x for x in c["e57_m6_nonI3_record"]["not_in_W_at_I3"]["h9"]])))
    must_reject("c1_m6_bad_HI_psd", lambda: mut_c1(lambda c: c["e57_m6_nonI3_record"]["not_in_W_at_I3"]["h9"].__setitem__(0, c["e57_m6_nonI3_record"]["not_in_W_at_I3"]["h9"][0] - 10**6)))

    # D. Cert 2 Rational Cayley unconstrained records mutations (15 controls)
    def mut_r(rec_idx, fn):
        r = copy.deepcopy(cert2["records"][rec_idx])
        fn(r)
        verify_single_record(r, {})

    must_reject("c2_non_skew_A", lambda: mut_r(0, lambda r: r["cayley_settings"][0]["A_num"][0][0].__setitem__(0, 1)))
    must_reject("c2_zero_Aden", lambda: mut_r(0, lambda r: r["cayley_settings"][0].__setitem__("A_den", 0)))
    must_reject("c2_real_has_imag_A", lambda: mut_r(0, lambda r: r["cayley_settings"][0]["A_num"][0][0].__setitem__(1, 1)))
    must_reject("c2_k4_bad_skew", lambda: mut_r(2, lambda r: r["cayley_settings"][4]["A_num"][0][1].__setitem__(0, r["cayley_settings"][4]["A_num"][0][1][0] + 1)))
    must_reject("c2_drop_word", lambda: mut_r(1, lambda r: r["word_decomps"].pop()))
    must_reject("c2_dup_word", lambda: mut_r(1, lambda r: r["word_decomps"].__setitem__(0, copy.deepcopy(r["word_decomps"][1]))))
    must_reject("c2_bad_G_trace", lambda: mut_r(1, lambda r: r["G9_num"].__setitem__(0, r["G9_num"][0] + 1)))
    must_reject("c2_non_pd_G", lambda: mut_r(1, lambda r: r.__setitem__("G9_num", [r["G_den"], 0, 0, 0, 0, 0, 0, 0, 0])))
    must_reject("c2_bad_word_sum", lambda: mut_r(1, lambda r: r["word_decomps"][0][2][0].__setitem__(1, r["word_decomps"][0][2][0][1] + 1)))
    must_reject("c2_neg_det_blk", lambda: mut_r(1, lambda r: r["word_decomps"][0][2][0].__setitem__(3, r["word_decomps"][0][2][0][3] + 10**60)))
    must_reject("c2_wrong_ray_in_blk", lambda: mut_r(1, lambda r: r["word_decomps"][0][2][0].__setitem__(0, 999)))
    must_reject("c2_bad_noI3_tr", lambda: mut_r(1, lambda r: r["not_in_W_at_I3"].__setitem__("h9", [-x for x in r["not_in_W_at_I3"]["h9"]])))
    must_reject("c2_bad_noI3_psd", lambda: mut_r(1, lambda r: r["not_in_W_at_I3"]["h9"].__setitem__(0, r["not_in_W_at_I3"]["h9"][0] - 10**9)))
    must_reject("c2_extra_real_imag_G", lambda: mut_r(0, lambda r: r["extra_real_G_witness"]["G9_num"].__setitem__(4, 1)))
    must_reject("c2_extra_real_ci_nonzero", lambda: mut_r(0, lambda r: r["extra_real_G_witness"]["word_decomps"][0][2][0].__setitem__(4, 1)))

    if len(passed) != 38:
        raise AssertionError(f"Expected 38 negative controls, got {len(passed)}")
    return len(passed)


# ==================== MAIN ====================

def main(argv):
    allowed = {"--selftest", "--write-summary"}
    for a in argv:
        if a not in allowed:
            sys.stderr.write(f"ERROR: unknown CLI argument {a!r}\n")
            return 2
    do_selftest = "--selftest" in argv
    do_write = "--write-summary" in argv

    t0 = time.monotonic_ns()
    rays, bases = build_canonical_e57()
    print(f"[1/6] Canonical E57 Z[sqrt(-3)] OK: {len(rays)} distinct rays, {len(bases)} complete ONBs.", flush=True)

    c1_path = HERE / "certs" / "cert_library_baselines_exact_r10.json.gz"
    c2_path = HERE / "certs" / "cert_unconstrained_records_exact_r10.json.gz"
    cert1 = load_exact_gz(c1_path)
    cert2 = load_exact_gz(c2_path)

    s1 = verify_library_baselines(cert1, rays, bases)
    print(
        f"[2/6] Cert 1 ({c1_path.name}, {c1_path.stat().st_size} B) EXACT PASS: "
        f"Hesse+B1 W={{I/3}} ({s1['hesse_b1_duals']} duals, rank={s1['hesse_b1_rank']}), "
        f"E57 m=5 ({s1['e57_m5_raysets']}/243, d_F={s1['e57_m5_dF_6dec']}), "
        f"E57 m=6 ({s1['e57_m6_raysets']}/729, d_F={s1['e57_m6_dF_6dec']}, Tr(H_I)={s1['e57_m6_trHI']}).",
        flush=True,
    )

    s2 = verify_unconstrained_records(cert2)
    rec_str = ", ".join(f"{x['name']}(d_F={x['dF_6dec']},w={x['n_words']})" for x in s2)
    print(f"[3/6] Cert 2 ({c2_path.name}, {c2_path.stat().st_size} B) EXACT PASS (5/5): {rec_str}.", flush=True)

    sr_rec = reconcile_receipts()
    print(
        f"[4/6] Receipts reconciled (0-float Fraction): P1={sr_rec['phase1_configs']} cfg, "
        f"P2={sr_rec['phase2_trials']} trials/{sr_rec['phase2_viable']} viab/{sr_rec['phase2_saved_witnesses']} wit, "
        f"P2D={sr_rec['phase2d_witnesses']} wit+{sr_rec['phase2d_paths']} paths ({sr_rec['phase2d_path_points']} pts), "
        f"alarms={sr_rec['phase2d_alarms']}.",
        flush=True,
    )

    n_neg = 0
    if do_selftest:
        n_neg = run_negative_controls(cert1, cert2, rays, bases)
        print(f"[5/6] Built-in hostile negative controls PASS: {n_neg}/{n_neg} rejected.", flush=True)
    else:
        print("[5/6] Negative controls skipped (pass --selftest to run 38/38).", flush=True)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    summary = {
        "kind": "round10_nonmax_dev56_verified_summary",
        "verifier": "verify_nonmax_dev56_r10.py",
        "cert1_sha256": sha256_file(c1_path),
        "cert1_bytes": c1_path.stat().st_size,
        "cert2_sha256": sha256_file(c2_path),
        "cert2_bytes": c2_path.stat().st_size,
        "library_baselines": s1,
        "unconstrained_records": s2,
        "receipts": sr_rec,
        "negative_controls_passed": n_neg,
        "elapsed_ms": elapsed_ms,
    }
    if do_write:
        out_p = HERE / "results" / "nonmax_dev56_summary_r10.json"
        out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"[6/6] Wrote zero-drift summary: {out_p.name} ({out_p.stat().st_size} B) in {elapsed_ms} ms.", flush=True)
    else:
        print(f"[6/6] Verification COMPLETE in {elapsed_ms} ms.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
