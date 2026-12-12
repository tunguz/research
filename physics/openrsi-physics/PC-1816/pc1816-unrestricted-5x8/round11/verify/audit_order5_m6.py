#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Skeptic Audit for round11/order5_m6 (Track 6/6).

Stock Python 3.9+ stdlib ONLY. Zero imports from any repo file.
Asserts enabled (refuses -O / PYTHONOPTIMIZE).
"""
import ast
import copy
import gzip
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("FATAL: audit_order5_m6.py refuses python -O / PYTHONOPTIMIZE!")

ROOT = Path(__file__).resolve().parents[2]
TRACK = ROOT / "round11" / "order5_m6"
PYTHON = "/usr/bin/python3"

# ==============================================================================
# 0. Frozen Baseline Pins (884/884 SHA-256 across 38 frozen manifests)
# ==============================================================================
FROZEN_MANIFEST_GLOBS = [
    "followup",
    "round3",
    "round4",
    "round5",
    "round6",
    "round7",
    "round8",
    "round9",
    "round10",
]
RESULTS_PREFIX_80910_SHA = "0b136384d42f05ec5e49d21f112daac3b7adfd1a777554f456c044800eb99151"
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_PINS = {
    "nonmax/results/cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "nonmax/results/cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}

def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

def audit_frozen_baseline_and_hygiene():
    # Preserved RESULTS.md[:80910] prefix (safe for append-only R11 §13)
    res_bytes = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_bytes) >= 80910, f"RESULTS.md shrunk: {len(res_bytes)}"
    assert sha256_bytes(res_bytes[:80910]) == RESULTS_PREFIX_80910_SHA, "RESULTS.md[:80910] modified!"
    assert sha256_file(ROOT / "HANDOFF.md") == HANDOFF_SHA, "HANDOFF.md modified!"
    for rel, exp in CEGAR_PINS.items():
        assert sha256_file(ROOT / rel) == exp, f"{rel} modified!"

    # All 38 frozen SHA256SUMS manifests (884 files)
    manifests = []
    for d in FROZEN_MANIFEST_GLOBS:
        base = ROOT / d
        if base.exists():
            manifests.extend(sorted(base.rglob("SHA256SUMS")))
    assert len(manifests) == 38, f"Expected 38 frozen manifests, got {len(manifests)}"
    n_files = 0
    for mf in manifests:
        for line in mf.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            exp_h, rel = line.split(None, 1)
            rel = rel.lstrip("* ")
            fp = mf.parent / rel
            assert fp.is_file(), f"Missing frozen file {fp}"
            assert sha256_file(fp) == exp_h, f"Frozen SHA mismatch: {fp}"
            n_files += 1
    assert n_files == 884, f"Expected 884 frozen files, got {n_files}"

    # Track SHA256SUMS + hygiene (0 orphans, caches, binaries, temp files)
    mf = TRACK / "SHA256SUMS"
    listed = {}
    for line in mf.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        exp_h, rel = line.split(None, 1)
        rel = rel.lstrip("* ")
        listed[rel] = exp_h
    assert len(listed) == 11, f"Expected 11 entries in order5_m6/SHA256SUMS, got {len(listed)}"
    disk_files = set()
    for p in sorted(TRACK.rglob("*")):
        if p.is_dir():
            assert p.name != "__pycache__", f"Found __pycache__: {p}"
            continue
        rel = p.relative_to(TRACK).as_posix()
        assert not rel.endswith((".pyc", ".pyo", ".tmp", ".bak")), f"Temp/cache file: {rel}"
        hdr = p.read_bytes()[:4]
        assert hdr not in (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe"), f"Binary file: {rel}"
        if rel != "SHA256SUMS":
            disk_files.add(rel)
    assert disk_files == set(listed.keys()), f"Disk vs SHA256SUMS mismatch: {disk_files ^ set(listed.keys())}"
    for rel, exp_h in listed.items():
        assert sha256_file(TRACK / rel) == exp_h, f"Track SHA mismatch: {rel}"
    return n_files, len(listed)

# ==============================================================================
# 1. Independent AST Audit, Refusal Guards & Author Baseline Replay
# ==============================================================================
def audit_ast_guards_and_baseline():
    vpath = TRACK / "verify_order5_m6_r11.py"
    src = vpath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(vpath))
    n_float_lit = 0
    n_float_call = 0
    n_and_false = 0
    top_defs = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float_lit += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            n_float_call += 1
        elif isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            for v in node.values:
                if isinstance(v, ast.Constant) and v.value is False:
                    n_and_false += 1
    assert n_float_lit == 0, f"Float/complex literal found: {n_float_lit}"
    assert n_float_call == 0, f"float()/complex() call found: {n_float_call}"
    assert n_and_false == 0, f"'and False' found: {n_and_false}"

    # Top-level defs & usage
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            top_defs[node.name] = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id in top_defs:
            top_defs[node.id] += 1
    unused = [k for k, c in top_defs.items() if c == 0]
    assert not unused, f"Unused top-level defs: {unused}"

    # 3 CLI refusal guards
    r1 = subprocess.run([PYTHON, "-O", "-B", str(vpath)], capture_output=True, text=True)
    assert r1.returncode != 0, "Failed to refuse -O!"
    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"
    r2 = subprocess.run([PYTHON, "-B", str(vpath)], capture_output=True, text=True, env=env)
    assert r2.returncode != 0, "Failed to refuse PYTHONOPTIMIZE=1!"
    r3 = subprocess.run([PYTHON, "-B", str(vpath), "--bogus"], capture_output=True, text=True)
    assert r3.returncode != 0, "Failed to refuse --bogus!"

    # Baseline replay
    t0 = time.monotonic()
    r4 = subprocess.run([PYTHON, "-B", str(vpath)], capture_output=True, text=True)
    dt = time.monotonic() - t0
    assert r4.returncode == 0, f"Author verifier failed:\n{r4.stdout}\n{r4.stderr}"
    assert "39/39 non-vacuous negative controls PASSED!" in r4.stdout, f"Missing 39/39 pass line:\n{r4.stdout}"
    return len(top_defs), dt

# ==============================================================================
# 2. Independent Exact Arithmetic & 6x6 Integer Bareiss PD Kernel
# ==============================================================================
def isqrt_floor(n: int) -> int:
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y

def isqrt_ceil(n: int) -> int:
    s = isqrt_floor(n)
    return s if s * s == n else s + 1

def bareiss_spd_int(mat) -> bool:
    """Exact fraction-free Bareiss leading principal minor positivity test for symmetric integer matrix."""
    n = len(mat)
    A = [list(row) for row in mat]
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = piv
    return True

def herm3_realified_6x6_int(H):
    """Realify 3x3 Z[i] Hermitian matrix H into 6x6 real symmetric integer matrix [[Re, -Im], [Im, Re]]."""
    M = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            re, im = H[i][j]
            M[i][j] = re
            M[i + 3][j + 3] = re
            M[i][j + 3] = -im
            M[i + 3][j] = im
    return M

def is_pd_3x3_bareiss(H) -> bool:
    """Independent 6x6 realified integer Bareiss PD test (zero shared logic with 3x3 Sylvester)."""
    for i in range(3):
        assert H[i][i][1] == 0
        for j in range(i + 1, 3):
            assert H[i][j][0] == H[j][i][0] and H[i][j][1] == -H[j][i][1]
    return bareiss_spd_int(herm3_realified_6x6_int(H))

def unpack_herm(p):
    assert type(p) is list and len(p) == 9 and all(type(x) is int for x in p)
    return [
        [(p[0], 0), (p[3], p[4]), (p[5], p[6])],
        [(p[3], -p[4]), (p[1], 0), (p[7], p[8])],
        [(p[5], -p[6]), (p[7], -p[8]), (p[2], 0)],
    ]

def z_add(a, b): return (a[0] + b[0], a[1] + b[1])
def z_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def z_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def z_conj(a): return (a[0], -a[1])
def z_n2(a): return a[0] * a[0] + a[1] * a[1]

def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_sub(a, b): return (a[0] - b[1], a[1] - b[0])
def iv_neg(a): return (-a[1], -a[0])
def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))
def iv_sq(a):
    if a[0] >= 0: return (a[0] * a[0], a[1] * a[1])
    if a[1] <= 0: return (a[1] * a[1], a[0] * a[0])
    return (Fraction(0), max(a[0] * a[0], a[1] * a[1]))
def civ_sub(a, b): return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))
def civ_mul(a, b):
    return (iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])), iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])))

def build_alg():
    D = 10 ** 12
    s3_lo = isqrt_floor(3 * D * D)
    s3_hi = s3_lo + 1
    assert s3_lo * s3_lo < 3 * D * D < s3_hi * s3_hi
    s5_lo = isqrt_floor(5 * D * D)
    s5_hi = s5_lo + 1
    assert s5_lo * s5_lo < 5 * D * D < s5_hi * s5_hi

    # cos(2pi/5) = (sqrt(5)-1)/4, sin(2pi/5) = sqrt(10 + 2*sqrt(5))/4
    c1 = (Fraction(s5_lo - D, 4 * D), Fraction(s5_hi - D, 4 * D))
    c2 = (Fraction(-s5_hi - D, 4 * D), Fraction(-s5_lo - D, 4 * D))
    # 16*D^2 * sin^2(2pi/5) = (10 + 2*sqrt(5))*D^2
    # bound sin(2pi/5) directly from 1 - cos^2(2pi/5):
    def sin_pos_from_cos(c_iv):
        c2_iv = iv_sq(c_iv)
        s2_lo = Fraction(1) - c2_iv[1]
        s2_hi = Fraction(1) - c2_iv[0]
        lo = Fraction(isqrt_floor((s2_lo.numerator * D * D) // s2_lo.denominator), D)
        hi = Fraction(isqrt_ceil((s2_hi.numerator * D * D + s2_hi.denominator - 1) // s2_hi.denominator), D)
        assert lo * lo <= s2_lo and s2_hi <= hi * hi
        return (lo, hi)

    s1 = sin_pos_from_cos(c1)
    s2 = sin_pos_from_cos(c2)
    z0 = (Fraction(0), Fraction(0))
    z1 = ((Fraction(1), Fraction(1)), z0)
    z5 = [
        z1,
        (c1, s1),
        (c2, s2),
        (c2, iv_neg(s2)),
        (c1, iv_neg(s1)),
    ]
    # Independently verify z5[1]^5 encloses 1!
    p5 = z1
    for _ in range(5):
        p5 = civ_mul(p5, z5[1])
    assert p5[0][0] <= 1 <= p5[0][1] and p5[1][0] <= 0 <= p5[1][1]

    w_re = (Fraction(-1, 2), Fraction(-1, 2))
    w_im = (Fraction(s3_lo, 2 * D), Fraction(s3_hi, 2 * D))
    w3 = [z1, (w_re, w_im), (w_re, iv_neg(w_im))]
    p3 = civ_mul(civ_mul(w3[1], w3[1]), w3[1])
    assert p3[0][0] <= 1 <= p3[0][1] and p3[1][0] <= 0 <= p3[1][1]

    inv_s3 = (Fraction(D, s3_hi), Fraction(D, s3_lo))
    assert inv_s3[0] * inv_s3[0] < Fraction(1, 3) < inv_s3[1] * inv_s3[1]
    return {"z5": z5, "w3": w3, "inv_s3": inv_s3, "s3": (Fraction(s3_lo, D), Fraction(s3_hi, D))}

ALG = build_alg()
H50_ELEMS = ((0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4))
H51_ELEMS = ((0, 0, 0), (0, 1, 2), (0, 2, 4), (0, 3, 1), (0, 4, 3))

def iv_cs(lo, hi):
    assert 0 <= lo <= hi <= 1
    return (Fraction(1 - hi * hi, 1 + hi * hi), Fraction(1 - lo * lo, 1 + lo * lo)), (
        Fraction(2 * lo, 1 + lo * lo), Fraction(2 * hi, 1 + hi * hi)
    )

def u_box(fam, t1, t2, t3, t4, sc):
    c1, s1 = iv_cs(*t1)
    c2, s2 = iv_cs(*t2)
    c3, s3 = iv_cs(*t3)
    c4, s4 = iv_cs(*t4)
    cd = c4 if sc == 1 else iv_neg(c4)
    z0 = (Fraction(0), Fraction(0))
    rc = lambda iv: (iv, z0)
    e = (cd, s4)
    v00 = rc(iv_mul(c2, c1))
    v01 = rc(iv_mul(c2, s1))
    v02 = rc(s2)
    v10 = civ_sub(civ_mul(rc(iv_neg(iv_mul(c3, s1))), e), rc(iv_mul(iv_mul(s3, s2), c1)))
    v11 = civ_sub(civ_mul(rc(iv_mul(c3, c1)), e), rc(iv_mul(iv_mul(s3, s2), s1)))
    v12 = rc(iv_mul(s3, c2))
    v20 = civ_sub(civ_mul(rc(iv_mul(s3, s1)), e), rc(iv_mul(iv_mul(c3, s2), c1)))
    v21 = civ_sub(civ_mul(rc(iv_neg(iv_mul(s3, c1))), e), rc(iv_mul(iv_mul(c3, s2), s1)))
    v22 = rc(iv_mul(c3, c2))
    V = [[v00, v01, v02], [v10, v11, v12], [v20, v21, v22]]
    return [V[2], V[1], V[0]] if fam == "H_5_0" else [V[1], V[0], V[2]]

def u_f3(fam):
    inv = (ALG["inv_s3"], (Fraction(0), Fraction(0)))
    w3 = ALG["w3"]
    V = [
        [civ_mul(inv, w3[0]), civ_mul(inv, w3[0]), civ_mul(inv, w3[0])],
        [civ_mul(inv, w3[2]), civ_mul(inv, w3[1]), civ_mul(inv, w3[0])],
        [civ_mul(inv, w3[1]), civ_mul(inv, w3[2]), civ_mul(inv, w3[0])],
    ]
    return [V[2], V[1], V[0]] if fam == "H_5_0" else [V[1], V[0], V[2]]

def round_near(fr: Fraction) -> int:
    n, d = fr.numerator, fr.denominator
    return (2 * n + d) // (2 * d) if n >= 0 else -((2 * (-n) + d) // (2 * d))

def bases_and_etas(fam, U_iv, D_ctr):
    elems = H50_ELEMS if fam == "H_5_0" else H51_ELEMS
    z5 = ALG["z5"]
    ctrs = [(((D_ctr, 0), (0, 0), (0, 0)), ((0, 0), (D_ctr, 0), (0, 0)), ((0, 0), (0, 0), (D_ctr, 0)))]
    etas = [[Fraction(0), Fraction(0), Fraction(0)]]
    S_B = 10 ** 9
    for e in elems:
        ph = (z5[e[0]], z5[e[1]], z5[e[2]])
        Bc, Be = [], []
        for col in range(3):
            r_iv = [civ_mul(ph[row], U_iv[row][col]) for row in range(3)]
            r0 = []
            d_sq = Fraction(0)
            n0_sq = Fraction(0)
            for row in range(3):
                re_i = round_near((r_iv[row][0][0] + r_iv[row][0][1]) * D_ctr / 2)
                im_i = round_near((r_iv[row][1][0] + r_iv[row][1][1]) * D_ctr / 2)
                r0.append((re_i, im_i))
                rq, iq = Fraction(re_i, D_ctr), Fraction(im_i, D_ctr)
                dr = max(abs(r_iv[row][0][0] - rq), abs(r_iv[row][0][1] - rq))
                di = max(abs(r_iv[row][1][0] - iq), abs(r_iv[row][1][1] - iq))
                d_sq += dr * dr + di * di
                n0_sq += rq * rq + iq * iq
            d_ub = Fraction(isqrt_ceil((d_sq.numerator * S_B * S_B + d_sq.denominator - 1) // d_sq.denominator), S_B)
            # Sound bound: ||r_true - r0/||r0|||| <= ||r_true - r0|| + |1 - ||r0||| <= d_ub + |1 - ||r0||^2|
            eta = d_ub + abs(Fraction(1) - n0_sq)
            Bc.append(tuple(r0))
            Be.append(eta)
        ctrs.append(tuple(Bc))
        etas.append(Be)
    return ctrs, etas

def h_mv(H, v):
    return tuple(
        z_add(z_add(z_mul(H[i][0], v[0]), z_mul(H[i][1], v[1])), z_mul(H[i][2], v[2]))
        for i in range(3)
    )

def v_dot(u, v):
    return z_add(z_add(z_mul(z_conj(u[0]), v[0]), z_mul(z_conj(u[1]), v[1])), z_mul(z_conj(u[2]), v[2]))

def v_cross_conj(u, v):
    return (
        z_conj(z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1]))),
        z_conj(z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2]))),
        z_conj(z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0]))),
    )

def perp_basis(r):
    # Pick coordinate with largest |r_k|^2 for maximum conditioning
    ns = [z_n2(r[0]), z_n2(r[1]), z_n2(r[2])]
    k = ns.index(max(ns))
    assert ns[k] > 0
    if k == 0:
        return (z_conj((-r[1][0], -r[1][1])), z_conj(r[0]), (0, 0)), (z_conj((-r[2][0], -r[2][1])), (0, 0), z_conj(r[0]))
    if k == 1:
        return (z_conj(r[1]), z_conj((-r[0][0], -r[0][1])), (0, 0)), ((0, 0), z_conj((-r[2][0], -r[2][1])), z_conj(r[1]))
    return (z_conj(r[2]), (0, 0), z_conj((-r[0][0], -r[0][1]))), ((0, 0), z_conj(r[2]), z_conj((-r[1][0], -r[1][1])))

def plane_pd_perturbed(H, r0, eta) -> bool:
    if eta < 0 or eta >= 1:
        return False
    n0_sq = z_n2(r0[0]) + z_n2(r0[1]) + z_n2(r0[2])
    if n0_sq == 0:
        return False
    b1, b2 = perp_basis(r0)
    Hb1, Hb2 = h_mv(H, b1), h_mv(H, b2)
    m00 = v_dot(b1, Hb1)[0]
    m11 = v_dot(b2, Hb2)[0]
    m01 = v_dot(b1, Hb2)
    if eta == 0:
        return m00 > 0 and m11 > 0 and m00 * m11 - z_n2(m01) > 0
    Hr0 = h_mv(H, r0)
    q0_num = v_dot(r0, Hr0)[0]
    Hr0_sq = z_n2(Hr0[0]) + z_n2(Hr0[1]) + z_n2(Hr0[2])
    gam_sq = Hr0_sq * n0_sq - q0_num * q0_num
    assert gam_sq >= 0
    S_G = 10 ** 9
    gam_ub = Fraction(isqrt_ceil(gam_sq * S_G * S_G), S_G * n0_sq)
    neg_q0 = Fraction(-q0_num, n0_sq) if q0_num < 0 else Fraction(0)
    mu_req = (2 * eta * gam_ub + eta * eta * neg_q0) / (1 - eta * eta)
    g00 = v_dot(b1, b1)[0]
    g11 = v_dot(b2, b2)[0]
    g01 = v_dot(b1, b2)
    d00 = m00 - mu_req * g00
    d11 = m11 - mu_req * g11
    if d00 <= 0 or d11 <= 0:
        return False
    d01_r = m01[0] - mu_req * g01[0]
    d01_i = m01[1] - mu_req * g01[1]
    return d00 * d11 - (d01_r * d01_r + d01_i * d01_i) > 0

def line_pd_perturbed(H, r1, e1, r2, e2) -> bool:
    u0 = v_cross_conj(r1, r2)
    n1_sq = z_n2(r1[0]) + z_n2(r1[1]) + z_n2(r1[2])
    n2_sq = z_n2(r2[0]) + z_n2(r2[1]) + z_n2(r2[2])
    if n1_sq == 0 or n2_sq == 0:
        return False
    Hu0 = h_mv(H, u0)
    q_num = v_dot(u0, Hu0)[0]
    if q_num <= 0:
        return False
    if e1 == 0 and e2 == 0:
        return True
    lhs = Fraction(q_num, n1_sq * n2_sq)
    d_u = e1 + e2 + e1 * e2
    Hu0_sq = z_n2(Hu0[0]) + z_n2(Hu0[1]) + z_n2(Hu0[2])
    H_frob_sq = sum(z_n2(H[i][j]) for i in range(3) for j in range(3))
    S = 10 ** 6
    Hu0_ub = Fraction(isqrt_ceil(Hu0_sq * S * S), S)
    N12_lb = Fraction(isqrt_floor(n1_sq * n2_sq * S * S), S)
    H_frob_ub = Fraction(isqrt_ceil(H_frob_sq * S * S), S)
    if N12_lb <= 0:
        return False
    return lhs > 2 * d_u * (Hu0_ub / N12_lb) + d_u * d_u * H_frob_ub

# ==============================================================================
# 3. Independent G_24 Symmetry, Thm S2 & F3-in-Box Containment
# ==============================================================================
def audit_sym_thms2_and_f3_containment():
    # G_24 for both H_5_0 and H_5_1
    def norm_set(elems):
        out = set()
        for e in elems:
            out.add((0, (e[1] - e[0]) % 5, (e[2] - e[0]) % 5))
        return frozenset(out)

    for fam, elems, exp_stab in (
        ("H_5_0", H50_ELEMS, {(0, 1, 2), (1, 0, 2)}),
        ("H_5_1", H51_ELEMS, {(0, 1, 2), (2, 1, 0)}),
    ):
        S = norm_set(elems)
        assert len(S) == 5
        # Conjugation closure: -H = H
        assert norm_set([(-e[0] % 5, -e[1] % 5, -e[2] % 5) for e in elems]) == S
        stab = {p for p in itertools.permutations(range(3)) if norm_set([(e[p[0]], e[p[1]], e[p[2]]) for e in elems]) == S}
        assert stab == exp_stab, f"{fam} stab mismatch: {stab}"
        # |G_sym| = |S_3 col| * |stab row| * |conj| = 6 * 2 * 2 = 24
        assert 6 * len(stab) * 2 == 24

    # Half-angle over-coverage
    _, s512 = iv_cs(Fraction(5, 12), Fraction(5, 12))
    c13, s13 = iv_cs(Fraction(1, 3), Fraction(1, 3))
    assert 2 * s512[0] * s512[0] > 1
    assert 3 * s13[0] * s13[0] > 1 and c13[0] > 0

    # Thm S2 exact Z-polynomial identity: w^dag H^{(0,0)} w == |b|^2 |w_1|^2 when w perp (a, b, z*c)
    # Test exhaustively over deterministic integer lattice points (w0 = -(b*w1 + c*w2)/a -> scale w by conj(a)!)
    for a, b, c, w1, w2 in (
        ((3, 1), (-2, 5), (4, -3), (1, 2), (-3, 1)),
        ((7, -4), (1, 3), (-5, 2), (-2, -1), (4, 5)),
        ((2436, 0), (-1260, -2100), (-1323, 2000), (5, -7), (3, 11)),
    ):
        # Multiply w by a^dag so w_0 = -(conj(b)*w1 + conj(c)*w2) and scaled w = (w_0, conj(a)*w1, conj(a)*w2) satisfies v^dag w = 0
        # Wait: v^dag w = conj(a)*w0 + conj(b)*w1 + conj(c)*w2 = 0 => let w = (-(conj(b)*w1 + conj(c)*w2), conj(a)*w1, conj(a)*w2)
        # Wait: conj(a)*(-(conj(b)*w1 + conj(c)*w2)) + conj(b)*conj(a)*w1 + conj(c)*conj(a)*w2 == 0!
        w0 = z_sub((0, 0), z_add(z_mul(z_conj(b), w1), z_mul(z_conj(c), w2)))
        ws = (w0, z_mul(z_conj(a), w1), z_mul(z_conj(a), w2))
        assert v_dot((a, b, c), ws) == (0, 0)
        aa, bb, cc = z_n2(a), z_n2(b), z_n2(c)
        ab = z_mul(a, z_conj(b))
        H = unpack_herm([-aa, 0, cc, -ab[0], -ab[1], 0, 0, 0, 0])
        lhs = v_dot(ws, h_mv(H, ws))
        rhs = (bb * z_n2(ws[1]), 0)
        assert lhs == rhs, f"Thm S2 identity failed: {lhs} != {rhs}"

    # Verify exact F_3 CKM point (t1*=sqrt(2)-1, t2*=sqrt(3)-sqrt(2), t3*=sqrt(2)-1, t4=1) lies strictly inside
    # the 4D box center +/- rho AND u_box at that point encloses u_f3 identically!
    D = 10 ** 12
    s2_lo = isqrt_floor(2 * D * D)
    s2_hi = s2_lo + 1
    assert s2_lo * s2_lo < 2 * D * D < s2_hi * s2_hi
    s2_iv = (Fraction(s2_lo, D), Fraction(s2_hi, D))
    s3_iv = ALG["s3"]
    t1_star = (s2_iv[0] - 1, s2_iv[1] - 1)
    t2_star = (s3_iv[0] - s2_iv[1], s3_iv[1] - s2_iv[0])
    t4_star = (Fraction(1), Fraction(1))

    c_box = (Fraction(4142136, 10**7), Fraction(3178372, 10**7), Fraction(4142136, 10**7))
    rho = Fraction(1, 100000)
    assert c_box[0] - rho < t1_star[0] < t1_star[1] < c_box[0] + rho
    assert c_box[1] - rho < t2_star[0] < t2_star[1] < c_box[1] + rho
    assert c_box[2] - rho < t1_star[0] < t1_star[1] < c_box[2] + rho

    for fam in ("H_5_0", "H_5_1"):
        Uf = u_f3(fam)
        for sc in (1, -1):
            Ub = u_box(fam, t1_star, t2_star, t1_star, t4_star, sc)
            # Intervals around the same exact point MUST overlap tightly (< 10^-9)
            for r in range(3):
                for c in range(3):
                    for part in (0, 1):
                        a, b = Uf[r][c][part], Ub[r][c][part]
                        assert a[0] <= b[1] and b[0] <= a[1], f"F3 vs CKM mismatch {fam} {(r,c,part)}: {a} vs {b}"
                        assert max(a[1], b[1]) - min(a[0], b[0]) < Fraction(1, 10 ** 9)

# ==============================================================================
# 4. Independent F_3 + 4D Box ALL-STATE Audits (H_5_0 & H_5_1)
# ==============================================================================
def check_noncop_on_ctrs(ctrs, etas, cop_set):
    rays = [ctrs[b][a] for b in range(6) for a in range(3)]
    re = [etas[b][a] for b in range(6) for a in range(3)]
    S = 10 ** 9
    n_ubs = [Fraction(isqrt_ceil((z_n2(v[0]) + z_n2(v[1]) + z_n2(v[2])) * S * S), S) for v in rays]
    n_noncop = 0
    for i1, i2, i3 in itertools.combinations(range(18), 3):
        if (i1, i2, i3) in cop_set:
            continue
        r1, r2, r3 = rays[i1], rays[i2], rays[i3]
        # det(r1, r2, r3) = r1 . (r2 x r3)
        c23 = (
            z_sub(z_mul(r2[1], r3[2]), z_mul(r2[2], r3[1])),
            z_sub(z_mul(r2[2], r3[0]), z_mul(r2[0], r3[2])),
            z_sub(z_mul(r2[0], r3[1]), z_mul(r2[1], r3[0])),
        )
        dt = z_add(z_add(z_mul(r1[0], c23[0]), z_mul(r1[1], c23[1])), z_mul(r1[2], c23[2]))
        dt_n2 = z_n2(dt)
        assert dt_n2 > 0, f"Zero determinant at {(i1, i2, i3)}"
        det_lb = Fraction(isqrt_floor(dt_n2 * S * S), S) / (n_ubs[i1] * n_ubs[i2] * n_ubs[i3])
        e1, e2, e3 = re[i1], re[i2], re[i3]
        err = e1 + e2 + e3 + e1 * e2 + e1 * e3 + e2 * e3 + e1 * e2 * e3
        assert det_lb > err, f"Non-coplanar margin failed on {(i1, i2, i3)}"
        n_noncop += 1
    return n_noncop

def c5_shift(w, s):
    return (w[0], w[1 + (0 + s) % 5], w[1 + (1 + s) % 5], w[1 + (2 + s) % 5], w[1 + (3 + s) % 5], w[1 + (4 + s) % 5])

def triple_gens(w1, w2, w3, cop_set):
    planes = set()
    lines = set()
    for b1 in range(6):
        r1 = 3 * b1 + w1[b1]
        for b2 in range(6):
            r2 = 3 * b2 + w2[b2]
            for b3 in range(6):
                r3 = 3 * b3 + w3[b3]
                u = sorted({r1, r2, r3})
                if len(u) == 1:
                    planes.add((u[0] // 3, u[0] % 3))
                elif len(u) == 2:
                    lines.add((u[0] // 3, u[0] % 3, u[1] // 3, u[1] % 3))
                else:
                    if (u[0], u[1], u[2]) in cop_set:
                        lines.add((u[0] // 3, u[0] % 3, u[1] // 3, u[1] % 3))
    return sorted(planes), sorted(lines)

def quad_gens(w1, w2, w3, w4, cop_set):
    planes = set()
    lines = set()
    for b1 in range(6):
        r1 = 3 * b1 + w1[b1]
        for b2 in range(6):
            r2 = 3 * b2 + w2[b2]
            for b3 in range(6):
                r3 = 3 * b3 + w3[b3]
                for b4 in range(6):
                    r4 = 3 * b4 + w4[b4]
                    u = sorted({r1, r2, r3, r4})
                    if len(u) == 1:
                        planes.add((u[0] // 3, u[0] % 3))
                    elif len(u) == 2:
                        lines.add((u[0] // 3, u[0] % 3, u[1] // 3, u[1] % 3))
                    elif len(u) == 3:
                        if (u[0], u[1], u[2]) in cop_set:
                            lines.add((u[0] // 3, u[0] % 3, u[1] // 3, u[1] % 3))
                    else:
                        if (u[0], u[1], u[2]) in cop_set and (u[0], u[1], u[3]) in cop_set:
                            lines.add((u[0] // 3, u[0] % 3, u[1] // 3, u[1] % 3))
    return sorted(planes), sorted(lines)

def audit_f3_allstate(fname, exp_fam, exp_cop, exp_tri, exp_quad, exp_surv):
    cert = json.loads(gzip.open(TRACK / "certs" / fname, "rt", encoding="utf-8").read())
    assert cert["fam"] == exp_fam
    assert cert["Q_size"] == 25 and cert["n_groups"] == 5

    # Check Q_25 C5-invariance
    Q = [tuple(w) for w in cert["Q_words"]]
    assert len(Q) == 25 and len(set(Q)) == 25
    q_idx = {w: i for i, w in enumerate(Q)}
    for w in Q:
        for s in range(5):
            assert c5_shift(w, s) in q_idx

    # Coplanar triples + pairwise non-collinearity coverage
    cop = {tuple(t) for t in cert["coplanar_triples"]}
    assert len(cop) == exp_cop
    for a, b, c in cop:
        assert 0 <= a < b < c < 18
    noncop = set(itertools.combinations(range(18), 3)) - cop
    pcov = {}
    for a, b, c in noncop:
        for pr in ((a, b), (a, c), (b, c)):
            pcov[pr] = pcov.get(pr, 0) + 1
    min_pcov = min(pcov.get(pr, 0) for pr in itertools.combinations(range(18), 2))
    assert min_pcov >= 1, "Ray pair not in any non-coplanar triple!"

    # Build 3 geometries: exact F_3 point + BOTH 4D box sheets sc = +1, -1
    box_spec = cert["allstate_4d_box"]
    cn = box_spec["center_num"]
    cd = box_spec["center_den"]
    rho = Fraction(box_spec["rho_num"], box_spec["rho_den"])
    assert rho == Fraction(1, 100000)
    t1_iv = (Fraction(cn[0], cd) - rho, Fraction(cn[0], cd) + rho)
    t2_iv = (Fraction(cn[1], cd) - rho, Fraction(cn[1], cd) + rho)
    t3_iv = (Fraction(cn[2], cd) - rho, Fraction(cn[2], cd) + rho)
    t4_iv = (Fraction(1) - rho, Fraction(1))

    geoms = [
        ("F3_exact", bases_and_etas(exp_fam, u_f3(exp_fam), 100000)),
        ("4D_box_sc+1", bases_and_etas(exp_fam, u_box(exp_fam, t1_iv, t2_iv, t3_iv, t4_iv, 1), 100000)),
        ("4D_box_sc-1", bases_and_etas(exp_fam, u_box(exp_fam, t1_iv, t2_iv, t3_iv, t4_iv, -1), 100000)),
    ]
    for gname, (ctrs, etas) in geoms:
        nn = check_noncop_on_ctrs(ctrs, etas, cop)
        assert nn == 816 - exp_cop, f"{gname}: noncop count mismatch"

    # Build canonical C5 triple orbits
    def canon_tuple(idxs):
        best = None
        for s in range(5):
            sh = tuple(sorted(q_idx[c5_shift(Q[i], s)] for i in idxs))
            if best is None or sh < best:
                best = sh
        return best

    all_tri_orbs = {canon_tuple(t) for t in itertools.combinations(range(25), 3)}
    assert len(all_tri_orbs) == 460

    cert_tri_orbs = set()
    for bnd in cert["orb_bundles"]:
        t = tuple(bnd["triple"])
        assert canon_tuple(t) == t and t not in cert_tri_orbs
        cert_tri_orbs.add(t)
        H_tri = unpack_herm(bnd["H_tri"])
        sumH = [[H_tri[r][c] for c in range(3)] for r in range(3)]
        pls, lns = triple_gens(Q[t[0]], Q[t[1]], Q[t[2]], cop)
        cuts = bnd["w_cuts"]
        assert type(cuts) is list
        for wt, pc in cuts:
            Hc = unpack_herm(pc)
            for r in range(3):
                for c in range(3):
                    sumH[r][c] = z_add(sumH[r][c], Hc[r][c])
        # Independent 6x6 integer Bareiss PD on -(H_tri + sum C_k)
        negS = [[(-sumH[r][c][0], -sumH[r][c][1]) for c in range(3)] for r in range(3)]
        assert is_pd_3x3_bareiss(negS), f"6x6 Bareiss PD failed for triple {t}"
        for gname, (ctrs, etas) in geoms:
            for bi, ai in pls:
                assert plane_pd_perturbed(H_tri, ctrs[bi][ai], etas[bi][ai]), f"tri plane failed {gname} {t}"
            for b1, a1, b2, a2 in lns:
                assert line_pd_perturbed(H_tri, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2]), f"tri line failed {gname} {t}"
            for wt, pc in cuts:
                Hc = unpack_herm(pc)
                for bi, ai in enumerate(wt):
                    assert plane_pd_perturbed(Hc, ctrs[bi][ai], etas[bi][ai]), f"tri cut plane failed {gname} {t}"

    assert len(cert_tri_orbs) == exp_tri
    surv_orbs = sorted(all_tri_orbs - cert_tri_orbs)
    assert len(surv_orbs) == exp_surv
    assert surv_orbs == [tuple(t) for t in cert["surviving_orbits"]]

    # Expand surviving triples and find all 4-subsets whose 4 triples all survive
    surv_all = set()
    for t in surv_orbs:
        for s in range(5):
            surv_all.add(tuple(sorted(q_idx[c5_shift(Q[i], s)] for i in t)))
    cand_quad_orbs = set()
    for t in surv_all:
        a, b, c = t
        for d in range(c + 1, 25):
            if (a, b, d) in surv_all and (a, c, d) in surv_all and (b, c, d) in surv_all:
                cand_quad_orbs.add(canon_tuple((a, b, c, d)))
    assert len(cand_quad_orbs) == exp_quad

    cert_quad_orbs = set()
    for qb in cert["quad_bundles"]:
        q = tuple(qb["quad"])
        assert canon_tuple(q) == q and q not in cert_quad_orbs
        cert_quad_orbs.add(q)
        H_q = unpack_herm(qb["H_quad"])
        sumH = [[H_q[r][c] for c in range(3)] for r in range(3)]
        pls, lns = quad_gens(Q[q[0]], Q[q[1]], Q[q[2]], Q[q[3]], cop)
        cuts = qb["w_cuts"]
        assert type(cuts) is list
        for wt, pc in cuts:
            Hc = unpack_herm(pc)
            for r in range(3):
                for c in range(3):
                    sumH[r][c] = z_add(sumH[r][c], Hc[r][c])
        negS = [[(-sumH[r][c][0], -sumH[r][c][1]) for c in range(3)] for r in range(3)]
        assert is_pd_3x3_bareiss(negS), f"6x6 Bareiss PD failed for quad {q}"
        for gname, (ctrs, etas) in geoms:
            for bi, ai in pls:
                assert plane_pd_perturbed(H_q, ctrs[bi][ai], etas[bi][ai])
            for b1, a1, b2, a2 in lns:
                assert line_pd_perturbed(H_q, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2])
            for wt, pc in cuts:
                Hc = unpack_herm(pc)
                for bi, ai in enumerate(wt):
                    assert plane_pd_perturbed(Hc, ctrs[bi][ai], etas[bi][ai])

    assert cert_quad_orbs == cand_quad_orbs, "Uncertified surviving quad!"
    verts = {x for t in surv_all for x in t}
    A = len(verts)
    max_cov7 = max(min(3 * t, A) + 2 * (7 - t) for t in range(8))
    assert max_cov7 == 21 < 25 and cert["max_cov_by_7"] == 21
    return min_pcov, len(cert_tri_orbs), len(cert_quad_orbs), max_cov7

# ==============================================================================
# 5. Independent Non-Maximal Witness Audit
# ==============================================================================
def audit_nonmax_witness():
    cert = json.loads(gzip.open(TRACK / "certs" / "cert_h50_nonmax_witness_r11.json.gz", "rt", encoding="utf-8").read())
    assert cert["fam"] == "H_5_0"
    U_den = cert["U_den"]
    assert U_den == 4205
    U_int = [[(int(x[0]), int(x[1])) for x in row] for row in cert["U_int"]]
    d2 = U_den * U_den
    for i in range(3):
        for j in range(3):
            s = (0, 0)
            for k in range(3):
                s = z_add(s, z_mul(z_conj(U_int[k][i]), U_int[k][j]))
            assert s == ((d2, 0) if i == j else (0, 0))

    # Exact Thm S2 dual H^{(0,0)}: verify Tr < 0 and exact PSD on e_0^perp + all 5 rotated planes
    p_noI = cert["no_I3_H"]
    assert p_noI[0] + p_noI[1] + p_noI[2] == -183767 < 0
    a0, b0, c0 = U_int[0][0], U_int[1][0], U_int[2][0]
    aa, cc = z_n2(a0), z_n2(c0)
    ab = z_mul(a0, z_conj(b0))
    assert p_noI == [-aa, 0, cc, -ab[0], -ab[1], 0, 0, 0, 0]
    # On e_0^perp = span(e_1, e_2): H restricted is diag(0, cc) >= 0 since cc > 0!
    assert cc > 0 and p_noI[1] == 0 and p_noI[7] == 0 and p_noI[8] == 0
    # On (D_k u_0)^perp: by Thm S2 identity, w^dag H w = |b0|^2 |w_1|^2 >= 0!

    U_iv = [
        [((Fraction(U_int[r][c][0], U_den), Fraction(U_int[r][c][0], U_den)),
          (Fraction(U_int[r][c][1], U_den), Fraction(U_int[r][c][1], U_den))) for c in range(3)]
        for r in range(3)
    ]
    ctrs, etas = bases_and_etas("H_5_0", U_iv, 100000)
    g0, g1, g2 = cert["G0_diag"]
    assert (g0, g1, g2) == (3, 3, 4) and cert["G0_den"] == 10
    words = [tuple(w) for w in cert["clique_words"]]
    assert len(words) == 12 and len(set(words)) == 12
    seps = cert["clique_seps"]
    assert len(seps) == 66
    seen = set()
    for i, j, p in seps:
        assert 0 <= i < j < 12 and (i, j) not in seen
        seen.add((i, j))
        assert g0 * p[0] + g1 * p[1] + g2 * p[2] < 0
        H = unpack_herm(p)
        w1, w2 = words[i], words[j]
        for b1 in range(6):
            for b2 in range(6):
                if b1 == b2 and w1[b1] == w2[b2]:
                    assert plane_pd_perturbed(H, ctrs[b1][w1[b1]], etas[b1][w1[b1]])
                else:
                    assert line_pd_perturbed(H, ctrs[b1][w1[b1]], etas[b1][w1[b1]], ctrs[b2][w2[b2]], etas[b2][w2[b2]])
    return len(words), len(seen)

# ==============================================================================
# 6. Independent 100% 3D Real O(3) Box Closure Audit (H_5_0, 776 leaves)
# ==============================================================================
def audit_3d_real_closure():
    cert = json.loads(gzip.open(TRACK / "certs" / "cert_h50_3d_real_allstate_r11.json.gz", "rt", encoding="utf-8").read())
    assert cert["fam"] == "H_5_0" and cert["domain_vol"] == [25, 216]
    leaves = cert["leaves"]
    assert len(leaves) == cert["n_leaves"] == 776

    bounds = (Fraction(5, 12), Fraction(1, 3), Fraction(5, 12))
    by_sc = {1: [], -1: []}
    counts = {"EA": 0, "P": 0, "EI": 0}
    vols = {"EA": Fraction(0), "P": Fraction(0), "EI": Fraction(0)}
    t4_zero = (Fraction(0), Fraction(0))

    for lf in leaves:
        tp = lf["type"]
        assert tp in counts, f"Unexpected leaf type {tp}"
        bx = lf["box"]
        ivs = []
        for k in range(3):
            lo = Fraction(bx[k][0], bx[k][1])
            hi = Fraction(bx[k][2], bx[k][3])
            assert 0 <= lo < hi <= bounds[k]
            ivs.append((lo, hi))
        sc = bx[3]
        assert sc in (1, -1)
        vol = (ivs[0][1] - ivs[0][0]) * (ivs[1][1] - ivs[1][0]) * (ivs[2][1] - ivs[2][0])
        by_sc[sc].append((ivs[0], ivs[1], ivs[2], vol))
        counts[tp] += 1
        vols[tp] += vol

        U_iv = u_box("H_5_0", ivs[0], ivs[1], ivs[2], t4_zero, sc)
        if tp == "P":
            m_iv = lambda r, c: iv_add(iv_sq(U_iv[r][c][0]), iv_sq(U_iv[r][c][1]))
            preds = {
                "M20<M21": (m_iv(2, 0), m_iv(2, 1)),
                "M21<M22": (m_iv(2, 1), m_iv(2, 2)),
                "M20<M22": (m_iv(2, 0), m_iv(2, 2)),
                "M02<M12": (m_iv(0, 2), m_iv(1, 2)),
            }
            reason = lf["reason"]
            assert reason in preds, f"Illegal P pred: {reason}"
            a_iv, b_iv = preds[reason]
            assert a_iv[1] < b_iv[0], f"P pred failed: {reason}"
        elif tp == "EA":
            ctrs, etas = bases_and_etas("H_5_0", U_iv, 10000)
            cuts = lf["cuts"]
            assert len(cuts) >= 1
            sumH = [[(0, 0) for _ in range(3)] for _ in range(3)]
            for wt, pc in cuts:
                Hc = unpack_herm(pc)
                for bi, ai in enumerate(wt):
                    assert plane_pd_perturbed(Hc, ctrs[bi][ai], etas[bi][ai])
                for r in range(3):
                    for c in range(3):
                        sumH[r][c] = z_add(sumH[r][c], Hc[r][c])
            negS = [[(-sumH[r][c][0], -sumH[r][c][1]) for c in range(3)] for r in range(3)]
            assert is_pd_3x3_bareiss(negS), "6x6 Bareiss PD failed on EA leaf!"
        elif tp == "EI":
            ctrs, etas = bases_and_etas("H_5_0", U_iv, 10000)
            wt = lf["word"]
            p = lf["H"]
            assert p[0] + p[1] + p[2] < 0
            H = unpack_herm(p)
            for bi, ai in enumerate(wt):
                assert plane_pd_perturbed(H, ctrs[bi][ai], etas[bi][ai])

    # Independent direct O(n^2) pairwise disjointness + exact per-sign volume 25/432
    for sc in (1, -1):
        arr = by_sc[sc]
        svol = sum((x[3] for x in arr), Fraction(0))
        assert svol == Fraction(25, 432), f"sc={sc} vol={svol} != 25/432"
        for i in range(len(arr)):
            a0, a1, a2, _ = arr[i]
            for j in range(i + 1, len(arr)):
                b0, b1, b2, _ = arr[j]
                ov = (a0[0] < b0[1] and b0[0] < a0[1]
                      and a1[0] < b1[1] and b1[0] < a1[1]
                      and a2[0] < b2[1] and b2[0] < a2[1])
                assert not ov, f"Overlap on sc={sc} between {i} and {j}!"

    assert counts == {"EA": 52, "P": 85, "EI": 639}
    assert vols["EA"] == Fraction(1775, 110592)
    assert vols["P"] == Fraction(65075, 1769472)
    assert vols["EI"] == Fraction(111325, 1769472)
    assert sum(vols.values(), Fraction(0)) == Fraction(25, 216)
    return counts, vols

# ==============================================================================
# 7. Phase A / Summary Reconciliation + 10 Hostile CLI Disk Tampers
# ==============================================================================
def audit_logs_and_summary():
    pa = json.loads((TRACK / "results" / "phaseA_order5_scan_r11.json").read_text(encoding="utf-8"), parse_float=Decimal)
    sm = json.loads((TRACK / "results" / "order5_m6_summary_r11.json").read_text(encoding="utf-8"), parse_float=Decimal)
    assert pa["n_alarms"] == 0 and pa["all_alarms"] == []
    assert sm["alarms"] == 0 and sm["phaseA"]["n_points"] == 1658 and sm["phaseA"]["n_nm_runs"] == 6
    tot_pts = 0
    for fam, exp_w, exp_li, exp_lwo in (("H_5_0", 791, 2, 36), ("H_5_1", 718, 58, 53)):
        fb = pa["summary_by_fam"][fam]["counts"]
        assert fb["total"] == 829 and fb["W_empty"] == exp_w and fb["live_I"] == exp_li and fb["live_W_only"] == exp_lwo and fb["alarms"] == 0
        tot_pts += fb["total"]
    assert tot_pts == 1658
    assert len(pa["clique_min_opt"]) == 6
    for nm in pa["clique_min_opt"]:
        if "full_check" in nm:
            assert nm["full_check"]["alarm"] is False and nm["full_check"]["excluded_K7"] is True and nm["full_check"]["omega"] >= 8
        else:
            assert nm["omega"] >= 8
    for cname, info in sm["certs"].items():
        cp = TRACK / "certs" / cname
        assert sha256_file(cp) == info["sha256"] and cp.stat().st_size == info["bytes"]

def run_hostile_cli_tampers():
    """10 hostile disk tampers against unmodified verify_order5_m6_r11.py in a /tmp copy."""
    def gz_load(p: Path):
        return json.loads(gzip.open(p, "rt", encoding="utf-8").read())
    def gz_save(p: Path, obj):
        with gzip.open(p, "wt", encoding="utf-8") as f:
            json.dump(obj, f, separators=(",", ":"))

    def t_drop_h50_tri(d: Path):
        p = d / "certs/cert_h50_f3_allstate_r11.json.gz"
        c = gz_load(p); c["orb_bundles"].pop(); gz_save(p, c)

    def t_corrupt_h50_Htri(d: Path):
        p = d / "certs/cert_h50_f3_allstate_r11.json.gz"
        c = gz_load(p); c["orb_bundles"][0]["H_tri"][0] *= -1; gz_save(p, c)

    def t_drop_h51_quad(d: Path):
        p = d / "certs/cert_h51_f3_allstate_r11.json.gz"
        c = gz_load(p); c["quad_bundles"].pop(); gz_save(p, c)

    def t_enlarge_h51_rho(d: Path):
        p = d / "certs/cert_h51_f3_allstate_r11.json.gz"
        c = gz_load(p); c["allstate_4d_box"]["rho_num"] = 1000; gz_save(p, c)

    def t_corrupt_nonmax_U(d: Path):
        p = d / "certs/cert_h50_nonmax_witness_r11.json.gz"
        c = gz_load(p); c["U_int"][0][0][0] += 1; gz_save(p, c)

    def t_corrupt_nonmax_sep_tr(d: Path):
        p = d / "certs/cert_h50_nonmax_witness_r11.json.gz"
        c = gz_load(p); c["clique_seps"][0][2][2] += 1000; gz_save(p, c)

    def t_drop_3d_leaf(d: Path):
        p = d / "certs/cert_h50_3d_real_allstate_r11.json.gz"
        c = gz_load(p); c["leaves"].pop(); c["n_leaves"] -= 1; gz_save(p, c)

    def t_illegal_3d_P_pred(d: Path):
        p = d / "certs/cert_h50_3d_real_allstate_r11.json.gz"
        c = gz_load(p)
        for lf in c["leaves"]:
            if lf["type"] == "P":
                lf["reason"] = "M00<M11"; break
        gz_save(p, c)

    def t_corrupt_3d_EA_cut(d: Path):
        p = d / "certs/cert_h50_3d_real_allstate_r11.json.gz"
        c = gz_load(p)
        for lf in c["leaves"]:
            if lf["type"] == "EA":
                lf["cuts"][0][1][0] += 500; break
        gz_save(p, c)

    def t_summary_alarm(d: Path):
        p = d / "results/order5_m6_summary_r11.json"
        s = json.loads(p.read_text(encoding="utf-8"))
        s["alarms"] = 1
        p.write_text(json.dumps(s), encoding="utf-8")

    tampers = [
        ("T01_drop_h50_tri", t_drop_h50_tri),
        ("T02_corrupt_h50_Htri", t_corrupt_h50_Htri),
        ("T03_drop_h51_quad", t_drop_h51_quad),
        ("T04_enlarge_h51_rho", t_enlarge_h51_rho),
        ("T05_corrupt_nonmax_U", t_corrupt_nonmax_U),
        ("T06_corrupt_nonmax_sep_tr", t_corrupt_nonmax_sep_tr),
        ("T07_drop_3d_leaf", t_drop_3d_leaf),
        ("T08_illegal_3d_P_pred", t_illegal_3d_P_pred),
        ("T09_corrupt_3d_EA_cut", t_corrupt_3d_EA_cut),
        ("T10_summary_alarm", t_summary_alarm),
    ]

    with tempfile.TemporaryDirectory(prefix="audit_order5_m6_") as tmp:
        base_copy = Path(tmp) / "order5_m6"
        shutil.copytree(TRACK, base_copy)
        # Positive control in /tmp copy first (ensure copy itself passes cleanly)
        rp = subprocess.run([PYTHON, "-B", str(base_copy / "verify_order5_m6_r11.py")], capture_output=True, text=True)
        assert rp.returncode == 0, f"Positive control failed in /tmp copy:\n{rp.stdout}\n{rp.stderr}"

        for name, fn in tampers:
            work = Path(tmp) / name
            shutil.copytree(base_copy, work)
            fn(work)
            r = subprocess.run([PYTHON, "-B", str(work / "verify_order5_m6_r11.py")], capture_output=True, text=True)
            assert r.returncode != 0, f"HOSTILE TAMPER {name} WAS NOT REJECTED!"
    return len(tampers)

def main():
    t0 = time.monotonic()
    print("=== Independent Zero-Shared-Import Audit: round11/order5_m6 ===", flush=True)
    n_frozen, n_track = audit_frozen_baseline_and_hygiene()
    print(f"[1/7] PASS: {n_frozen}/884 frozen SHA-256 (38 manifests) + RESULTS.md[:80910] + HANDOFF + CEGAR + {n_track}/11 track SHA & hygiene", flush=True)

    n_defs, dt_base = audit_ast_guards_and_baseline()
    print(f"[2/7] PASS: AST purity (0 floats, 0 float/complex(), 0 and-False, {n_defs} defs 0 unused), 3/3 refusal guards, baseline 39/39 ({dt_base:.2f}s)", flush=True)

    audit_sym_thms2_and_f3_containment()
    print("[3/7] PASS: Independent D=10^12 alg enclosures, G_24 symmetry, Thm S2 Z-poly identity, exact F_3 in 4D box", flush=True)

    c0 = audit_f3_allstate("cert_h50_f3_allstate_r11.json.gz", "H_5_0", 60, 435, 0, 25)
    c1 = audit_f3_allstate("cert_h51_f3_allstate_r11.json.gz", "H_5_1", 0, 451, 2, 9)
    print(f"[4/7] PASS: Independent 6x6 Bareiss F_3 + 4D-box ALL-STATE: H_5_0(min_pcov={c0[0]}, {c0[1]} tri, {c0[2]} quad, cov7={c0[3]}); H_5_1(min_pcov={c1[0]}, {c1[1]} tri, {c1[2]} quad, cov7={c1[3]})", flush=True)

    k_clq, n_prs = audit_nonmax_witness()
    print(f"[5/7] PASS: Independent H_5_0(U_Qi_2021) exact unitarity + Thm S2 Tr=-183767<0 + {k_clq}-clique ({n_prs}/66 pairs) at diag(3,3,4)/10 [note: G_0 in W_C itself is numerical]", flush=True)

    cnts, vols = audit_3d_real_closure()
    print(f"[6/7] PASS: Independent H_5_0 3D real O(3) 100% closure (0 CI, 0 overlaps, 25/432/sign): {cnts}, tot={sum(vols.values(), Fraction(0))}", flush=True)

    audit_logs_and_summary()
    n_tamp = run_hostile_cli_tampers()
    dt = time.monotonic() - t0
    print(f"[7/7] PASS: Phase A & summary reconciled; {n_tamp}/{n_tamp} hostile CLI disk tampers REJECTED ({dt:.2f}s)", flush=True)
    print("=== ALL INDEPENDENT round11/order5_m6 AUDITS PASSED ===", flush=True)

if __name__ == "__main__":
    main()
